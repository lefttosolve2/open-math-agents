"""Offline comparison of two valuation hypotheses; no issuance or real proof checker.
A pre-sealed, synthetic registry and test-only HMAC receipt model the trust boundary.
All amounts are integer hundredths. The adapter producing a real registry/receipt
is NOT implemented. Never use these public fixture keys or test rates in production.
"""
from dataclasses import dataclass
from hashlib import sha256
from types import MappingProxyType
from typing import Optional
import hmac
import json
import re
from valuation_v01 import outcomes

HEX = re.compile(r'[0-9a-f]{64}\Z')
ID = re.compile(r'[a-zA-Z0-9_.:-]{1,160}\Z')
POLARITIES = ('proof', 'disproof')


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=True, allow_nan=False).encode()


def digest(value):
    return sha256(canonical(value)).hexdigest()


def require(test, reason):
    if not test:
        raise ValueError(reason)


def is_digest(x):
    return isinstance(x, str) and HEX.fullmatch(x) is not None


def is_id(x):
    return isinstance(x, str) and ID.fullmatch(x) is not None


def integer(x, minimum=0):
    return type(x) is int and x >= minimum


def exact(x, fields):
    return type(x) is dict and set(x) == set(fields.split())


def pins(xs):
    require(type(xs) is list and all(is_digest(x) for x in xs), 'invalid digest array')
    require(len(xs) == len(set(xs)), 'duplicate digest')
    return frozenset(xs)


@dataclass(frozen=True)
class Scope:
    id: str
    target: str
    source_anchor: str
    kind: str
    units: frozenset
    opening: frozenset
    root: Optional[str]
    opening_polarity: Optional[str]


@dataclass(frozen=True)
class Claim:
    scope: str
    coverage: frozenset
    polarity: Optional[str]


@dataclass(frozen=True)
class Registry:
    seal: str
    registered: int
    rate: Optional[int]
    root_floor: int
    scopes: object
    claims: object

    @classmethod
    def load(cls, document, expected_seal):
        """Seal comes from an independent test trust configuration, not the submitter.
        A real, automatically certified registry is a separate unsolved adapter problem.
        """
        require(is_digest(expected_seal) and digest(document) == expected_seal, 'untrusted registry bytes')
        require(exact(document, 'version registered rateMinor rootFloorMinor scopes') and
                document['version'] == 'impact-research-v0.2', 'invalid registry')
        require(integer(document['registered'], 1) and integer(document['rootFloorMinor'], 1) and
                (document['rateMinor'] is None or integer(document['rateMinor'], 1)), 'invalid policy')
        # Fixed test anchor, not a configurable contribution-level award.
        require(document['rootFloorMinor'] == 2000, 'unexpected experimental root anchor')
        require(type(document['scopes']) is list and document['scopes'], 'empty registry')
        scopes, claims, seen_units, seen_anchors, seen_roots = {}, {}, set(), set(), set()
        for raw in document['scopes']:
            require(exact(raw, 'id target sourceAnchor kind units opening root openingPolarity claims'), 'invalid scope fields')
            sid, target, anchor, kind = (raw[x] for x in ('id', 'target', 'sourceAnchor', 'kind'))
            require(is_id(sid) and is_id(target) and is_digest(anchor) and
                    kind in ('open-labelled', 'ordinary') and sid not in scopes and anchor not in seen_anchors,
                    'duplicate or invalid effect scope')
            units, opening = pins(raw['units']), pins(raw['opening'])
            require(units and opening <= units and not units & seen_units, 'overlapping or invalid scope units')
            root, prior = raw['root'], raw['openingPolarity']
            if kind == 'open-labelled':
                require(target not in seen_roots and is_digest(root) and root in units and
                        ((root in opening and prior in POLARITIES) or (root not in opening and prior is None)),
                        'duplicate target resolution or invalid root/opening status')
                seen_roots.add(target)
            else:
                require(root is None and prior is None, 'ordinary outcome cannot claim research resolution floor')
            scopes[sid] = Scope(sid, target, anchor, kind, units, opening, root, prior)
            seen_anchors.add(anchor); seen_units.update(units)
            require(type(raw['claims']) is list and raw['claims'], 'scope lacks registered claims')
            reachable = set(opening)
            for rc in raw['claims']:
                require(exact(rc, 'claim coverage polarity'), 'invalid claim fields')
                key, covered, polarity = rc['claim'], pins(rc['coverage']), rc['polarity']
                require(is_digest(key) and key not in claims and covered and covered <= units, 'duplicate or invalid claim')
                require((root in covered and polarity in POLARITIES) if root is not None and root in covered
                        else polarity is None, 'root resolution must bind exact polarity')
                claims[key] = Claim(sid, covered, polarity); reachable.update(covered)
            require(reachable == units, 'unreachable registered outcome')
        return cls(expected_seal, document['registered'], document['rateMinor'], document['rootFloorMinor'],
                   MappingProxyType(scopes), MappingProxyType(claims))


@dataclass(frozen=True)
class Quote:
    status: str
    reason: str
    scope: Optional[str] = None
    old_minor: Optional[int] = None
    new_minor: Optional[int] = None
    award_minor: Optional[int] = None


def amount(scope, covered, rate, floor, mode):
    """Three research hypotheses: counts, resolution floor, and flat-unit diagnostic.
    Count only new units versus immutable opening. No raw submissions or categories.
    """
    require(mode in ('count', 'resolution-floor', 'flat-unit-floor'), 'unknown experiment')
    require(scope.opening <= covered <= scope.units, 'invalid covered outcomes')
    new = covered - scope.opening
    curve = (50 * len(new) if mode == 'flat-unit-floor' else
             outcomes(len(new), verified=True, unique=True, comparable=True,
                      exceptional_rate_minor=rate).cumulative_minor)
    if curve is None:
        return None  # absence of a calibrated rate is not a zero or an ordinary-band fallback
    if mode in ('resolution-floor', 'flat-unit-floor') and scope.kind == 'open-labelled' and scope.root in new:
        return max(curve, floor)
    return curve


RECEIPT_FIELDS = 'registry event ordinal claim artifact verdict landing accepted overlapClear issuer'


def sign_test_receipt(body, key):
    """Synthetic only. HMAC authenticates fixture bytes, NOT their mathematical truth."""
    return {'body': body, 'signature': hmac.new(key, canonical(body), 'sha256').hexdigest()}


class Model:
    def __init__(self, registry, issuer_keys, mode='resolution-floor'):
        require(mode in ('count', 'resolution-floor', 'flat-unit-floor'), 'invalid mode')
        self.registry = registry
        self.keys = dict(issuer_keys)
        self.mode = mode
        self.covered = {s.id: s.opening for s in registry.scopes.values()}
        self.polarity = {s.id: s.opening_polarity for s in registry.scopes.values()}
        self.events = {}
        self.quarantined = set()

    def total(self):
        amounts = [amount(s, self.covered[s.id], self.registry.rate, self.registry.root_floor, self.mode)
                   for s in self.registry.scopes.values()]
        return None if any(a is None for a in amounts) else sum(amounts)

    def apply(self, receipt):
        def pending(reason, scope=None): return Quote('pending', reason, scope)
        if not exact(receipt, 'body signature') or not exact(receipt.get('body'), RECEIPT_FIELDS):
            return pending('invalid_receipt_shape')
        b, sig = receipt['body'], receipt['signature']
        if not (is_id(b['issuer']) and is_digest(sig) and is_digest(b['registry']) and
                is_id(b['event']) and integer(b['ordinal'], 1) and all(is_digest(b[x]) for x in ('claim', 'artifact', 'verdict', 'landing')) and
                type(b['accepted']) is bool and type(b['overlapClear']) is bool):
            return pending('invalid_receipt_fields')
        key = self.keys.get(b['issuer'])
        if key is None or not hmac.compare_digest(sig, hmac.new(key, canonical(b), 'sha256').hexdigest()):
            return pending('untrusted_verifier')
        if b['registry'] != self.registry.seal or b['ordinal'] <= self.registry.registered:
            return pending('wrong_or_late_registry')
        if b['accepted'] is not True or b['overlapClear'] is not True:
            return pending('acceptance_or_overlap_unresolved')
        claim = self.registry.claims.get(b['claim'])
        if claim is None:
            return pending('unregistered_outcome')
        sid, token = claim.scope, digest(b)
        if sid in self.quarantined:
            return pending('conflicting_mathematical_evidence', sid)
        if b['event'] in self.events:
            return Quote('duplicate', 'exact_event_replay', sid, award_minor=0) if self.events[b['event']] == token else pending('event_id_conflict', sid)
        if claim.polarity and self.polarity[sid] not in (None, claim.polarity):
            self.quarantined.add(sid)
            return pending('conflicting_mathematical_evidence', sid)
        scope = self.registry.scopes[sid]
        old_set = self.covered[sid]
        new_set = old_set | claim.coverage
        old = amount(scope, old_set, self.registry.rate, self.registry.root_floor, self.mode)
        new = amount(scope, new_set, self.registry.rate, self.registry.root_floor, self.mode)
        if old is None or new is None:
            return pending('exceptional_rate_unavailable', sid)
        require(new >= old, 'nonmonotone result')
        self.covered[sid] = new_set
        if claim.polarity: self.polarity[sid] = claim.polarity
        self.events[b['event']] = token
        if new_set == old_set:
            return Quote('duplicate', 'no_new_outcome', sid, old, new, 0)
        return Quote('hypothetical' if new > old else 'no_increment',
                     'new_cumulative_value' if new > old else 'overlapping_scope_floor_already_reached',
                     sid, old, new, new-old)
