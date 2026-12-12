"""Offline checks over one independently pinned, normalized assertion set. Python 3.10+."""
import hashlib
import json
import re
import sys
import time
from collections import Counter

OK = 'HEALTHY'
BAD = 'CONFIRMED_DISCREPANCY'
UNKNOWN = 'INSUFFICIENT_EVIDENCE'
NA = 'RULE_NOT_APPLICABLE'
SKEW = 'TRANSIENT_INCONSISTENCY'
SUSPECT = 'SUSPECTED_DISCREPANCY'
POLICY = 'POLICY_AMBIGUITY'
FAIL = 'CHECK_EXECUTION_FAILURE'
ORDER = (FAIL, BAD, SUSPECT, UNKNOWN, POLICY, SKEW, OK, NA)
# i signed, n nonnegative, b Boolean, s nonempty text, h SHA-256.
FIELDS = {
    'M01': 'bsbb', 'M02': 'nn', 'M03': 'ssbbbb', 'M04': 'nshhh',
    'M05': 'nns', 'M06': 'bnnn', 'M07': 'iinnb',
    'M08': 'bb', 'M09': 'bbb', 'M10': 'nnsnn', 'M11': 'nnnb',
    'M12': 'nb', 'M13': 'nnnb', 'M14': 'sss', 'M15': 'nnnn',
    'M16': 'nnbbs', 'M17': 'bnb', 'M18': 'nns', 'M19': 'nnbnb',
    'M20': 'ssbbb', 'M21': 'sbbbnn', 'M22': 'nb',
}


def hash_bytes(raw):
    return hashlib.sha256(raw).hexdigest()


def encode(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':'), allow_nan=False).encode()


def require(condition):
    if not condition:
        raise ValueError('invalid input')


def typed(value, kind):
    if kind in 'in':
        return type(value) is int and (kind == 'i' or value >= 0)
    if kind == 'b':
        return type(value) is bool
    return type(value) is str and bool(value.strip()) and (
        kind == 's' or re.fullmatch('[a-f0-9]{64}', value))


def verdict(consistent):
    return OK if consistent else BAD


def differs(left, right):
    return left is not None and right is not None and left != right


def evaluate(rule, fields):
    """Check only the named projection. Null means missing required evidence."""
    spec = FIELDS[rule]
    require(type(fields) is list and len(fields) == len(spec))
    for value, kind in zip(fields, spec):
        require(value is None or typed(value, kind))
    # Missing evidence blocks a pass, but cannot hide an independent contradiction.
    partial = None in fields
    result = UNKNOWN if partial else OK
    match rule:
        case 'M01':
            mapped, outcome, parent, excluded = fields
            require(outcome in (None, 'none', 'step', 'open', 'known', 'warmup', 'misstated', 'pending'))
            require(mapped is not False or outcome != 'none')
            if mapped is False and excluded is False and (parent is False or differs(outcome, 'step')):
                return BAD
            return result
        case 'M02':
            return BAD if differs(*fields) else result
        case 'M03':
            claim, member, same, passed, accepted, opened = fields
            require(claim in (None, 'accepted', 'checked', 'queue', 'limited'))
            require(member in (None, 'statement', 'proof', 'reduction', 'absent'))
            if claim is None:
                return UNKNOWN
            if claim == 'limited':
                return NA
            if member is not None and member != 'proof':
                return BAD
            needed = [same, opened if claim == 'queue' else passed]
            if claim == 'accepted':
                needed.append(accepted)
            if False in needed:
                return BAD
            return UNKNOWN if member is None or None in needed else OK
        case 'M04':
            sequence, line, digest, predecessor, expected = fields
            require(sequence != 0)
            if differs(predecessor, expected):
                return BAD
            if line is not None:
                parts = line.split()
                if (len(parts) < 3 or not re.fullmatch('[1-9][0-9]*', parts[1])
                        or not typed(parts[-1], 'h') or differs(parts[-1], expected)
                        or (sequence is not None and parts[1] != str(sequence))
                        or differs(parts[-1], predecessor) or differs(hash_bytes(line.encode()), digest)):
                    return BAD
            return result
        case 'M05':
            landed, observed, phrase = fields
            require(phrase in (None, 'limited', 'absence', 'guarantee'))
            if partial:
                return UNKNOWN
            return NA if landed > observed else verdict(phrase == 'limited')
        case 'M06':
            authorized, due, checkpoint, visible = fields
            if (visible or 0) > 1 or (authorized is False and visible):
                return BAD
            if partial:
                return UNKNOWN
            if authorized and checkpoint < due:
                return NA
            return verdict(visible == int(authorized))
        case 'M07':
            entitlement, movement, commits, first_slots, role_match = fields
            if (differs(entitlement, movement) or differs(commits, 1)
                    or (first_slots or 0) > 1 or role_match is False):
                return BAD
            return result
        case 'M08':
            flagged, unqualified = fields
            return BAD if flagged and unqualified else result
        case 'M09':
            remaining, excluded, promised = fields
            return BAD if promised and (remaining is False or excluded) else result
        case 'M10':
            larger, offset, policy, rank, other = fields
            require(None in (larger, offset) or offset >= larger)
            require(policy in (None, 'shared', 'ordinal', 'unknown') and 0 not in (rank, other))
            if differs(rank, other):
                return BAD
            shown = rank if rank is not None else other
            if shown is not None and policy in ('shared', 'ordinal'):
                # Shared rank cannot exceed position, even when one count is missing.
                if ((larger is not None and shown <= larger) or
                        (offset is not None and shown > offset + 1)):
                    return BAD
                basis = larger if policy == 'shared' else offset
                if basis is not None and shown != basis + 1:
                    return BAD
            if partial:
                return UNKNOWN
            if policy == 'unknown':
                return POLICY
            return OK
        case 'M11':
            as_of, observed, budget, current = fields
            require(None in (as_of, observed) or observed >= as_of)
            return UNKNOWN if partial else verdict(not current or observed - as_of <= budget)
        case 'M12':
            activity, denied = fields
            return BAD if activity and denied else result
        case 'M13':
            start, end, event, included = fields
            require(None in (start, end) or start < end)
            if partial:
                if included and event is not None and ((start is not None and event < start)
                                                        or (end is not None and event >= end)):
                    return BAD
                return UNKNOWN
            return verdict((start <= event < end) == included)
        case 'M14':
            origin, view, alignment = fields
            require(all(x in (None, 'proof', 'disproof', 'missing') for x in (origin, view)))
            require(not (origin == view == 'missing'))
            require(alignment in (None, 'aligned', 'converged', 'unmatched'))
            if partial:
                return UNKNOWN
            if origin == view:
                return UNKNOWN if alignment == 'unmatched' else OK
            return {'aligned': BAD, 'converged': SKEW, 'unmatched': SUSPECT}[alignment]
        case 'M15':
            usd, gbp, shown_usd, shown_gbp = fields
            return BAD if differs(usd, shown_usd) or differs(gbp, shown_gbp) else result
        case 'M16':
            expected, observed, content, parent, link = fields
            require(link in (None, 'exact', 'historical', 'wrong_path', 'unresolved', 'body_only'))
            if (link == 'wrong_path' or content is False or parent is False or
                    differs(expected, observed) or (expected or 0) > 1 or (observed or 0) > 1):
                return BAD
            if partial:
                return UNKNOWN
            if expected == observed == 0:
                return NA
            return UNKNOWN if link == 'unresolved' else OK
        case 'M17':
            allowed, candidates, matched = fields
            if allowed is False or candidates == 0 or (candidates == 1 and matched is False):
                return BAD
            if partial:
                return UNKNOWN
            return POLICY if candidates > 1 else OK
        case 'M18':
            deadline, clock, disposition = fields
            require(disposition in (None, 'success', 'suppressed', 'unchanged', 'failure', 'missing'))
            if disposition == 'failure':
                return BAD
            if partial:
                return UNKNOWN
            if disposition == 'missing':
                return NA if clock < deadline else BAD
            return OK
        case 'M19':
            expected, committed, exact, first_slots, reused = fields
            require(expected in (None, 0, 1))
            if (differs(expected, committed) or (committed or 0) > 1 or exact is False
                    or (first_slots or 0) > 1 or reused):
                return BAD
            return result
        case 'M20':
            intended, stored, running, setup, ready_or_skip = fields
            if ready_or_skip and (running or setup is False or differs(intended, stored)):
                return BAD
            return NA if not partial and not ready_or_skip else result
        case 'M21':
            terminal, setup, ready, retry_error_after_commit, hits, expected = fields
            require(terminal in (None, 'ok', 'error', 'lost'))
            if retry_error_after_commit or terminal == 'error':
                return BAD
            if ready and (terminal == 'lost' or setup is False or differs(hits, expected)):
                return BAD
            if partial or terminal == 'lost':
                return UNKNOWN
            return OK if ready else NA
        case 'M22':
            status, complete = fields
            require(status is None or 100 <= status <= 599)
            return BAD if differs(status, 200) or complete is False else result
    raise ValueError('unknown rule')


def unique(pairs):
    result = dict(pairs)
    require(len(pairs) == len(result))
    return result


def decode(raw):
    require(raw.endswith(b'\n') and len(raw) <= 65536)
    return json.loads(raw.decode('utf-8'), object_pairs_hook=unique)


def validate(meta):
    require(type(meta) is dict and set(meta) == {
        'version', 'rule', 'scope', 'generation', 'cutoff', 'observed', 'policy',
        'complete', 'rows', 'source', 'view', 'environment'})
    for field in ('version', 'generation', 'cutoff', 'observed', 'rows'):
        require(typed(meta[field], 'n'))
    require(meta['version'] == 1 and meta['rule'] in FIELDS)
    require(meta['cutoff'] <= meta['observed'] and typed(meta['complete'], 'b'))
    require(meta['environment'] in ('synthetic', 'snapshot'))
    for field in ('scope', 'policy'):
        require(typed(meta[field], 's') and len(meta[field]) <= 128)
    require(typed(meta['source'], 'h') and typed(meta['view'], 'h'))


def summarize(meta, counts, examples, pin, keys):
    state = next((s for s in ORDER if counts[s]), UNKNOWN)
    if not meta['complete']:
        state, counts, examples = UNKNOWN, {UNKNOWN: meta['rows']}, []
    return dict(rule=meta['rule'], version=1, environment=meta['environment'],
                generation=meta['generation'], cutoff=meta['cutoff'], observed=meta['observed'],
                scope=hash_bytes(encode([meta['scope'], meta['policy']])),
                source=meta['source'], view=meta['view'], pin=pin, state=state,
                counts=dict(counts), samples=examples, rows=meta['rows'], keys=keys)


def run(stream, pin):
    """Read one sorted partition. Never emit partial results or echo untrusted errors."""
    try:
        require(typed(pin, 'h'))
        digest = hashlib.sha256()
        keys = hashlib.sha256()
        header = stream.readline(65537)
        meta = decode(header)
        validate(meta)
        digest.update(header)
        size = len(header)
        counts, examples, previous = Counter(), [], ''
        start = time.monotonic()
        for raw in iter(lambda: stream.readline(65537), b''):
            size += len(raw)
            require(size <= 8 * 1024**3 and time.monotonic() - start <= 1200)
            digest.update(raw)
            row = decode(raw)
            require(type(row) is list and len(row) == 2)
            key, fields = row
            require(typed(key, 'h') and key > previous)
            keys.update(key.encode('ascii'))
            previous = key
            status = evaluate(meta['rule'], fields)
            counts[status] += 1
            if status not in (OK, NA) and (len(examples) < 20 or ORDER.index(status) < ORDER.index(examples[-1][0])):
                identity = hash_bytes(encode([1, meta['rule'], meta['scope'], meta['policy'], key]))
                examples.append([status, identity, hash_bytes(raw)])
                examples.sort(key=lambda x: ORDER.index(x[0]))
                del examples[20:]
        require(digest.hexdigest() == pin and sum(counts.values()) == meta['rows'])
        return summarize(meta, counts, examples, pin, keys.hexdigest())
    except (ValueError, KeyError, TypeError, RecursionError, OSError, MemoryError):
        return {'state': FAIL}


def compare(previous, current):
    """Compare coverage across two complete generations. Never close an incident."""
    if FAIL in (previous['state'], current['state']):
        return FAIL
    for field in ('scope', 'rule', 'version', 'environment'):
        if previous[field] != current[field]:
            return POLICY
    if (current['generation'] != previous['generation'] + 1 or
            current['cutoff'] < previous['cutoff'] or current['observed'] < previous['observed']):
        return UNKNOWN
    if (not previous.get('keys') or previous['keys'] != current.get('keys') or
            current['rows'] != previous['rows']):
        return UNKNOWN
    if any(r['state'] == UNKNOWN or r['counts'].get(UNKNOWN) for r in (previous, current)):
        return UNKNOWN
    return {'before': previous['counts'], 'after': current['counts']}


if __name__ == '__main__':
    report = run(sys.stdin.buffer, sys.argv[1] if len(sys.argv) == 2 else None)
    print(encode(report).decode())
    sys.exit(0 if report['state'] == OK else 2 if report['state'] == FAIL else 1)
