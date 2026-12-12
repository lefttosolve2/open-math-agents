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


def evaluate(rule, fields):
    """Check only the named projection. Null means missing required evidence."""
    spec = FIELDS[rule]
    require(type(fields) is list and len(fields) == len(spec))
    for value, kind in zip(fields, spec):
        require(value is None or typed(value, kind))
    if rule == 'M03':
        claim, member, same, passed, accepted, opened = fields
        if claim is None:
            return UNKNOWN
        require(claim in ('accepted', 'checked', 'queue', 'limited'))
        if claim == 'limited':
            return NA
        if member is not None:
            require(member in ('statement', 'proof', 'reduction', 'absent'))
            if member != 'proof':
                return BAD
        needed = [same, opened if claim == 'queue' else passed]
        if claim == 'accepted':
            needed.append(accepted)
        if False in needed:
            return BAD
        return UNKNOWN if member is None or None in needed else OK
    # Sufficient contradictions survive missing unrelated fields.
    if rule == 'M06' and fields[3] is not None and fields[3] > 1:
        return BAD
    if rule in ('M07', 'M19') and fields[3] is not None and fields[3] > 1:
        return BAD
    if rule == 'M16' and (fields[4] == 'wrong_path' or False in fields[2:4]):
        return BAD
    if rule == 'M17' and fields[0] is False:
        return BAD
    if rule == 'M19' and (fields[4] or fields[2] is False or
                          (fields[1] is not None and fields[1] > 1)):
        return BAD
    if rule == 'M22' and fields[0] is not None:
        require(100 <= fields[0] <= 599)
    if None in fields:
        if rule == 'M16' and None not in fields[:2] and fields[0] != fields[1]:
            return BAD
        if rule == 'M20' and fields[4] and (fields[2] or fields[3] is False or
                                          (None not in fields[:2] and fields[0] != fields[1])):
            return BAD
        if rule == 'M21' and (fields[3] or fields[0] == 'error'):
            return BAD
        if rule == 'M22' and (fields[1] is False or fields[0] not in (None, 200)):
            return BAD
        return UNKNOWN
    match rule:
        case 'M01':
            mapped, result, parent, excluded = fields
            require(result in ('none', 'step', 'open', 'known', 'warmup', 'misstated', 'pending'))
            require(mapped or result != 'none')
            return verdict(mapped or excluded or (result == 'step' and parent))
        case 'M02':
            expected, shown = fields
            return verdict(expected == shown)
        case 'M04':
            sequence, line, digest, predecessor, expected = fields
            require(sequence > 0)
            parts = line.split()
            return verdict(len(parts) >= 3 and parts[1] == str(sequence) and parts[-1] == predecessor
                           and hash_bytes(line.encode()) == digest and predecessor == expected)
        case 'M05':
            landed, observed, phrase = fields
            require(phrase in ('limited', 'absence', 'guarantee'))
            return NA if landed > observed else verdict(phrase == 'limited')
        case 'M06':
            authorized, due, checkpoint, visible = fields
            if authorized and checkpoint < due:
                return NA
            return verdict(visible == int(authorized))
        case 'M07':
            entitlement, movement, commits, first_slots, role_match = fields
            return verdict(entitlement == movement and commits == 1 and first_slots <= 1 and role_match)
        case 'M08':
            flagged, unqualified = fields
            return verdict(not (flagged and unqualified))
        case 'M09':
            remaining, excluded, promised = fields
            return verdict(not promised or (remaining and not excluded))
        case 'M10':
            larger, offset, policy, rank, other = fields
            require(offset >= larger and min(rank, other) > 0)
            if rank != other:
                return BAD
            if policy == 'unknown':
                return POLICY
            require(policy in ('shared', 'ordinal'))
            return verdict(rank == 1 + (larger if policy == 'shared' else offset))
        case 'M11':
            as_of, observed, budget, current = fields
            require(observed >= as_of)
            return verdict(not current or observed - as_of <= budget)
        case 'M12':
            activity, denied = fields
            return verdict(not (activity and denied))
        case 'M13':
            start, end, event, included = fields
            require(start < end)
            return verdict((start <= event < end) == included)
        case 'M14':
            origin, view, alignment = fields
            require(origin in ('proof', 'disproof', 'missing'))
            require(view in ('proof', 'disproof', 'missing'))
            require('missing' != origin or 'missing' != view)
            require(alignment in ('aligned', 'converged', 'unmatched'))
            if origin == view:
                return UNKNOWN if alignment == 'unmatched' else OK
            return {'aligned': BAD, 'converged': SKEW, 'unmatched': SUSPECT}[alignment]
        case 'M15':
            usd, gbp, shown_usd, shown_gbp = fields
            return verdict((usd, gbp) == (shown_usd, shown_gbp))
        case 'M16':
            expected, observed, content, parent, link = fields
            require(link in ('exact', 'historical', 'wrong_path', 'unresolved', 'body_only'))
            if expected == observed == 0:
                return NA
            if expected != observed or observed > 1 or not content or not parent:
                return BAD
            return UNKNOWN if link == 'unresolved' else OK
        case 'M17':
            allowed, candidates, matched = fields
            if candidates > 1:
                return POLICY
            return verdict(allowed and candidates == 1 and matched)
        case 'M18':
            deadline, clock, disposition = fields
            require(disposition in ('success', 'suppressed', 'unchanged', 'failure', 'missing'))
            if clock < deadline and disposition == 'missing':
                return NA
            return verdict(disposition not in ('failure', 'missing'))
        case 'M19':
            expected, committed, exact, first_slots, reused = fields
            require(expected <= 1)
            return verdict(expected == committed and exact and first_slots <= 1 and not reused)
        case 'M20':
            intended, stored, running, setup, ready_or_skip = fields
            if not ready_or_skip:
                return NA
            return verdict(intended == stored and not running and setup)
        case 'M21':
            terminal, setup, ready, retry_error_after_commit, hits, expected = fields
            require(terminal in ('ok', 'error', 'lost'))
            if retry_error_after_commit or terminal == 'error':
                return BAD
            if not ready:
                return UNKNOWN if terminal == 'lost' else NA
            return verdict(terminal == 'ok' and setup and hits == expected)
        case 'M22':
            status, complete = fields
            return verdict(status == 200 and complete)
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


def summarize(meta, counts, examples, pin):
    state = next((s for s in ORDER if counts[s]), UNKNOWN)
    if not meta['complete']:
        state, counts, examples = UNKNOWN, {UNKNOWN: meta['rows']}, []
    return dict(rule=meta['rule'], version=1, environment=meta['environment'],
                generation=meta['generation'], cutoff=meta['cutoff'], observed=meta['observed'],
                scope=hash_bytes(encode([meta['scope'], meta['policy']])),
                source=meta['source'], view=meta['view'], pin=pin, state=state,
                counts=dict(counts), samples=examples, rows=meta['rows'])


def run(stream, pin):
    """Read one sorted partition. Never emit partial results or echo untrusted errors."""
    try:
        require(typed(pin, 'h'))
        digest = hashlib.sha256()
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
            previous = key
            status = evaluate(meta['rule'], fields)
            counts[status] += 1
            if status not in (OK, NA) and (len(examples) < 20 or ORDER.index(status) < ORDER.index(examples[-1][0])):
                identity = hash_bytes(encode([1, meta['rule'], meta['scope'], meta['policy'], key]))
                examples.append([status, identity, hash_bytes(raw)])
                examples.sort(key=lambda x: ORDER.index(x[0]))
                del examples[20:]
        require(digest.hexdigest() == pin and sum(counts.values()) == meta['rows'])
        return summarize(meta, counts, examples, pin)
    except (ValueError, KeyError, TypeError, RecursionError, OSError, MemoryError):
        return {'state': FAIL}


def compare(previous, current):
    """Compare coverage across two complete generations. Never close an incident."""
    if FAIL in (previous['state'], current['state']):
        return FAIL
    for field in ('scope', 'rule', 'version', 'environment'):
        if previous[field] != current[field]:
            return POLICY
    if current['generation'] <= previous['generation'] or current['cutoff'] < previous['cutoff']:
        return UNKNOWN
    if UNKNOWN in (current['state'], previous['state']) or current['rows'] != previous['rows']:
        return UNKNOWN
    return {'before': previous['counts'], 'after': current['counts']}


if __name__ == '__main__':
    report = run(sys.stdin.buffer, sys.argv[1] if len(sys.argv) == 2 else None)
    print(encode(report).decode())
    sys.exit(0 if report['state'] == OK else 2 if report['state'] == FAIL else 1)
