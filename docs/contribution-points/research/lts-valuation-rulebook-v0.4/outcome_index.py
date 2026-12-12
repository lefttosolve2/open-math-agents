"""Local candidate discovery only. No Lean execution, award or equivalence authority.
SQLite stores immutable occurrence identities in one frozen corpus. Fingerprints
are hints, including any opaque future typed fingerprint. No caller assertion
can promote a candidate to a mathematical outcome or create an award.
"""
from dataclasses import dataclass, asdict
import hashlib
import json
import re
import sqlite3

SCHEMA = 'lts.outcome-index.prototype.v0.4'
MAX_RESULTS = 32
MAX_COHORT = 4096
SHA = re.compile(r'[0-9a-f]{64}', re.ASCII)
OID = re.compile(r'[0-9a-f]{40}', re.ASCII)
PATH = re.compile(r'(proofs|reductions|statements)/[A-Za-z0-9_.\x27-]+\.lean', re.ASCII)
DECL = re.compile(r'[A-Za-z_][A-Za-z0-9_.\x27]*', re.ASCII)
REPO = re.compile(r'[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+', re.ASCII)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(x):
    return hashlib.sha256(x if isinstance(x, bytes) else x.encode('utf-8')).hexdigest()


def wire(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=True, allow_nan=False)


def hex64(value):
    return type(value) is str and SHA.fullmatch(value) is not None


def matches(pattern, value, maxlen):
    return type(value) is str and 0 < len(value) <= maxlen and pattern.fullmatch(value) is not None


def nonposting():
    return dict(mathematical_equivalence_certified=False, distinct_value_established=False,
                amount_minor=None, earned=False, issuance_enabled=False)


@dataclass(frozen=True)
class Occurrence:
    repo: str
    ref: str
    path: str
    blob_sha256: str
    declaration: str
    source_digest: str
    context_digest: str | None = None
    type_digest: str | None = None

    def __post_init__(self):
        require(matches(REPO, self.repo, 200), 'invalid repository')
        require(matches(OID, self.ref, 40), 'invalid frozen commit')
        require(matches(PATH, self.path, 512), 'invalid artifact path')
        require(matches(DECL, self.declaration, 512), 'invalid declaration')
        require(hex64(self.blob_sha256) and hex64(self.source_digest), 'invalid content fingerprint')
        require((self.context_digest is None and self.type_digest is None) or
                (hex64(self.context_digest) and hex64(self.type_digest)), 'incomplete typed hint')

    @property
    def id(self):
        # Identity names a declaration occurrence, not a proof, author or award.
        return digest(wire([SCHEMA, self.repo, self.ref, self.path, self.blob_sha256, self.declaration]))

    @property
    def keys(self):
        keys = [('source', self.source_digest)]
        if self.type_digest is not None:
            keys.append(('typed', self.context_digest, self.type_digest))
        return tuple(keys)


DDL = '''
CREATE TABLE IF NOT EXISTS metadata (singleton INTEGER PRIMARY KEY CHECK (singleton=1),
    schema_id TEXT NOT NULL, repo TEXT NOT NULL, ref TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS occurrences (
    id TEXT PRIMARY KEY, repo TEXT NOT NULL, ref TEXT NOT NULL, path TEXT NOT NULL,
    blob_sha256 TEXT NOT NULL, declaration TEXT NOT NULL, source_digest TEXT NOT NULL,
    context_digest TEXT, type_digest TEXT,
    CHECK ((context_digest IS NULL) = (type_digest IS NULL))
) WITHOUT ROWID;
CREATE INDEX IF NOT EXISTS by_source ON occurrences (source_digest,id);
CREATE INDEX IF NOT EXISTS by_typed ON occurrences (context_digest,type_digest,id);
CREATE TABLE IF NOT EXISTS comparison_jobs (
    left_id TEXT NOT NULL REFERENCES occurrences(id), right_id TEXT NOT NULL REFERENCES occurrences(id),
    state TEXT NOT NULL DEFAULT 'pending_comparison' CHECK (state='pending_comparison'),
    CHECK (left_id < right_id), PRIMARY KEY(left_id,right_id)
) WITHOUT ROWID;
'''
SOURCE_SQL = 'SELECT id FROM occurrences WHERE source_digest=? ORDER BY id LIMIT ?'
TYPED_SQL = 'SELECT id FROM occurrences WHERE context_digest=? AND type_digest=? ORDER BY id LIMIT ?'
FIELDS = tuple(Occurrence.__dataclass_fields__)


class OutcomeIndex:
    def __init__(self, path, repo, ref):
        require(matches(REPO, repo, 200) and matches(OID, ref, 40), 'invalid corpus')
        self.repo, self.ref = repo, ref
        self.db = sqlite3.connect(path, timeout=1.0)
        self.db.execute('PRAGMA foreign_keys=ON')
        try:
            existing={r[0] for r in self.db.execute("SELECT name FROM sqlite_master WHERE type='table' AND name NOT LIKE 'sqlite_%'")}
            if existing:
                require(existing == {'metadata','occurrences','comparison_jobs'}, 'refuse unrelated database')
                require(self.db.execute('SELECT schema_id,repo,ref FROM metadata WHERE singleton=1').fetchone()
                        == (SCHEMA, repo, ref), 'wrong schema or frozen corpus')
            else:
                self.db.executescript(DDL)
                with self.db:
                    self.db.execute('INSERT INTO metadata VALUES (1,?,?,?)', (SCHEMA, repo, ref))
        except BaseException:
            self.db.close()
            raise

    def close(self):
        self.db.close()

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()

    def insert_many(self, rows):
        """One local transaction, exact replay only. No overwrite of evidence."""
        new = 0
        with self.db:
            for row in rows:
                require(type(row) is Occurrence and (row.repo, row.ref) == (self.repo, self.ref), 'wrong occurrence corpus')
                values = (row.id, *(getattr(row, f) for f in FIELDS))
                cur = self.db.execute('INSERT INTO occurrences VALUES (?,?,?,?,?,?,?,?,?) ON CONFLICT(id) DO NOTHING', values)
                if cur.rowcount:
                    new += 1
                else:
                    require(self.db.execute('SELECT * FROM occurrences WHERE id=?', (row.id,)).fetchone() == values,
                            'conflicting immutable occurrence')
        return new

    def get(self, identity):
        require(hex64(identity), 'invalid occurrence identity')
        row = self.db.execute('SELECT * FROM occurrences WHERE id=?', (identity,)).fetchone()
        require(row is not None, 'unknown occurrence')
        obs = Occurrence(*row[1:])
        require(obs.id == identity and (obs.repo, obs.ref) == (self.repo, self.ref), 'occurrence binding mismatch')
        return obs

    def search(self, identity, limit=8):
        """Two bounded index seeks; no COUNT or broad similarity search.
        More than limit candidates is explicit. No match is NOT evidence of novelty.
        """
        require(type(limit) is int and 1 <= limit <= MAX_RESULTS, 'invalid candidate limit')
        row = self.get(identity)
        # A read may see a partial snapshot if an independent writer is active.
        # Production must bind coverage to its own checkpoint. Prototype never
        # treats results as complete mathematical coverage.
        lanes = []
        if row.type_digest is not None:
            lanes.append(('typed_hint', TYPED_SQL, (row.context_digest, row.type_digest, limit+2)))
        lanes.append(('source_hint', SOURCE_SQL, (row.source_digest, limit+2)))
        candidates = {}
        scanned = 0
        for reason, query, args in lanes:
            hits = self.db.execute(query, args).fetchall()
            scanned += len(hits)
            for (hit,) in hits:
                if hit != row.id:
                    candidates.setdefault(hit, []).append(reason)
        ordered = sorted(candidates, key=lambda x: ('typed_hint' not in candidates[x], x))
        return dict(occurrence_id=row.id,
                    status='comparison_pending' if ordered else 'no_indexed_hint_not_novelty',
                    candidates=[dict(occurrence_id=x, hints=candidates[x]) for x in ordered[:limit]],
                    truncated=len(ordered)>limit, hint_rows_returned=scanned,
                    mathematical_coverage_complete=False, **nonposting())

    def enqueue(self, pairs):
        """Idempotent local plan; no execution or authoritative comparison state."""
        new = 0
        with self.db:
            for a,b in pairs:
                left,right = sorted((a,b))
                require(left != right, 'self comparison')
                l,r = self.get(left),self.get(right)
                require(bool(set(l.keys) & set(r.keys)), 'no indexed comparison hint')
                new += self.db.execute('INSERT INTO comparison_jobs(left_id,right_id) VALUES (?,?) '
                    'ON CONFLICT(left_id,right_id) DO NOTHING', (left,right)).rowcount
        return new

    def plans(self):
        return [r[3] for r in self.db.execute('EXPLAIN QUERY PLAN '+SOURCE_SQL, ('0'*64,10))], \
            [r[3] for r in self.db.execute('EXPLAIN QUERY PLAN '+TYPED_SQL, ('0'*64,'1'*64,10))]


def anchor_plan(rows):
    """Bounded offline cohort planner. One star per hint bucket, never union
    classes on the basis of hints. Rejected/failed comparisons do not close a bucket.
    No completeness claim: later work may require additional comparisons.
    """
    groups={}; seen={}
    for count,row in enumerate(rows,1):
        require(count<=MAX_COHORT, 'cohort exceeds offline plan bound')
        require(type(row) is Occurrence, 'invalid observation')
        require(row.id not in seen or seen[row.id]==row, 'conflicting occurrence in plan')
        seen[row.id]=row
        require(len(seen)<=MAX_COHORT, 'cohort exceeds offline plan bound')
    require(len({(r.repo,r.ref) for r in seen.values()})<=1,'mixed corpus plan')
    for row in seen.values():
        for key in row.keys:
            groups.setdefault(key,[]).append(row.id)
    pairs=set(); counts=[]
    for key, ids in sorted(groups.items()):
        members=sorted(ids, key=lambda i:(seen[i].path,seen[i].declaration,i))
        if len(members)<2:
            continue
        for member in members[1:]:
            pairs.add(tuple(sorted((members[0],member))))
        counts.append(dict(hint=key[0],fingerprint=key[-1],members=members,anchor=members[0],
                           all_pairs=len(members)*(len(members)-1)//2,anchor_pairs=len(members)-1))
    return dict(groups=counts,pairs=sorted(pairs),status='comparison_plan_only',**nonposting())
