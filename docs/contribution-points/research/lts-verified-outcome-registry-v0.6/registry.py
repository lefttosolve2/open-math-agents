"""Bounded local evidence registry. No authenticated execution, credit or scoring authority.
Relationships are derived from retained evidence, never from caller-entered edges.
"""
import sqlite3
from pathlib import Path
from contextlib import contextmanager
from collections import defaultdict
from frozen import catalogue, sha, wire, require, REPO, REF
from bundle_audit import audit, capture, parse_report, loads, FIXED_NONPOSTING, hexn, read_regular, MAX_BUNDLE

SCHEMA='lts.outcome-registry.local.v0.6'
MAX_RECORDS=16
MAX_REPORT=65536
DDL='''
CREATE TABLE metadata (singleton INTEGER PRIMARY KEY CHECK(singleton=1), schema_id TEXT NOT NULL, repository TEXT NOT NULL, frozen_ref TEXT NOT NULL);
CREATE TABLE evidence (id TEXT PRIMARY KEY, kind TEXT NOT NULL CHECK(kind IN ('reported_summary','raw_bundle')), result_sha256 TEXT NOT NULL, environment_digest TEXT NOT NULL, manifest BLOB NOT NULL);
CREATE UNIQUE INDEX one_raw_per_result ON evidence(result_sha256) WHERE kind='raw_bundle';
CREATE TABLE files (evidence_id TEXT NOT NULL REFERENCES evidence(id), name TEXT NOT NULL, body BLOB NOT NULL, PRIMARY KEY(evidence_id,name)) WITHOUT ROWID;
CREATE TABLE withdrawals (evidence_id TEXT PRIMARY KEY REFERENCES evidence(id), reason TEXT NOT NULL) WITHOUT ROWID;
'''
TRIGGERS='\n'.join(f"CREATE TRIGGER immutable_{table}_{operation} BEFORE {operation.upper()} ON {table} BEGIN SELECT RAISE(ABORT,'immutable registry history'); END;" for table in ('metadata','evidence','files','withdrawals') for operation in ('update','delete'))

def manifest(files):
    return {name:{'sha256':sha(body),'bytes':len(body)} for name,body in sorted(files.items())}

def evidence_id(kind,files):
    return sha(wire([SCHEMA,kind,manifest(files)]))

def describe(kind,files):
    if kind=='reported_summary':
        require(set(files)=={'reported-audit.json'} and len(files['reported-audit.json'])<=MAX_REPORT,'invalid summary census')
        report=parse_report(files['reported-audit.json'])
        return {'status':'REPORTED_SUMMARY_ONLY','reported_audit_status':report['status'],
                'reported_status':report['reported_status'],'reported_counts':report['reclassified_summary'],
                'original_summary':report['original_summary'],'result_sha256':report['result_sha256'],
                'environment_digest':report['environment_digest'],'edges':[],
                'local_consistency_passed':False,**FIXED_NONPOSTING}
    require(kind=='raw_bundle','unknown evidence kind')
    return audit(files)

def schema_objects(db):
    return list(db.execute("SELECT type,name,sql FROM sqlite_master WHERE name NOT LIKE 'sqlite_%' ORDER BY type,name"))

class Registry:
    def __init__(self,path):
        self.occurrences=catalogue(); self.by_decl={r['declaration']:r for r in self.occurrences}
        p=Path(path).expanduser().absolute()
        require(p.parent.is_dir() and not p.is_symlink() and (not p.exists() or p.is_file()),'unsafe registry path')
        self.db=sqlite3.connect(p,timeout=5,isolation_level=None)
        self.db.execute('PRAGMA foreign_keys=ON');self.db.execute('PRAGMA trusted_schema=OFF')
        try:
            # Schema census, not a claim of tamper-proof storage against a DB owner.
            with sqlite3.connect(':memory:') as expected:
                expected.executescript(DDL+TRIGGERS);template=schema_objects(expected)
            with self.transaction(write=True):
                if not schema_objects(self.db):
                    # executescript would implicitly commit; apply complete statements individually.
                    buf=''
                    for line in (DDL+TRIGGERS).splitlines(keepends=True):
                        buf+=line
                        if sqlite3.complete_statement(buf):self.db.execute(buf);buf=''
                    require(not buf.strip(),'incomplete registry schema')
                    self.db.execute('INSERT INTO metadata VALUES(1,?,?,?)',(SCHEMA,REPO,REF))
                require(schema_objects(self.db)==template,'unexpected registry schema; refuse unrelated database')
                require(self.db.execute('SELECT * FROM metadata').fetchall()==[(1,SCHEMA,REPO,REF)],'wrong registry scope')
        except BaseException:
            self.db.close();raise
    def __enter__(self):return self
    def __exit__(self,*exc):self.db.close()
    @contextmanager
    def transaction(self,write=False):
        self.db.execute('BEGIN IMMEDIATE' if write else 'BEGIN')
        try:
            yield
            self.db.execute('COMMIT')
        except BaseException:
            if self.db.in_transaction:self.db.execute('ROLLBACK')
            raise
    def ingest_summary(self,path):
        p=Path(path).expanduser().absolute();raw=read_regular(p.parent,p.name,MAX_REPORT)
        return self._ingest('reported_summary',{'reported-audit.json':raw})
    def ingest_bundle(self,path):return self._ingest('raw_bundle',capture(path))
    def _ingest(self,kind,files):
        # Validate before opening a write transaction. Commit exactly those audited bytes.
        description=describe(kind,files);eid=evidence_id(kind,files);m=wire(manifest(files))
        result=description['result_sha256'];env=description['environment_digest']
        with self.transaction(write=True):
            existing=self.db.execute('SELECT kind,result_sha256,environment_digest,manifest FROM evidence WHERE id=?',(eid,)).fetchone()
            if existing:
                require(existing==(kind,result,env,m) and self._files(eid)==files,'evidence replay differs')
                withdrawn=bool(self.db.execute('SELECT 1 FROM withdrawals WHERE evidence_id=?',(eid,)).fetchone())
                return {'status':'EXACT_REPLAY_WITHDRAWN' if withdrawn else 'EXACT_REPLAY','evidence_id':eid,'kind':kind,**FIXED_NONPOSTING}
            require(self.db.execute('SELECT count(*) FROM evidence').fetchone()[0]<MAX_RECORDS,'local registry record bound exceeded')
            if kind=='raw_bundle':
                require(not self.db.execute("SELECT 1 FROM evidence WHERE kind='raw_bundle' AND result_sha256=?",(result,)).fetchone(),'same original result with different retained bytes')
            self.db.execute('INSERT INTO evidence VALUES(?,?,?,?,?)',(eid,kind,result,env,m))
            self.db.executemany('INSERT INTO files VALUES(?,?,?)',((eid,n,b) for n,b in sorted(files.items())))
        return {'status':'RETAINED','evidence_id':eid,'kind':kind,'admission_status':description['status'],
                'local_relationship_edges':len(description['edges']),**FIXED_NONPOSTING}
    def _files(self,eid):
        counts=self.db.execute('SELECT count(*),coalesce(sum(length(body)),0) FROM files WHERE evidence_id=?',(eid,)).fetchone()
        require(0<counts[0]<=80 and counts[1]<=MAX_BUNDLE,'stored file census exceeds bound')
        return dict(self.db.execute('SELECT name,body FROM files WHERE evidence_id=? ORDER BY name',(eid,)))
    def withdraw(self,eid,reason):
        require(hexn(eid,64) and type(reason) is str and 0<len(reason.strip())<=500 and len(reason)<=500,'invalid withdrawal')
        with self.transaction(write=True):
            require(self.db.execute('SELECT 1 FROM evidence WHERE id=?',(eid,)).fetchone() is not None,'unknown evidence')
            previous=self.db.execute('SELECT reason FROM withdrawals WHERE evidence_id=?',(eid,)).fetchone()
            if previous:require(previous==(reason,),'withdrawal already recorded with different reason')
            else:self.db.execute('INSERT INTO withdrawals VALUES(?,?)',(eid,reason))
        return {'status':'EXACT_WITHDRAWAL_REPLAY' if previous else 'WITHDRAWN','evidence_id':eid,**FIXED_NONPOSTING}
    def snapshot(self):
        # Single SQLite read snapshot. Derive edges again from immutable retained bytes, not stored verdict flags.
        reports=[];runs=[];graphs=defaultdict(list)
        with self.transaction():
            require(self.db.execute('SELECT count(*) FROM evidence').fetchone()[0]<=MAX_RECORDS,'registry exceeds local record bound')
            rows=self.db.execute('SELECT id,kind,result_sha256,environment_digest,manifest FROM evidence ORDER BY id').fetchall()
            withdrawals=dict(self.db.execute('SELECT evidence_id,reason FROM withdrawals'))
            require(set(withdrawals)<=set(r[0] for r in rows),'orphan withdrawal')
            require(not self.db.execute('PRAGMA foreign_key_check').fetchall(),'broken registry references')
            for eid,kind,result,env,m in rows:
                files=self._files(eid);require(eid==evidence_id(kind,files) and m==wire(manifest(files)),'stored evidence digest differs')
                desc=describe(kind,files)
                require((desc['result_sha256'],desc['environment_digest'])==(result,env),'stored evidence scope differs')
                item={'evidence_id':eid,'kind':kind,'withdrawn':eid in withdrawals,'withdrawal_reason':withdrawals.get(eid),**desc}
                if kind=='reported_summary':reports.append(item)
                else:
                    runs.append(item)
                    if eid not in withdrawals:graphs[env].append(item)
        # Summary links are informational and never add or remove a relationship.
        for report in reports:
            same=[r for r in runs if r['result_sha256']==report['result_sha256']]
            matches=[r['evidence_id'] for r in same if r['environment_digest']==report['environment_digest'] and
                     wire(r['reclassified_summary'])==wire(report['reported_counts']) and wire(r['original_summary'])==wire(report['original_summary']) and
                     r['status']==report['reported_audit_status'] and r['reported_status']==report['reported_status']]
            report['raw_bundle_link_status']='matches_retained_bundle' if matches else 'conflicting_retained_bundle' if same else 'raw_bundle_missing'
            report['matching_raw_evidence_ids']=matches
        environments=[]
        for env,items in sorted(graphs.items()):
            # Do not combine evidence from different environment digests or promote inferred edges to direct witnesses.
            edges={}
            for run in items:
                for e in run['edges']:
                    a,b=self.by_decl[e['left']],self.by_decl[e['right']]
                    key=e['case'];entry=edges.setdefault(key,{'case':key,'left_id':a['id'],'right_id':b['id'],'hypothesis':a['hypothesis'],'witnesses':[]})
                    require((entry['left_id'],entry['right_id'])==(a['id'],b['id']),'conflicting endpoint binding')
                    entry['witnesses'].append({'evidence_id':run['evidence_id'],**e})
            require(len(edges)==9,'incomplete local group census')
            groups=[]
            for h in ('H1','H2','H3'):
                group_edges=[e for e in edges.values() if e['hypothesis']==h]
                members=sorted({e[k] for e in group_edges for k in ('left_id','right_id')})
                require(len(group_edges)==3 and len(members)==4,'incomplete star')
                groups.append({'id':sha(wire([SCHEMA,env,members])),'hypothesis':h,'member_ids':members,
                               'direct_cases':sorted(e['case'] for e in group_edges),
                               'state':'local_consistency_only',**FIXED_NONPOSTING})
            environments.append({'environment_digest':env,'state':'local_consistency_only','direct_edges':list(edges.values()),'groups':groups,
                                 **FIXED_NONPOSTING})
        candidate_buckets=defaultdict(list)
        for r in self.occurrences:candidate_buckets[r['source_digest']].append(r['id'])
        return {'schema':SCHEMA,'repository':REPO,'frozen_ref':REF,'occurrences':self.occurrences,
                'candidate_groups':[sorted(v) for _,v in sorted(candidate_buckets.items()) if len(v)>1],
                'reported_summaries':reports,'audited_local_runs':runs,'active_local_environments':environments,
                'production_verified_relationships':0,'actual_awards':0,**FIXED_NONPOSTING}
    def lookup(self,selector):
        snap=self.snapshot();found=[r for r in snap['occurrences'] if selector in (r['id'],r['declaration'],r['branch']+'.'+r['hypothesis'])]
        require(len(found)==1,'unknown or ambiguous occurrence selector');r=found[0];rid=r['id']
        hints=[x for x in snap['occurrences'] if x['id']!=rid and x['source_digest']==r['source_digest']]
        groups=[]
        for env in snap['active_local_environments']:
            for group in env['groups']:
                if rid in group['member_ids']:
                    groups.append({'environment_digest':env['environment_digest'],**group,
                                   'members':[x for x in snap['occurrences'] if x['id'] in group['member_ids']]})
        return {'occurrence':r,'state':'local_consistency_only' if groups else 'candidate_only' if hints else 'unresolved_no_candidate',
                'candidate_hints':hints,'local_groups':groups,'proof_reuse_authorized':False,'novelty_established':False,
                **FIXED_NONPOSTING}
