"""Re-audit the user's retained V0.6 database on a disposable copy; no network."""
import hashlib,json,sqlite3,sys,tempfile,zipfile
from pathlib import Path
ROOT=Path(__file__).resolve().parent
V06_SHA='90f07fb20fa2dec9abda7f13d998c445f53abf86e1e40644f380579f21ef731c'
INPUT_SHA='53349cc50bd2c73d6cdea40de5eebc6e6e7754cfcea61b8c2195c1b47571e371'
OBS_SHA='f938092af6ac0fc0ed10b5ea39dbb330d714261eb6580bd0ff24e0cf979da427'
DB_SHA='27f7ddbfa6f644d1d4926b480e1fa07800a1c236108b8e4d1a385b7c74539ffb'
REPO='lefttosolve2/open-math-agents'; REF='7b89561ebeec8b0fd1d224c8a0363128371f9de8'

def sha(raw):return hashlib.sha256(raw).hexdigest()
def require(ok,message):
    if not ok:raise ValueError(message)
def wire(obj):return json.dumps(obj,sort_keys=True,separators=(',',':'),ensure_ascii=True,allow_nan=False).encode()
def strict_load(raw):
    def pairs(xs):
        d={}
        for k,v in xs:
            require(k not in d,'duplicate JSON field');d[k]=v
        return d
    return json.loads(raw,object_pairs_hook=pairs,parse_constant=lambda x: (_ for _ in ()).throw(ValueError('nonfinite JSON')))
def pinned(path,digest):
    raw=path.read_bytes();require(sha(raw)==digest,'pinned input changed: '+path.name);return raw

def audit_actual():
    import io,subprocess
    base=pinned(ROOT/'baselines/v06.zip',V06_SHA)
    inp=pinned(ROOT/'evidence/actual-import.zip',INPUT_SHA)
    obs=strict_load(pinned(ROOT/'evidence/github-observations.json',OBS_SHA))
    with tempfile.TemporaryDirectory(prefix='lts-proof-evidence-') as td:
        td=Path(td)
        # Only the exact previously qualified archive is extracted, after its hash is checked.
        with zipfile.ZipFile(io.BytesIO(base)) as z:z.extractall(td)
        impl=td/'lts-verified-outcome-registry-v0.6'
        with zipfile.ZipFile(io.BytesIO(inp)) as z:
            require(set(z.namelist())=={'registry.sqlite3','registry-view.json','import-receipt.json'} and len(z.namelist())==3,'input census differs')
            db_bytes=z.read('registry.sqlite3');expected_view=strict_load(z.read('registry-view.json'));receipt=strict_load(z.read('import-receipt.json'))
        require(sha(db_bytes)==DB_SHA,'database pin differs');db=td/'copy.sqlite3';db.write_bytes(db_bytes)
        # Import V0.6 in a separate process to avoid mixing frozen modules into the new adapter.
        script='''import json,sqlite3,sys,pathlib
from registry import Registry
p=pathlib.Path(sys.argv[1]);raw=p.parent/'raw';raw.mkdir()
with Registry(p) as r:
 assert r.db.execute('pragma integrity_check').fetchall()==[('ok',)]
 assert not r.db.execute('pragma foreign_key_check').fetchall()
 view=r.snapshot();eid=view['audited_local_runs'][0]['evidence_id']
 files=r._files(eid)
 for n,b in files.items():
  assert pathlib.Path(n).name==n
  (raw/n).write_bytes(b)
 replay=r.ingest_bundle(raw);assert replay['status']=='EXACT_REPLAY'
 assert r.snapshot()==view
 print(json.dumps({'view':view,'replay':replay,'file_count':len(files),'byte_count':sum(map(len,files.values()))}))'''
        run=subprocess.run([sys.executable,'-B','-c',script,str(db)],cwd=impl,env={'PATH':'/usr/bin:/bin'},capture_output=True,check=True,timeout=60)
        check=strict_load(run.stdout);view=check['view'];require(view==expected_view,'rederived view differs from export')
        require(sha(db.read_bytes())==DB_SHA,'database changed on replay')
        require(len(view['audited_local_runs'])==1 and len(view['active_local_environments'])==1 and len(view['occurrences'])==16,'unexpected real census')
        run=view['audited_local_runs'][0];env=view['active_local_environments'][0]
        require(receipt['status']=='RETAINED' and receipt['kind']=='raw_bundle' and receipt['evidence_id']==run['evidence_id'] and receipt['admission_status']==run['status'] and receipt['local_relationship_edges']==len(env['direct_edges'])==9,'import receipt differs')
        require(len(env['groups'])==3 and check['file_count']==73 and view['actual_awards']==0 and view['production_verified_relationships']==0,'scope changed')
    occ={(r['branch'],r['hypothesis']):r for r in view['occurrences']};normalized=[];candidates=[]
    for r in obs['proofs']:
        raw=(ROOT/'evidence'/r['file']).read_bytes()
        require(sha(raw)==r['sha256'] and hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==r['git_blob'],'proof blob differs')
        o=occ[(r['branch'],r['hypothesis'])];stem=o['path'].split('/')[-1][:-5]
        require(r['path']=='proofs/'+stem+'.H2.lean' and ('theorem OMA.solution : '+o['declaration']+' := by').encode() in raw,'proof occurrence binding differs')
        normalized.append(raw.replace(stem.encode(),b'SCOPE').replace(stem.replace('.','_').encode(),b'SCOPE'))
        candidates.append({**r,'occurrence_id':o['id'],'proposition_blob':o['git_blob'],'target_declaration':o['declaration'],
                           'pr':obs['pr'],'head':obs['head'],'landing':obs['landing'],'pr_author_github_id':obs['pr_author_github_id'],
                           'source_status':'public_repository_observation_only','authenticated_checker_receipt':False})
    require(len(candidates)==3 and len(set(normalized))==1,'unexpected source comparison')
    return {'status':'PASS_ACTUAL_RETAINED_REGISTRY_REAUDIT','database_sha256':DB_SHA,'file_count':check['file_count'],'byte_count':check['byte_count'],
            'exact_replay':True,'database_unchanged':True,'view_reproduced':True,'view':view,'proof_candidates':candidates,
            'same_script_after_explicit_target_replacement':True,'observation_sha256':OBS_SHA,
            'authenticated_checker_receipts':0,'production_verified_relationships':0,'proof_reuse_authorized':False,'scoring_authorized':False,'actual_awards':0}

if __name__=='__main__':print(json.dumps(audit_actual(),indent=2,sort_keys=True))
