"""Nonposting consistency audit; raw execution evidence is not authenticated.
Adapted from the exact V0.5 evidence auditor. Accepts only the two pinned protocols.
"""
import math, json, re, os, stat
from pathlib import Path
from frozen import old, new, sha, wire, require, REPO, REF
from parser_v051 import STAGE_OID, CHECK_OID, BRANCHES, module, cases, witness, summarize, MAX_LOG

BRANCH_HASHES = {
    'a':'7e2520e1adb11c7e1a635ecf84247b20d9c8b5c74740bc46b8a6aafc63dac5ed',
    'b':'a1ac44498a4a427bf2da98a3f03cfaada15657df685ab9a95e18644fd3b1ace8',
    'c':'0518a766a199f4a9f55fe031a125b812f18f74d9ec3a398d9e63b23cfb52b1a0',
    'd':'fa2283e456b980ae947c4fcd2ea77c78c3705402a5b22be8f846f783acfe1bba',
}
NONPOSTING = dict(earned=False, issuance_enabled=False, production_equivalence_certified=False,
                  distinct_value_established=False, amount_minor=None)
PASS = 'PASS_LOCAL_OUTCOME_EQUIVALENCE_REHEARSAL'


def require(ok, message):
    if not ok: raise ValueError(message)


def hexn(x,n):
    return type(x) is str and re.fullmatch(r'[0-9a-f]{'+str(n)+'}',x) is not None


def pairs(items):
    result={}
    for key,value in items:
        require(key not in result,'duplicate JSON field: '+key)
        result[key]=value
    return result


def no_constant(x):
    raise ValueError('non-finite JSON constant: '+x)


def loads(raw):
    return json.loads(raw.decode('utf-8'),object_pairs_hook=pairs,parse_constant=no_constant)


def get(root,name,limit=MAX_LOG):
    require(name in root and isinstance(root[name],bytes),'missing evidence file: '+name)
    data=root[name]; require(len(data)<=limit,'oversized evidence file: '+name)
    return data


def assert_nonposting(x):
    require(all(key in x and x[key] is value for key,value in NONPOSTING.items()),'nonposting boundary changed')


def equal_wire(x,y):
    # JSON booleans must never compare equal to integers.
    return wire(x)==wire(y)


def check_tests(root,label,count):
    log=get(root,label+'-tests.log').decode('utf-8')
    require(re.findall(r'^Ran (\d+) tests? in [0-9.]+s$',log,re.M)==[str(count)]
            and re.search(r'^OK[ \t]*\n?\Z',log,re.M) is not None
            and re.search(r'^FAILED|^OK \(',log,re.M) is None,
            'invalid offline test summary: '+label)


def check_snapshot(before,after,label):
    require(isinstance(before,dict) and set(before)=={'head','tracked_status'}
            and hexn(before['head'],40) and type(before['tracked_status']) is str
            and equal_wire(before,after),'reported checkout state differs: '+label)


def check_environment(root,s,protocol):
    e=s['environment']; d=s['environment_digest']
    require(isinstance(e,dict) and sha(wire(e))==d,'environment digest differs')
    fields={'frozen_ref','formal_conjectures_ref','lean_toolchain','lean_version','lean_binary_sha256',
            'lake_binary_sha256','manifest_sha256','dependency_revisions','staged_sources_sha256',
            'configured_lakefile_sha256','stage_git_blob','checker_git_blob',
            'local_trusted_dependency_cache_assumed','protocol'}
    require(set(e)==fields,'environment fields differ')
    require(e['frozen_ref']==REF and e['stage_git_blob']==STAGE_OID and e['checker_git_blob']==CHECK_OID
            and e['protocol']==protocol
            and e['local_trusted_dependency_cache_assumed'] is True,'environment protocol or trust boundary differs')
    require(all(hexn(e[k],64) for k in ('lean_binary_sha256','lake_binary_sha256','manifest_sha256',
            'staged_sources_sha256','configured_lakefile_sha256')),'malformed environment digest')
    require(hexn(e['formal_conjectures_ref'],40) and e['formal_conjectures_ref']==s['formal_conjectures_required']
            and e['formal_conjectures_ref']==s['fc_before']['head'],'upstream pin differs')
    m=re.fullmatch(r'leanprover/lean4:v(4\.[0-9]+\.[0-9]+(?:-[A-Za-z0-9.]+)?)',e['lean_toolchain'])
    require(m is not None and type(e['lean_version']) is str and
            re.search(r'\bversion '+re.escape(m[1])+r'(?=[,\s)]|$)',e['lean_version']), 'toolchain version differs')
    pins=e['dependency_revisions']
    require(isinstance(pins,dict) and 1<=len(pins)<=100 and all(re.fullmatch(r'[A-Za-z0-9_-]+',k)
            and hexn(v,40) for k,v in pins.items()),'invalid dependency pin list')
    staged=loads(get(root,'staged-sources.json'))
    require(isinstance(staged,list) and 4<=len(staged)<=512 and sha(wire(staged))==e['staged_sources_sha256'],
            'staged source census differs')
    by_module={}; paths=set()
    for row in staged:
        require(isinstance(row,dict) and set(row)=={'module','path','git_blob','sha256'},'invalid source row')
        pm=re.fullmatch(r'(reductions|statements)/([A-Za-z0-9_.\x27-]+)\.lean',row['path'])
        require(pm is not None,'unsafe source path')
        lib,prefix=('OMAReductions','R_') if pm[1]=='reductions' else ('OMAStatements','S_')
        want=lib+'.'+prefix+re.sub(r'[^A-Za-z0-9]','_',pm[2])
        require(row['module']==want and want not in by_module and row['path'] not in paths
                and hexn(row['git_blob'],40) and hexn(row['sha256'],64),'ambiguous or invalid source identity')
        by_module[want]=row;paths.add(row['path'])
    for b,(stem,oid) in BRANCHES.items():
        expected={'module':'OMAReductions.'+module(b),'path':'reductions/'+stem+'.lean',
                  'git_blob':oid,'sha256':BRANCH_HASHES[b]}
        require(equal_wire(by_module.get(expected['module']),expected),'retained branch binding differs: '+b)
    return d


FAIL='FAIL_LOCAL_OUTCOME_EQUIVALENCE_REHEARSAL'
MAX_BUNDLE=24*1024*1024
VERSIONS={
 'lts.local-definitional-conversion.v0.5':(old,'v05',69),
 'lts.local-definitional-conversion.v0.5.1':(new,'v051',77),
}
FIXED_NONPOSTING={**NONPOSTING,'authenticity_established':False,'independent_kernel_execution':False,
                  'credit_denial_authorized':False,'scoring_authorized':False}

def required_files(label):
    files={'result.json':MAX_LOG,'partial-result.json':MAX_LOG,'staged-sources.json':MAX_LOG,
           'v04-tests.log':MAX_LOG,label+'-tests.log':MAX_LOG,'sandbox-write-probe.txt':1024}
    for name in ('build.log','build.stderr',*[f'stage-{b}.{ext}' for b in BRANCHES for ext in ('log','stderr')]):
        files[name]=16*1024*1024
    for c in cases():
        files['LTSWitness_'+c.id+'.lean']=65536
        files[c.id+'.jsonl']=MAX_LOG;files[c.id+'.stderr']=MAX_LOG
    return files

def version(s):
    require(isinstance(s,dict) and isinstance(s.get('environment'),dict),'complete result with environment required')
    protocol=s['environment'].get('protocol')
    require(protocol in VERSIONS,'unsupported local protocol')
    return protocol,VERSIONS[protocol]

def read_regular(root,name,limit):
    # Fixed flat names only. Read once and audit the captured bytes; no symlink or FIFO traversal.
    require(Path(name).name==name,'unsafe evidence name')
    fd=os.open(root/name,os.O_RDONLY|os.O_NOFOLLOW|os.O_NONBLOCK)
    with os.fdopen(fd,'rb') as f:
        st=os.fstat(f.fileno());require(stat.S_ISREG(st.st_mode) and st.st_size<=limit,'unsafe or oversized evidence: '+name)
        raw=f.read(limit+1)
    require(len(raw)<=limit,'oversized evidence: '+name)
    return raw

def capture(root):
    root=Path(root).expanduser().resolve();require(root.is_dir(),'evidence directory missing')
    raw=read_regular(root,'result.json',MAX_LOG)
    _,(_,label,_)=version(loads(raw));files={'result.json':raw};total=len(raw)
    for name,limit in required_files(label).items():
        if name=='result.json':continue
        files[name]=read_regular(root,name,min(limit,MAX_BUNDLE-total));total+=len(files[name])
    require(total<=MAX_BUNDLE,'bundle size exceeds local bound')
    return files

def audit(files):
    s=loads(get(files,'result.json'));protocol,(original,label,count)=version(s)
    limits=required_files(label)
    require(set(files)==set(limits) and sum(map(len,files.values()))<=MAX_BUNDLE,'incomplete or excessive file census')
    for name,limit in limits.items():get(files,name,limit)
    require(s['repository']==REPO and s['frozen_ref']==REF,'wrong repository or frozen ref')
    assert_nonposting(s)
    require(s['overall']==PASS or (original is old and s['overall']==FAIL),'not a completed supported local run')
    require(s['reason'] is None and equal_wire(s['offline_tests'],{'v04':56,label:count}),'invalid offline summary')
    check_tests(files,'v04',56);check_tests(files,label,count)
    require(s['sandbox_external_write_probe']=='denied' and get(files,'sandbox-write-probe.txt')==b'unchanged\n','sandbox probe differs')
    require(type(s['source_blobs_verified']) is int and s['source_blobs_verified']==6 and hexn(s['catalog_sha256'],64)
            and s['stage_git_blob']==STAGE_OID and s['checker_git_blob']==CHECK_OID,'source census differs')
    check_snapshot(s['repo_before'],s['repo_after'],'repository');check_snapshot(s['fc_before'],s['fc_after'],'formal-conjectures')
    build=s['build']
    require(type(build['exit_code']) is int and build['exit_code']==0 and build['timed_out'] is False
            and type(build['seconds']) in (int,float) and math.isfinite(build['seconds']) and build['seconds']>=0,'build did not report success')
    d=check_environment(files,s,protocol)
    rows=s['comparisons'];expected=cases()
    require(isinstance(rows,list) and len(rows)==len(expected),'incomplete comparison census')
    partial=loads(get(files,'partial-result.json'));assert_nonposting(partial)
    expected_partial={k:v for k,v in s.items() if k not in ('summary','repo_after','fc_after')}
    expected_partial['overall']='BLOCKED'
    require(equal_wire(partial,expected_partial),'partial checkpoint differs')
    # Reconstruct and reclassify the exact 19 witnesses. Preserve original failure.
    replay=[];changed=[];nonces=set();edges=[]
    for c,r in zip(expected,rows):
        require(isinstance(r,dict) and (r['id'],r['group'],r['left'],r['right'],r['expected'])==
                (c.id,c.group,c.left,c.right,c.expected),'wrong comparison identity or order')
        require(r['environment_digest']==d and type(r['return_code']) is int and
                type(r['elapsed_seconds']) in (int,float) and math.isfinite(r['elapsed_seconds']) and r['elapsed_seconds']>=0,'wrong comparison environment or process record')
        name='LTSWitness_'+c.id+'.lean';source=get(files,name,65536)
        matches=re.findall(r'^#print "(LTS_EQ_[0-9a-f]{48})"$',source.decode(),re.M)
        require(len(matches)==1 and matches[0] not in nonces,'missing or reused witness marker: '+c.id)
        nonce=matches[0];nonces.add(nonce)
        exact,meta=witness(c,nonce)
        require(source==exact.encode() and sha(source)==r['witness_sha256'],'witness differs: '+c.id)
        stdout=get(files,c.id+'.jsonl');stderr=get(files,c.id+'.stderr')
        require(sha(stdout)==r['stdout_sha256'] and sha(stderr)==r['stderr_sha256'],'comparison log digest differs: '+c.id)
        for line in stdout.splitlines():
            if line.strip():loads(line)
        orig=original.classify(original.cases()[len(replay)],meta,name,r['return_code'],stdout)
        require(all(k in r and equal_wire(r[k],v) for k,v in orig.items()),'original reported classification differs: '+c.id)
        actual=new.classify(c,meta,name,r['return_code'],stdout)
        require(actual['passed'] is True,'corrected classification is not passing: '+c.id)
        if not equal_wire(orig,actual):
            require(original is old and c.id=='forbidden_axiom' and orig['passed'] is False
                    and actual['status']=='expected_axiom_rejection' and 'fabricated' in actual['axioms'], 'unexpected reclassification')
            changed.append(c.id)
        replay.append({**r,**actual})
        if c.group=='real':
            require(actual['status']=='local_definitional_equality','not a positive real edge')
            edges.append({'case':c.id,'left':c.left,'right':c.right,'witness_sha256':r['witness_sha256'],
                          'stdout_sha256':r['stdout_sha256'],'stderr_sha256':r['stderr_sha256'],'axioms':actual['axioms']})
    original_summary=original.summarize(rows);summary=summarize(replay)
    require(equal_wire(original_summary,s['summary']) and summary['all_passed'] is True,'replayed summary differs')
    require((s['overall']==PASS and original_summary['all_passed'] and not changed) or
            (s['overall']==FAIL and not original_summary['all_passed'] and changed==['forbidden_axiom']), 'reported status is inconsistent')
    return {'status':'PASS_LOCAL_EVIDENCE_RECLASSIFIED_ONLY' if changed else 'PASS_LOCAL_EVIDENCE_CONSISTENCY_ONLY',
            'protocol':protocol,'reported_status':s['overall'],'environment_digest':d,'result_sha256':sha(files['result.json']),
            'changed':changed,'original_summary':original_summary,'reclassified_summary':summary,'edges':edges,
            'local_consistency_passed':True,**FIXED_NONPOSTING}

def parse_report(raw):
    """Store the exact *claim* from the returned V0.5 audit; never synthesize edges."""
    s=loads(raw)
    fields=set(NONPOSTING)|{'authenticity_established','changed','environment_digest','independent_kernel_execution','local_consistency_passed',
                           'original_summary','reclassified_summary','reported_status','result_sha256','status'}
    require(isinstance(s,dict) and set(s)==fields,'unsupported report shape')
    assert_nonposting(s)
    require(s['authenticity_established'] is False and s['independent_kernel_execution'] is False
            and s['local_consistency_passed'] is True and s['status']=='PASS_LOCAL_EVIDENCE_RECLASSIFIED_ONLY'
            and s['reported_status']==FAIL and s['changed']==['forbidden_axiom']
            and hexn(s['result_sha256'],64) and hexn(s['environment_digest'],64),'unsupported or elevated reported status')
    a,b=s['original_summary'],s['reclassified_summary']
    expected={'real_passed':9,'real_total':9,'controls_passed':10,'controls_total':10,'complete_local_groups':3,
              'local_anchor_edges':{h:['b','c','d'] for h in ('H1','H2','H3')},'all_passed':True,**NONPOSTING}
    require(equal_wire(b,expected) and equal_wire(a,{**expected,'controls_passed':9,'all_passed':False}),'reported summary differs from fixed cohort')
    return s
