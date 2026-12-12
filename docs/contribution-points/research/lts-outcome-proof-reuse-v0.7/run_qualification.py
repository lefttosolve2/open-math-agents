#!/usr/bin/env python3
"""Offline V0.7 qualification; no network, Lean, Git checkout or production signer."""
import io,json,re,subprocess,sys,tempfile,zipfile
from pathlib import Path
from actual_evidence import ROOT,V06_SHA,pinned,require,sha,audit_actual
from receipt_contract import FLAGS,find_candidates

def run():
    seen=set()
    for line in (ROOT/'SHA256SUMS.txt').read_text().splitlines():
        digest,name=line.split('  ',1);p=Path(name)
        require(not p.is_absolute() and '..' not in p.parts and name not in seen,'unsafe checksum path')
        f=ROOT/p;require(f.is_file() and not f.is_symlink() and sha(f.read_bytes())==digest,'checksum differs: '+name);seen.add(name)
    require({'actual_evidence.py','receipt_contract.py','test_receipts.py','run_qualification.py','evidence/actual-import.zip','baselines/v06.zip','evidence/github-observations.json','evidence/A-H2.lean','evidence/B-H2.lean','evidence/C-H2.lean'}<=seen,'incomplete checksum manifest')
    with tempfile.TemporaryDirectory(prefix='lts-proof-reuse-tests-') as td:
        with zipfile.ZipFile(io.BytesIO(pinned(ROOT/'baselines/v06.zip',V06_SHA))) as z:z.extractall(td)
        b=Path(td)/'lts-verified-outcome-registry-v0.6'
        p=subprocess.run([sys.executable,'-B','run_qualification.py'],cwd=b,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=120)
        log=p.stdout.decode();print(log,end='',flush=True)
        require(p.returncode==0 and re.findall(r'^Ran (\d+) tests? in [0-9.]+s$',log,re.M)==['56','77','61'] and len(re.findall(r'^OK$',log,re.M))==3 and 'PASS_OFFLINE_NONPOSTING_OUTCOME_REGISTRY' in log,'baseline qualification failed')
    p=subprocess.run([sys.executable,'-B','-m','unittest','-v','test_receipts.py'],cwd=ROOT,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=120)
    log=p.stdout.decode();print(log,end='',flush=True)
    require(p.returncode==0 and re.findall(r'^Ran (\d+) tests? in [0-9.]+s$',log,re.M)==['59'] and re.search(r'^OK[ \t]*\n?\Z',log,re.M),'V0.7 qualification failed')
    actual=audit_actual();d=find_candidates(actual,'D.H2');h4=find_candidates(actual,'D.H4')
    require(len(d['candidates'])==3 and not h4['candidates'],'real candidate census changed')
    return {'status':'PASS_OFFLINE_PROOF_REUSE_RECEIPT_CONTRACT_LAB_ONLY','offline_tests':{'v04':56,'v051':77,'v06':61,'v07':59},'total_offline_tests':253,
            'real_registry_reaudit':actual['status'],'retained_files':actual['file_count'],'exact_replay':actual['exact_replay'],'database_unchanged':actual['database_unchanged'],
            'real_proof_candidates':len(d['candidates']),'direct_local_candidates':sum(c['relationship_hint']=='direct_local_consistency' for c in d['candidates']),
            'actual_authenticated_checker_receipts':0,'actual_target_rechecks':0,'production_verified_relationships':0,'actual_awards':0,**FLAGS}

if __name__=='__main__':
    try:r=run();rc=0
    except (ValueError,OSError,KeyError,TypeError,subprocess.SubprocessError,zipfile.BadZipFile) as e:r={'status':'FAIL_OR_BLOCKED_OFFLINE_PROOF_REUSE','reason':str(e),**FLAGS};rc=1
    print(json.dumps(r,indent=2,sort_keys=True));sys.exit(rc)
