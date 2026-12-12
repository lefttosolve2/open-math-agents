#!/usr/bin/env python3
"""Offline reproducible qualification, no network/production tools."""
from pathlib import Path
import hashlib,json,os,re,subprocess,sys,tempfile,zipfile
import historical
from fixtures import example
from replay import fixture_replay
ROOT=Path(__file__).resolve().parent

def verify_manifest(root):
    n=0
    for line in (root/'SHA256SUMS.txt').read_text().splitlines():
        expected,name=line.split(maxsplit=1);p=(root/name).resolve()
        if root.resolve() not in p.parents or not p.is_file() or hashlib.sha256(p.read_bytes()).hexdigest()!=expected:raise ValueError('baseline checksum mismatch: '+name)
        n+=1
    return n

def extract(path,dest):
    with zipfile.ZipFile(path) as z:
        for name in z.namelist():
            target=(dest/name).resolve()
            if dest.resolve() not in target.parents:raise ValueError('archive path escape')
        z.extractall(dest)

def tests(cwd,modules):
    p=subprocess.run([sys.executable,'-B','-m','unittest','-v',*modules],cwd=cwd,text=True,capture_output=True,check=True,timeout=60)
    log=p.stdout+p.stderr;m=re.search(r'Ran (\d+) tests? in ',log)
    if not m or not re.search(r'^OK$',log,re.M):raise ValueError('test summary missing')
    return int(m[1]),log

def main():
    result=historical.run(); n,log=tests(ROOT,['test_replay.py','test_redteam.py','test_calibration.py']);(ROOT/'results/test-v07-v06.log').write_text(log)
    with tempfile.TemporaryDirectory() as path:
        t=Path(path);extract(ROOT/'baseline/lts-calibration-v0.6.zip',t);v06=t/'lts-calibration-v0.6';v6=verify_manifest(v06)
        t5=t/'v05';t5.mkdir();extract(v06/'baseline/lts-scoring-research-v0.5.zip',t5);v05=t5/'lts-scoring-research-v0.5';v5=verify_manifest(v05)
        n5,log5=tests(v05,['test_scoring.py']);(ROOT/'results/test-v05.log').write_text(log5)
    if (n,n5)!=(110,72):raise ValueError('test census changed')
    sample=fixture_replay(example())
    out=dict(status='PASS_BOUNDED_OFFLINE_ONLY',new_test_methods=77,retained_v06_tests=33,retained_v05_tests=72,total_test_methods_rerun=n+n5,baseline_v06_manifest_files=v6,baseline_v05_manifest_files=v5,independent_arithmetic_oracle_histories=300,shuffled_retry_cases=250,monotone_history_cases=200,synthetic_example_minor=sample['complete_hypothetical_total_minor'],synthetic_example_preserved_legacy_minor=sample['preserved_legacy'][0]['amount'],authoritative_adapter_qualified=False,live_scoring_authorized=False,rate_adoption_authorized=False,owner_request_sent=False,prior_161_reference_regressions_rerun=False,performance_hold_unchanged=True,**result)
    (ROOT/'results/qualification-summary.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n');print(json.dumps(out,indent=2,sort_keys=True))
if __name__=='__main__':main()
