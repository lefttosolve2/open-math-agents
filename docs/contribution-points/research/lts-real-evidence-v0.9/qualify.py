#!/usr/bin/env python3
"""Reproduce V0.9 plus V0.8 regression in an isolated offline directory."""
from pathlib import Path
from hashlib import sha256
import json,subprocess,sys,tempfile,zipfile,stat,re
from public_adapter import run,FLAGS
from owner_preflight import preflight
ROOT=Path(__file__).resolve().parent; R=ROOT/'results'
def write(name,v):(R/name).write_text(json.dumps(v,indent=2,sort_keys=True)+'\n')
def execute(cwd,*args):
    p=subprocess.run([sys.executable,'-B',*args],cwd=cwd,text=True,capture_output=True,timeout=180)
    if p.returncode:raise RuntimeError(p.stdout+p.stderr)
    return p.stdout+p.stderr
def extract(path,root):
    with zipfile.ZipFile(path) as z:
        seen=set();total=0
        for x in z.infolist():
            target=(root/x.filename).resolve();total+=x.file_size
            if root.resolve() not in target.parents or target in seen or stat.S_ISLNK(x.external_attr>>16) or total>100_000_000:raise ValueError('invalid archive member')
            seen.add(target)
        z.extractall(root)
def verify(root):
    seen=set()
    for ln in (root/'SHA256SUMS.txt').read_text().splitlines():
        digest,name=ln.split(maxsplit=1);p=(root/name).resolve()
        if p in seen or root.resolve() not in p.parents or not p.is_file() or sha256(p.read_bytes()).hexdigest()!=digest:raise ValueError('baseline checksum mismatch '+name)
        seen.add(p)
    return len(seen)
def main():
    R.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory() as d:
        root=Path(d);extract(ROOT/'baseline/lts-evidence-admission-v0.8.zip',root);old=root/'lts-evidence-admission-v0.8';n=verify(old)
        names=['historical-admission.json','historical-functional-preservation.json','historical-priority-links.json','fixture-initial-replay.json','fixture-successor-replay.json'];exp={name:(old/'results'/name).read_bytes() for name in names}
        log=execute(old,'qualify.py');(R/'baseline-qualification.log').write_text(log)
        for name,b in exp.items():
            if (old/'results'/name).read_bytes()!=b:raise ValueError('prior result changed '+name)
        prior=json.loads((old/'results/qualification-summary.json').read_text());assert prior['total_test_methods']==261
        # Trace all copied V0.7 evidence bytes back to the exact nested archive.
        extract(old/'baseline/lts-overlap-replay-v0.7.zip',root);v07=root/'lts-overlap-replay-v0.7';n7=verify(v07)
        for p in (ROOT/'evidence').iterdir():
            if p.name.startswith('fresh-'):continue
            source=old/'results'/p.name if p.name=='historical-functional-preservation.json' else (v07/'evidence'/p.name if (v07/'evidence'/p.name).exists() else v07/'results'/p.name)
            if p.read_bytes()!=source.read_bytes():raise ValueError('retained evidence drift '+p.name)
    log=execute(ROOT,'-m','unittest','-v','test_pilot');(R/'test-pilot.log').write_text(log);nt=int(re.search(r'Ran (\d+) tests?',log)[1]);assert nt==73
    public=run();owner=preflight();write('public-pilot.json',public);write('owner-pilot.json',owner)
    summary=dict(status='PUBLIC_PILOT_PASS_OWNER_AUTHORIZED_HISTORICAL_PILOT_BLOCKED',new_test_methods=nt,retained_regression_methods=261,total_test_methods=nt+261,retained_v08_manifest_entries=n,retained_v07_manifest_entries=n7,retained_v08_deterministic_outputs_reproduced=len(names),public_report_rows_reconciled=public['report_rows_reconciled'],public_h2_diff_rows=public['h2_diff_rows'],exact_primary_comparisons=public['exact_primary_comparisons'],historical_observations=public['retained_cohort_observations'],actual_authoritative_partitions=0,actual_authenticated_receipts=0,actual_entitlements=0,aggregate_hypothetical_minor=None,owner_export_received=False,owner_authorization_verified=False,actual_source_semantic_adapter_qualified=False,transport_preflight_tested_with_ephemeral_keys=True,rate_adoption_authorized=False,live_scoring_authorized=False,production_writes=0,additional_lean_runs=0,owner_request_sent=False,performance_hold_unchanged=True,**FLAGS)
    write('qualification-summary.json',summary);print(json.dumps(summary,indent=2,sort_keys=True))
if __name__=='__main__':main()
