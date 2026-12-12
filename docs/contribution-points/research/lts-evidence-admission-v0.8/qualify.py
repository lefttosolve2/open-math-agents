#!/usr/bin/env python3
"""Reproduce retained history and fixture-only admission qualification offline."""
from pathlib import Path
from collections import Counter
from hashlib import sha256
import json,subprocess,sys,tempfile,zipfile,re,stat
from admission import replay,ROLES
from fixtures import raw,successor
from replay import FLAGS
ROOT=Path(__file__).resolve().parent
R=ROOT/'results'
def write(name,obj):
    (R/name).write_text(json.dumps(obj,sort_keys=True,indent=2)+'\n')
def run(cwd,*args):
    p=subprocess.run([sys.executable,'-B',*args],cwd=cwd,capture_output=True,text=True,timeout=90)
    if p.returncode:raise RuntimeError(p.stdout+p.stderr)
    return p.stdout+p.stderr
def verify(root):
    seen=set()
    for line in (root/'SHA256SUMS.txt').read_text().splitlines():
        expected,name=line.split(maxsplit=1);p=(root/name).resolve()
        if p in seen or root.resolve() not in p.parents or not p.is_file() or sha256(p.read_bytes()).hexdigest()!=expected:raise ValueError('baseline checksum mismatch: '+name)
        seen.add(p)
    return len(seen)
def extract(path,dest):
    with zipfile.ZipFile(path) as z:
        seen=set();size=0
        for f in z.infolist():
            target=(dest/f.filename).resolve();size+=f.file_size
            if target in seen or dest.resolve() not in target.parents or stat.S_ISLNK(f.external_attr>>16) or size>100_000_000:raise ValueError('invalid archive member')
            seen.add(target)
        z.extractall(dest)
def main():
    R.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        t=Path(tmp);extract(ROOT/'baseline/lts-overlap-replay-v0.7.zip',t);old=t/'lts-overlap-replay-v0.7';manifest_count=verify(old)
        for f in ['replay.py','v05_scoring.py']:
            if (ROOT/f).read_bytes()!=(old/f).read_bytes():raise ValueError('inherited source drift')
        names=['historical-measurements.json','historical-reconciliation.json','historical-overlap.json','priority-links.json','historical-summary.json']
        expected={n:(old/'results'/n).read_bytes() for n in names}
        log=run(old,'qualify.py');(R/'baseline-qualification.log').write_text(log)
        for n,b in expected.items():
            if (old/'results'/n).read_bytes()!=b:raise ValueError('historical reproduction mismatch: '+n)
        prior=json.loads((old/'results/qualification-summary.json').read_text());hist=json.loads(expected[names[0]]);observations=json.loads(expected[names[1]]);edges=json.loads(expected[names[3]])
        assert len(observations)==65 and len(hist)==3 and len(edges)==23 and prior['total_test_methods_rerun']==182
        # No synthetic signatures applied to historical evidence. Carry forward
        # only artifact comparisons and report-level observations as such.
        rows=[]
        for o in observations:
            rows.append(dict(pr=o['pr'],path=o['path'],source=o['source'],reported_disposition=o['reported_disposition'],reported_reason=o['reported_reason'],earlier_competing_pr=o['prior_pr'],artifact_comparison_exact=o['artifact_pair_exact'],authority='retained_observation_not_authoritative_admission',authoritative_partitions_received=[],evidence_status='pending_authoritative_evidence',pricing_status='pending',hypothetical_minor=None,**FLAGS))
        write('historical-admission.json',rows)
        helper=[]
        for h in hist:
            helper.append(dict(label=h['label'],pr=h['pr'],path=h['path'],before_blob=h['before_blob'],after_blob=h['after_blob'],before_chars=h['before_chars'],after_chars=h['after_chars'],reduction_pct=h['reduction_pct'],removed_declarations=[dict(name=n,status='unresolved_functional_preservation',consumer_evidence=None,retained_equivalence_evidence=None,nonmaterial_evidence=None) for n in h['removed_public_theorem_names']],status='pending',hypothetical_minor=None,**FLAGS))
        write('historical-functional-preservation.json',helper)
        write('historical-priority-links.json',edges)
    log=run(ROOT,'-m','unittest','-v','test_admission');(R/'test-admission.log').write_text(log);n=int(re.search(r'Ran (\d+) tests?',log)[1]);assert n==79
    a,b=successor();old_r=replay(a);new_r=replay(b,a)
    (R/'fixture-initial.json').write_bytes(a+b'\n');(R/'fixture-successor.json').write_bytes(b+b'\n')
    write('fixture-initial-replay.json',old_r);write('fixture-successor-replay.json',new_r)
    summary=dict(status='PASS_BOUNDED_SIGNED_FIXTURE_ONLY',new_test_methods=n,retained_regression_methods=182,total_test_methods=n+182,retained_manifest_entries_verified=manifest_count,deterministic_historical_files_reproduced=len(names),synthetic_shuffled_cases=100,synthetic_no_cap_effects=500,synthetic_no_cap_total_minor=1000000,fixture_authority_roles=len(ROLES)+1,fixture_source_partitions=len(ROLES),fixture_initial_totals_minor=old_r['scope_totals_minor'],fixture_successor_totals_minor=new_r['scope_totals_minor'],historical_observations=len(rows),historical_exact_pairs=len(hist),historical_priority_links=len(edges),historical_removed_declaration_occurrences=sum(len(h['removed_declarations']) for h in helper),historical_reported_dispositions=dict(Counter(o['reported_disposition'] for o in rows)),actual_authoritative_partitions_received=0,actual_authoritative_receipts=0,actual_authoritative_credit_rows=0,actual_export_received=False,historical_entitlements_established=0,historical_aggregate_minor=None,production_authority_adapter_qualified=False,rate_adoption_authorized=False,live_scoring_authorized=False,owner_request_sent=False,additional_lean_runs=0,production_writes=0,performance_hold_unchanged=True,**FLAGS)
    write('qualification-summary.json',summary);print(json.dumps(summary,indent=2,sort_keys=True))
if __name__=='__main__':main()
