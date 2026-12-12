#!/usr/bin/env python3
"""Offline, nonposting calibration research. No network or writer interface."""
from pathlib import Path
from hashlib import sha1,sha256
from fractions import Fraction
import csv,json,re,sys
from collections import Counter
import v05_scoring as v05
import materiality as mat
from evidence import prooflen
ROOT=Path(__file__).resolve().parent
E=ROOT/'evidence'
FLAGS=dict(entitlement_minor=None,earned=False,issuance_enabled=False,posting_authorized=False,actual_awards=0)

def git_oid(data): return sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()
def read_json(name):return json.loads((E/name).read_text())
def verify(path,oid,sha=None):
    data=path.read_bytes()
    if git_oid(data)!=oid or (sha is not None and sha256(data).hexdigest()!=sha):raise ValueError(f'Git identity mismatch: {path.name}')
    return data.decode('utf-8')
def length(text):return len(prooflen.strip(text))
def body_for_overlap(text):
    # Heuristic candidate clustering, NOT Lean equivalence or receipt admission.
    # Remove only the two exact target-specific identifiers, not arbitrary identifiers.
    imports=re.findall(r'^import (OMAReductions\.R_\w+)$',text,re.M)
    if len(imports)!=1:raise ValueError('unexpected target import')
    target=imports[0].removeprefix('OMAReductions.')
    normalized=prooflen.strip(text,keep_whitespace=True)
    normalized=normalized.replace('OMAReductions.'+target,'OMAReductions.TARGET').replace('OMA.'+target+'.H2','OMA.TARGET.H2')
    return re.sub(r'\s+','',normalized)
def claim_text(text):
    m=re.search(r'^def H2 : Prop :=\s*\n(.*?)(?=\n\s*\n|\Z)',text,re.M|re.S)
    if not m:raise ValueError('missing H2')
    return prooflen.strip(m.group(1))
def curve(anchor,best,kind):
    if type(anchor) is not int or type(best) is not int or not 1<=best<=anchor:raise ValueError('invalid comparison')
    if kind not in ('v05','fixed_once','linear_sensitivity'):raise ValueError('unknown curve')
    saved=anchor-best; bps=Fraction(saved*10000,anchor)
    if saved>=20 and bps>=8000:return None # unpriced Exceptional, never cap
    if saved<20 or bps<500:return 0
    if kind=='v05':return v05.curve(anchor,best,family='E01')
    if kind=='fixed_once':return 50
    knots=[(500,50),(1500,300),(3500,1000),(6000,2000)]
    for (lo,lv),(hi,hv) in zip(knots,knots[1:]):
        if bps<hi:return int(lv+(bps-lo)*Fraction(hv-lv,hi-lo))
    return 2000

def scenario(anchor,best,incumbent,candidate,kind):
    # Given hypotheses only: accepted incumbent and recognized valid frontier are separate.
    if not all(type(x) is int and x>0 for x in (anchor,best,incumbent,candidate)) or best>min(anchor,incumbent):raise ValueError('invalid opening hypothesis')
    gate=v05.replacement_gate(incumbent,candidate)
    current=curve(anchor,best,kind)
    if not gate:return dict(status='not_qualifying_replacement',conditional_minor=0,gate=False,**FLAGS)
    if candidate>=best:return dict(status='no_new_frontier',conditional_minor=0,gate=True,**FLAGS)
    new=curve(anchor,candidate,kind)
    return dict(status='pending_unpriced_exceptional' if None in (current,new) else 'conditional_only',conditional_minor=None if None in (current,new) else new-current,gate=True,**FLAGS)

def historical():
    acq=read_json('acquisition.json'); receipt=read_json('receipt-acquisition.json')
    obs={x['label']:x for x in acq['observations']}; rows=[]; bodies=[]; claims=[]
    verify(E/'prooflen.py','989a33b2cd9cbda33b76a0ce6d33d7b39129a264')
    for r in receipt['batch_records']:
        k=r['label']; label=k[0]; a=obs[k]
        if a['parent_blob']!=a['checker_base_blob']:raise ValueError('base mismatch')
        new=verify(E/f'{label}-H2-after.lean',r['proof_blob'],r['proof_sha256']); n=length(new)
        claim=verify(E/f'erdos1052-branch-{label.lower()}.lean',r['target_reduction_blob'])
        bodies.append(body_for_overlap(new)); claims.append(claim_text(claim))
        old=None
        if a['before_retained']:old=length(verify(E/f'{label}-H2-before.lean',a['parent_blob']))
        rows.append(dict(label=k,pr=acq['pr'],path=r['proof_path'],before_blob=a['parent_blob'],after_blob=r['proof_blob'],before_chars=old,after_chars=n,saved_chars=None if old is None else old-n,reduction_pct=None if old is None else round((old-n)*100/old,6),conditional_quote_minor=None if old is None else scenario(old,old,old,n,'v05')['conditional_minor'],credit_report=r['credit_report_at_landing'],status='pending_full_history_benefit_ownership_and_policy' if old is not None else 'pending_exact_predecessor_bytes_and_other_gates',source=f"https://github.com/{acq['repository']}/blob/{acq['landing']}/{r['proof_path']}",**FLAGS))
    if len(rows)!=3:raise ValueError('cohort mismatch')
    overlap=dict(paths=3,normalized_replacement_body_groups=len(set(bodies)),normalized_H2_statement_groups=len(set(claims)),candidate_group_sha256=sha256(bodies[0].encode()).hexdigest(),claim_text_sha256=sha256(claims[0].encode()).hexdigest(),classification='exact source-level overlap candidate; not kernel-certified global equivalence or independently verified benefit',aggregate_conditional_minor=None,**FLAGS)
    return rows,overlap

def reported_rejections():
    with (E/'cohort.tsv').open(newline='') as f: rows=list(csv.DictReader(f,delimiter='\t'))
    out=[]
    for r in rows:
        if r['reason']!='already_proved':continue
        o=int(r['incumbent_chars']);n=int(r['submitted_chars']); gate=v05.replacement_gate(o,n)
        out.append(dict(pr=r['pr'],path=r['path'],reported_old=o,reported_new=n,saved=o-n,gate=gate,source_status='reported lengths only; not independently verified artifact bytes',**FLAGS))
    return out

def sensitivity():
    out=[]
    for name,a,b,i,n in [('immediate_parent',1339,1339,1339,1246),('earlier_anchor_1500',1500,1339,1339,1246),('earlier_anchor_2000',2000,1339,1339,1246),('previously_achieved',1339,1246,1339,1246),('different_frontier_boundary',2000,1301,1400,1300),('exceptional_unpriced',2000,2000,2000,400)]:
        for k in ('v05','fixed_once','linear_sensitivity'):
            out.append(dict(hypothesis=name,anchor=a,prior_best=b,incumbent=i,candidate=n,curve=k,**scenario(a,b,i,n,k)))
    return out

def write_csv(path,rows):
    with path.open('w',newline='',encoding='utf-8') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
def run():
    r=ROOT/'results';r.mkdir(exist_ok=True)
    hist,overlap=historical();controls=reported_rejections();sens=sensitivity()
    for name,x in [('historical-measurements',hist),('reported-rejection-controls',controls),('curve-sensitivity',sens)]:write_csv(r/(name+'.csv'),x)
    (r/'overlap.json').write_text(json.dumps(overlap,indent=2)+'\n')
    disposition=Counter(x['reported_disposition'] for x in read_json('v05-historical-assessment.json'))
    if disposition!=Counter({'rejected':40,'merged':15,'held':5,'pending':5}):raise ValueError('prior cohort census differs')
    fixture_results=[mat.assess(mat.valid(cat)) for cat in mat.ROUTES]
    (r/'materiality-fixtures.json').write_text(json.dumps(fixture_results,indent=2)+'\n')
    summary=dict(status='PASS_BOUNDED_RESEARCH_ONLY',historical_records_in_prior_cohort=65,prior_cohort_normalized_statuses=dict(sorted(disposition.items())),materiality_routes_with_synthetic_contracts=len(fixture_results),historical_pairs_exact=sum(x['before_chars'] is not None for x in hist),landed_replacements_digest_matched=len(hist),phase_base_identity_matches=len(hist),reported_negative_controls=len(controls),negative_controls_pass_gate=sum(x['gate'] for x in controls),conditional_quotes=sum(x['conditional_quote_minor'] is not None for x in hist),overlap=overlap,authoritative_export_received=False,representative_calibration_complete=False,final_entitlements=0,new_lean_runs=0,production_writes=0,**FLAGS)
    (r/'summary.json').write_text(json.dumps(summary,indent=2)+'\n');return summary
if __name__=='__main__':print(json.dumps(run(),indent=2))
