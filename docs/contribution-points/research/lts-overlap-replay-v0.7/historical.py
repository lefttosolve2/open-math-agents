"""Read retained historical evidence; never invoke synthetic scoring as authority."""
from pathlib import Path
from collections import Counter, defaultdict
import csv,json,re
from hashlib import sha256
import calibrate as v06
from v05_scoring import require, canonical, digest
from replay import FLAGS
ROOT=Path(__file__).resolve().parent; E=ROOT/'evidence'

def declarations(src):
    # Conservative source-level inventory, NOT compiled declaration dependencies.
    # Pinned retained files use plain top-level theorem declarations; do not
    # generalize this regex to arbitrary Lean syntax or infer unused code.
    return re.findall(r'(?m)^theorem\s+([A-Za-z0-9_.]+)\b',src)

def inventory():
    prior,overlap=v06.historical()
    metadata=v06.read_json('A-H2-acquisition.json')
    before=v06.verify(E/'A-H2-before.lean',metadata['blob'],metadata['sha256'])
    require(len((E/'A-H2-before.lean').read_bytes())==metadata['size'],'wrong source size')
    receipts=v06.read_json('receipt-acquisition.json')
    index={x['label']:x for x in receipts['batch_records']}
    result=[]; prior_groups=defaultdict(list)
    for r in prior:
        l=r['label'];a=v06.verify(E/f'{l[0]}-H2-before.lean',r['before_blob'])
        n=v06.verify(E/f'{l[0]}-H2-after.lean',r['after_blob'],index[l]['proof_sha256']);old,new=v06.length(a),v06.length(n)
        q=v06.scenario(old,old,old,new,'v05')
        prior_groups[sha256(v06.body_for_overlap(a).encode()).hexdigest()].append(l)
        # Comments are exact artifact text, not authenticated beneficiary or lineage facts.
        prior_source_hints=[line.strip() for line in a.splitlines() if line.startswith('-- READY step ') or line.startswith('-- Reused from the merged proof file ')]
        removed=sorted(set(declarations(a))-set(declarations(n)))
        blockers=['complete_accepted_history_and_opening_frontier','authoritative_admission_priority','canonical_effect_and_overlap_resolution','verified_independent_benefit','public_declaration_consumer_and_functionality_check','exact_authenticated_checker_receipt','cross_store_credit_and_prior_coverage','stable_beneficiary_ownership','adopted_calibrated_valuation_policy']
        if q['conditional_minor'] is None:blockers.append('unpriced_exceptional')
        if l=='A.H2':blockers.append('reported_credit_pending_trusted_caller_required')
        result.append(dict(label=l,pr=r['pr'],path=r['path'],before_blob=r['before_blob'],after_blob=r['after_blob'],before_chars=old,after_chars=new,saved_chars=old-new,reduction_pct=round((old-new)*100/old,6),local_immediate_predecessor_scenario_minor=q['conditional_minor'],local_scenario_status=q['status'],old_public_theorem_names=declarations(a),new_public_theorem_names=declarations(n),removed_public_theorem_names=removed,removed_public_theorem_count=len(removed),prior_source_hints=prior_source_hints,beneficiary_login_observed=index[l]['author_login_as_recorded'],credit_report=index[l]['credit_report_at_landing'],status='pending',blockers=blockers,source=r['source'],**FLAGS))
    overlap.update(normalized_predecessor_body_groups=len(prior_groups),predecessor_candidate_groups=[sorted(v) for _,v in sorted(prior_groups.items())],candidate_group_members=sorted(x['label'] for x in result),scope='candidate overlap only; neither award pool count nor distinct placement benefits established',aggregate_conditional_minor=None)
    return result,overlap

def cohort():
    old=v06.read_json('v05-historical-assessment.json'); raw=list(csv.DictReader((E/'cohort.tsv').open(),delimiter='\t'))
    def key(x):return (str(x['pr']),x['path'])
    base={key(x):x for x in old};batch={key(x):x for x in raw};require(len(base)==len(old)==65 and len(batch)==len(raw)==64,'cohort census mismatch')
    ordinary=v06.read_json('receipt-acquisition.json')['ordinary_record'];ok=(str(ordinary['pr']),'proofs/'+ordinary['label']+'.lean')
    require(set(base)-set(batch)=={ok} and set(batch)<=set(base),'unmatched cohort row')
    source_index=v06.read_json('source-index.json');sources={str(s['pr']):s for s in source_index['sources']}
    require(Counter(k[0] for k in batch)==Counter({k:v['rows'] for k,v in sources.items()}),'batch source census mismatch')
    # One row may describe merged-but-credit-pending; don't silently normalize
    # it to plain merge or confuse a procedural rejection with mathematical failure.
    hrows,_=inventory();hist={(str(r['pr']),r['path']):r for r in hrows}
    out=[];edges=[]
    for k,b in sorted(base.items()):
        r=batch.get(k);dis=b['reported_disposition'];reason=b['reason']
        if r:
            require(r['disposition']==dis and r['reason']==reason,'contradictory cohort join')
            src=sources[k[0]];require(src['landing']==b['landing'],'landing report mismatch')
            source=b['source_url'];source_kind='retained_batch_report'
        else:
            require(dis=='merged' and k==ok and ordinary['landing']==b['landing'],'ordinary mismatch');source=b['source_url'];source_kind='retained_ordinary_record'
        previous=None if r is None or not r.get('prior_pr') else int(r['prior_pr'])
        if reason=='priority':
            require(previous is not None,'missing priority edge')
            edges.append(dict(dependent_pr=int(k[0]),path=k[1],earlier_pr=previous,relation='reported_priority',source=source,disposition='unresolved_prior_work_history',**FLAGS))
        else: require(previous is None,'unrecognized prior PR reference')
        joined=hist.get(k)
        stage='reported_'+dis
        if joined:stage='landed_and_reported_kernel_accepted_credit_pending' if reason=='trusted_caller_required' else 'landed_and_reported_kernel_accepted_credit_unreconciled'
        out.append(dict(pr=int(k[0]),path=k[1],source_kind=source_kind,source=source,reported_disposition=dis,reported_reason=reason,prior_pr=previous,stage=stage,artifact_pair_exact=joined is not None,possible_overlap_group='H2-candidate' if joined else None,local_scenario_minor=None if joined is None else joined['local_immediate_predecessor_scenario_minor'],pending_reason='missing_authoritative_evidence_not_a_credit_denial',**FLAGS))
    require(Counter(x['reported_disposition'] for x in out)==Counter({'merged':15,'held':5,'pending':5,'rejected':40}),'status census mismatch')
    return out,edges

def run():
    hist,overlap=inventory();rows,edges=cohort();r=ROOT/'results';r.mkdir(exist_ok=True)
    for name,val in [('historical-measurements',hist),('historical-overlap',overlap),('historical-reconciliation',rows),('priority-links',edges)]:
        (r/f'{name}.json').write_text(json.dumps(val,indent=2,sort_keys=True)+'\n')
    summary=dict(historical_observations=len(rows),batch_report_rows=sum(x['source_kind']=='retained_batch_report' for x in rows),ordinary_records=sum(x['source_kind']=='retained_ordinary_record' for x in rows),reported_dispositions=dict(Counter(x['reported_disposition'] for x in rows)),priority_links=len(edges),distinct_earlier_prs=len({x['earlier_pr'] for x in edges}),exact_pairs=len(hist),verified_landing_blobs=len(hist),candidate_overlap_groups=1,authoritative_receipts=0,authoritative_credit_rows_received=0,authoritative_export_received=False,historical_final_entitlements=0,historical_aggregate_minor=None,production_writes=0,additional_lean_runs=0,**FLAGS)
    (r/'historical-summary.json').write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n');return summary
if __name__=='__main__':print(json.dumps(run(),indent=2,sort_keys=True))
