"""Reproduce the exact retained source pilot. No network, Lean, or production access."""
from pathlib import Path
import csv
import hashlib
import json
import re
from outcome_index import Occurrence, OutcomeIndex, anchor_plan, digest, require, nonposting
from bounded_relation import compare

ROOT=Path(__file__).resolve().parent
EVIDENCE=ROOT/'evidence'
REPO='lefttosolve2/open-math-agents'
REF='7b89561ebeec8b0fd1d224c8a0363128371f9de8'
# Fixed independently observed Git objects. Do not silently trust a substituted manifest.
BLOBS={
 'erdos1052-branch-a.lean':'77c58b6f0a02fa27b2bf9a232f115c8e0813ceda',
 'erdos1052-branch-b.lean':'cf59c9a014ae5b4792084766c2fbbcc64406ad49',
 'erdos1052-branch-c.lean':'0f2670234574965c506ce29b5109d523e13c945c',
 'erdos1052-branch-d.lean':'e5e9567991d0918828b7aa565388f06b121d04bc',
 'oeis-a389219.statement.lean':'71aeac33a07ff37a20c8bc3e609a57f2f6402d2c',
 'oeis-a389219.proof.lean':'05edc6a4da1fe1c82c2ebb62a2fffd1df498b240',
}
BRANCHES={
 'a':'Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R1.H1.R3',
 'b':'Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H2.R2.H3.R3',
 'c':'Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R2.H3.R3',
 'd':'Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R1.H3.R3',
}


def expected_paths():
    return {f'erdos1052-branch-{k}.lean':f'reductions/{v}.lean' for k,v in BRANCHES.items()} | {
        'oeis-a389219.statement.lean':'statements/oeis-a389219.lean',
        'oeis-a389219.proof.lean':'proofs/oeis-a389219.lean'}


def verified_sources(evidence=EVIDENCE):
    manifest=json.loads((evidence/'source-examples.json').read_text())
    require(manifest['repository']==REPO and manifest['ref']==REF,'wrong evidence scope')
    entries=manifest['files']; require(len(entries)==len(BLOBS),'source census mismatch')
    found={}; paths=expected_paths()
    for f in entries:
        name=Path(f['local']).name
        require(name in BLOBS and name not in found and f['local']=='source-examples/'+name and
                f['git_blob']==BLOBS[name] and f['path']==paths[name],'source manifest substitution')
        data=(evidence/'source-examples'/name).read_bytes()
        require(hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==BLOBS[name],
                'source blob mismatch: '+name)
        found[name]=data
    return found


def hypotheses(text):
    # Deliberately only for the four exact captured source files.
    starts=list(re.finditer(r'^def (H[1-4]) : Prop :=\n',text,re.M))
    require([m[1] for m in starts]==['H1','H2','H3','H4'],'unexpected source declaration shape')
    found={}
    for m in starts:
        body=re.split(r'^/--|^theorem main :',text[m.end():],maxsplit=1,flags=re.M)[0].strip()
        require(body and not re.search(r'^def H\d',body,re.M),'unbounded source extraction')
        found[m[1]]=body
    return found


def observations(evidence=EVIDENCE):
    sources=verified_sources(evidence); records=[]
    for branch,stem in BRANCHES.items():
        name=f'erdos1052-branch-{branch}.lean'; content=sources[name]; text=content.decode()
        module='R_'+stem.replace('.','_')
        require(f'namespace OMA.{module}\n' in text and f'end OMA.{module}\n' in text,'namespace mismatch')
        for h,body in hypotheses(text).items():
            record=Occurrence(REPO,REF,'reductions/'+stem+'.lean',digest(content),f'OMA.{module}.{h}',digest(body))
            records.append((branch,h,record))
    return records


def witness_text(records):
    """Use explicit names in a trusted staged Lean environment. Unexecuted here."""
    ns={branch:row.declaration.rsplit('.',1)[0] for branch,h,row in records}
    lines=['/- Candidate witness ONLY. Not executed in this package.',
      '   Verify the exact frozen source and import closure first. No scoring follows.',
      '   H4 is not asserted equivalent or independent. -/']
    lines += ['import OMAReductions.'+ns[b].removeprefix('OMA.') for b in sorted(ns)]
    lines+=['','namespace LTSOutcomeIndexPilot','']
    for h in ('H1','H2','H3'):
        for b in ('b','c','d'):
            name=f'{h.lower()}_a_{b}'
            lines += [f'theorem {name} :',f'  _root_.{ns["a"]}.{h} =',
                      f'  _root_.{ns[b]}.{h} := rfl',f'#print axioms {name}','']
    lines+=['end LTSOutcomeIndexPilot','']
    return '\n'.join(lines)


def run(output):
    output=Path(output); output.mkdir(parents=True,exist_ok=True)
    records=observations(); obs=[r for _,_,r in records]; plan=anchor_plan(obs)
    by_id={r.id:(b,h,r) for b,h,r in records}
    db_path=output/'candidate-index.sqlite3'
    with OutcomeIndex(db_path,REPO,REF) as index:
        inserted=index.insert_many(obs); repeated=index.insert_many(reversed(obs))
        queued=index.enqueue(plan['pairs']); repeated_jobs=index.enqueue(reversed(plan['pairs']))
        entries=[]
        for branch,h,rec in records:
            found=index.search(rec.id)
            entries.append(dict(branch=branch.upper(),hypothesis=h,path=rec.path,declaration=rec.declaration,
                occurrence_id=rec.id,source_digest=rec.source_digest,candidate_count=len(found['candidates']),
                candidate_branches=';'.join(sorted(by_id[x['occurrence_id']][0].upper() for x in found['candidates'])),
                state=found['status'],truncated=found['truncated'],**nonposting()))
        require(index.db.execute('SELECT count(*) FROM occurrences').fetchone()[0]==len(obs),'unexpected corpus rows')
        require(index.db.execute('SELECT count(*) FROM comparison_jobs').fetchone()[0]==len(plan['pairs']),'unexpected jobs')
        query_plans=index.plans()
    jobs=[]
    for a,b in plan['pairs']:
        l,r=by_id[a],by_id[b]
        jobs.append(dict(left_branch=l[0].upper(),left_declaration=l[2].declaration,left_artifact_sha256=l[2].blob_sha256,
                         right_branch=r[0].upper(),right_declaration=r[2].declaration,right_artifact_sha256=r[2].blob_sha256,
                         state='pending_comparison',**nonposting()))
    for name,rows in [('real-candidates.csv',entries),('comparison-jobs.csv',jobs)]:
        with (output/name).open('w',newline='') as f:
            w=csv.DictWriter(f,fieldnames=rows[0].keys());w.writeheader();w.writerows(rows)
    (output/'compare_hypotheses.lean').write_text(witness_text(records))
    # Link retained batch metadata conservatively: same path, not matched checker receipt.
    paths={r.path.removeprefix('reductions/').removesuffix('.lean')+'.'+h for _,h,r in records}
    with (EVIDENCE/'cohort.tsv').open() as f:
        cohort=list(csv.DictReader(f,delimiter='\t'))
    links=[x for x in cohort if x['path'].removeprefix('proofs/').removesuffix('.lean') in paths and x['path'].startswith('proofs/')]
    with (output/'historical-path-links.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(cohort[0])+['binding','entitlement_established']);w.writeheader()
        w.writerows(dict(x,binding='path_hint_only',entitlement_established=False) for x in links)
    p=['atom','p'];q=['atom','q']
    demos=[compare(['and',p,q],['and',q,p]),compare(['and',p,q],p),compare(p,q),compare(p,['not',p])]
    summary=dict(repository=REPO,frozen_ref=REF,source_blobs_verified=len(BLOBS),real_reduction_files=4,
        real_declarations=len(entries),candidate_groups=len(plan['groups']),matching_declarations=sum(len(g['members']) for g in plan['groups']),
        no_indexed_hint=sum(x['candidate_count']==0 for x in entries),all_pairs_within_source_groups=sum(g['all_pairs'] for g in plan['groups']),
        planned_anchor_comparisons=len(jobs),observations_new=inserted,observations_replayed_new=repeated,
        jobs_new=queued,jobs_replayed_new=repeated_jobs,retained_submission_metadata=len(cohort),path_hint_links=len(links),
        kernel_comparisons_executed=0,certified_production_equivalences=0,query_plans=query_plans,fixture_examples=demos,
        **nonposting())
    (output/'pilot-summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    return summary

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output',type=Path,default=ROOT/'results');a=p.parse_args()
    print(json.dumps(run(a.output),indent=2))
