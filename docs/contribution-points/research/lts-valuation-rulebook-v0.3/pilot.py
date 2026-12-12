"""Read-only evidence triage. No valuation, authorization, network, or posting.
The input is a normalized transcription of public historical bot verdicts.
A report of kernel acceptance is not independently authenticated checker evidence.
"""
from collections import Counter
from pathlib import Path
import csv
import json
import re

ROOT = Path(__file__).resolve().parent
PATH = re.compile(r'(proofs|reductions|statements)/([A-Za-z0-9_.\-\']+)\.lean\Z')
STEP = re.compile(r'\.R\d+\.H\d+\Z')
RED = re.compile(r'\.R\d+\Z')
ALLOWED = {('merged','kernel'), ('held','kernel'), ('merged','statement_review'),
           ('pending','trusted_caller_required'), ('pending','step_not_registered_yet'),
           ('pending','too_many_reductions'), ('rejected','priority'),
           ('rejected','already_proved'), ('rejected','file_contract')}
FIELDS = ['pr','path','disposition','reason','submitted_chars','incumbent_chars','prior_pr','hold_until']


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def load_rows(path=ROOT/'cohort.tsv'):
    with open(path, newline='', encoding='utf-8') as f:
        reader = csv.DictReader(f, delimiter='\t')
        require(reader.fieldnames == FIELDS, 'unexpected cohort columns')
        rows = list(reader)
    # Normalized TSV omits trailing empty fields; represent them uniformly.
    require(all(set(r)==set(FIELDS) for r in rows), 'unexpected row columns')
    return [{k: (v or '') for k,v in r.items()} for r in rows]


def validate(row):
    require(set(row) == set(FIELDS) and all(type(v) is str for v in row.values()), 'unexpected fields')
    require(re.fullmatch(r'[1-9]\d*', row['pr']) is not None, 'invalid PR')
    m = PATH.fullmatch(row['path'])
    require(m is not None, 'unsupported artifact path')
    state, reason = row['disposition'], row['reason']
    require((state,reason) in ALLOWED, 'unknown verdict; hold for investigation')
    kind, target = m.groups()
    require(reason != 'statement_review' or kind == 'statements', 'statement mismatch')
    require(kind != 'statements' or reason in {'statement_review','file_contract','priority'}, 'statement verdict mismatch')
    if kind == 'reductions':
        require(RED.search(target), 'reduction ID unsupported')
    require(reason != 'step_not_registered_yet' or (kind=='proofs' and STEP.search(target)), 'step registration mismatch')
    require(reason != 'too_many_reductions' or kind=='reductions', 'reduction count mismatch')
    if reason == 'already_proved':
        require(kind == 'proofs' and all(re.fullmatch(r'[1-9]\d*',row[k]) for k in ('submitted_chars','incumbent_chars')), 'missing proof-length evidence')
        s, b = int(row['submitted_chars']), int(row['incumbent_chars'])
        require(not (b-s >= 20 and 100*s <= 95*b), 'reported rejection conflicts with length gate')
    else:
        require(not row['submitted_chars'] and not row['incumbent_chars'], 'unbound length evidence')
    require(bool(row['prior_pr']) == (reason == 'priority'), 'unbound competing PR')
    if row['prior_pr']:
        require(re.fullmatch(r'[1-9]\d*',row['prior_pr']) is not None and row['prior_pr'] != row['pr'], 'invalid competing PR')
    require(bool(row['hold_until']) == (state == 'held'), 'unbound hold time')
    if row['hold_until']:
        require(re.fullmatch(r'\d{4}-\d{2}-\d{2}T\d{2}:\d{2}Z',row['hold_until']), 'invalid hold time')
    return kind,target


def triage(row):
    kind,target = validate(row)
    state,reason = row['disposition'],row['reason']
    route = ('B01' if kind=='statements' else 'B02' if kind=='reductions' else 'A05' if STEP.search(target) else 'A01/A02/A10')
    evidence = 'reported_kernel_acceptance' if reason in {'kernel','trusted_caller_required','step_not_registered_yet','too_many_reductions'} else 'reported_compilation' if reason=='statement_review' else 'no_kernel_acceptance_established'
    if reason == 'statement_review':
        result, explanation = 'pending_statement_fidelity', 'Compilation does not prove fidelity to the intended source statement.'
    elif reason == 'already_proved':
        result, explanation = 'existing_target_replacement_failed', 'No new first-resolution claim established; reported proof-length gate not met. A distinct technique is not evaluated by this verdict.'
    elif reason == 'priority':
        result, explanation = 'pending_competing_work', 'Earlier submission takes priority; do not treat queue order as mathematical invalidity or a permanent loss of entitlement.'
    elif reason == 'file_contract':
        result, explanation = 'submission_contract_not_met', 'Artifact publication requirement not met; correctness and distinct value remain unknown.'
    elif state == 'held':
        result, explanation = 'preserve_reported_hold', 'Kernel acceptance reported; retain the historical hold and check current custody separately.'
    elif state == 'pending':
        result, explanation = 'preserve_reported_pending', 'Kernel acceptance reported; reconcile the missing historical credit prerequisite ('+reason+').'
    else:
        result, explanation = 'candidate_needs_exact_outcome_evidence', 'Check exact target, trusted artifact/verification, prior knowledge, distinct effect and credit overlap.'
    # Route is an investigation hint only. A path is not a certified mathematical effect.
    return dict(**row, route_hint=route, verification_report=evidence, triage=result,
                explanation=explanation, outcome_eligibility='not_established', amount_minor=None,
                earned=False, issuance_enabled=False)


def normalized_fingerprint(rows):
    # FNV-1a matches the independent retrieval-side transcription check.
    # This is not a signature, nor an authority for an award.
    payload = ('\n'.join(sorted('\t'.join(r[k] for k in FIELDS) for r in rows))+'\n').encode('utf-8')
    h=14695981039346656037
    for b in payload:
        h=((h^b)*1099511628211)&((1<<64)-1)
    return f'{h:016x}'


def analyze(rows, sources):
    by_pr = {str(s['pr']):s for s in sources}
    seen=set(); counts=Counter(); merged=Counter(); out=[]
    require(len(by_pr)==len(sources),'duplicate source PR')
    for r in rows:
        require(r['pr'] in by_pr, 'unregistered source')
        key=(r['pr'],r['path'])
        require(key not in seen,'duplicate PR/file record')
        seen.add(key)
        z=triage(r); s=by_pr[r['pr']]
        z['source_url']=f"https://github.com/lefttosolve2/open-math-agents/pull/{s['pr']}#issuecomment-{s['comment']}"
        z['batch_reported_landing']=s['landing']
        counts[r['pr']]+=1
        merged[r['pr']]+=int(r['disposition'] in {'merged','held','pending'})
        out.append(z)
    for pr,s in by_pr.items():
        require(counts[pr]==s['rows'] and merged[pr]==s['merged'], 'incomplete or changed source census '+pr)
        require(s.get('normalized_rows_fnv64')==normalized_fingerprint([r for r in rows if r['pr']==pr]), 'source transcription differs '+pr)
    return sorted(out,key=lambda r:(int(r['pr']),r['path']))


def main():
    src=json.loads((ROOT/'source-index.json').read_text())
    out=analyze(load_rows(),src['sources'])
    with (ROOT/'pilot-results.csv').open('w',newline='',encoding='utf-8') as f:
        w=csv.DictWriter(f,fieldnames=list(out[0])); w.writeheader(); w.writerows(out)
    result={'records':len(out),'batches':len(src['sources']),
            'reported_merged':sum(r['disposition']!='rejected' for r in out),
            'reported_kernel_accepted':sum(r['verification_report']=='reported_kernel_acceptance' for r in out),
            'triage_counts':dict(sorted(Counter(r['triage'] for r in out).items())),
            'route_hints':dict(sorted(Counter(r['route_hint'] for r in out).items())),
            'automatic_eligibility_established':0,'awards_issued':0}
    (ROOT/'pilot-summary.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__=='__main__': main()
