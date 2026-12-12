#!/usr/bin/env python3
"""Reproducible, offline scoring research. No network, external data intake,
production credentials, ledger connection or posting interface.
"""
from pathlib import Path
from hashlib import sha256, sha1
from collections import Counter, defaultdict
import csv
import json
import tempfile
import zipfile
import subprocess
import sys
import argparse
import scoring as s
import pilot
from pins import PINS

ROOT=Path(__file__).resolve().parent
E=ROOT/'evidence'
R=ROOT/'results'
BEFORE='aaa18c4106c49ccc6f78b26bc8ee4206e42dc796'
AFTER='c7882e6de08eafa3e956bb10fc9ee0532fc85223'
METRIC='989a33b2cd9cbda33b76a0ce6d33d7b39129a264'
PARENT='7f89f3c107a69de3f840d430f696d6e0b6258a9b'
LANDING='58ae90d5e50aa29a58dc8b365e9bff6d1c022175'
C_PATH='proofs/Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R2.H3.R3.H2.lean'
REPO='https://github.com/lefttosolve2/open-math-agents'

def check_pins(root=ROOT):
    for name,h in PINS.items():
        p=root/name
        s.require(p.is_file() and not p.is_symlink() and sha256(p.read_bytes()).hexdigest()==h,'retained input changed: '+name)

def git_oid(b): return sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()

def exact_comparison(root=ROOT):
    ev=root/'evidence'; before=(ev/'C-H2-before.lean').read_bytes();after=(ev/'C-H2-after.lean').read_bytes();metric=ev/'prooflen.py'
    s.require(git_oid(before)==BEFORE and git_oid(after)==AFTER and git_oid(metric.read_bytes())==METRIC,'historical Git object mismatch')
    # Execute only the reviewed, pinned repository metric in a subprocess.
    proc=subprocess.run([sys.executable,'-I','-B',str(metric),str(ev/'C-H2-before.lean'),str(ev/'C-H2-after.lean')],capture_output=True,text=True,timeout=10,check=True)
    status,n,o=proc.stdout.split();n,o=int(n),int(o)
    s.require((o,n)==(1339,1246) and status=='shorter' and s.replacement_gate(o,n),'metric replay differs')
    return dict(pr=180935,path=C_PATH,recorded_submitter='TnzGit',before_chars=o,after_chars=n,saved_chars=o-n,
      percent_reduction=round(100*(o-n)/o,6),reported_acceptance=True,metric_git_blob=METRIC,
      before_git_blob=BEFORE,after_git_blob=AFTER,before_commit=PARENT,landing_commit=LANDING,
      before_url=f'{REPO}/blob/{PARENT}/{C_PATH}',after_url=f'{REPO}/blob/{LANDING}/{C_PATH}',
      metric_url=f'{REPO}/blob/7b89561ebeec8b0fd1d224c8a0363128371f9de8/tools/prooflen.py',
      source_log_url=f'{REPO}/actions/runs/47669142016/job/146145649823',
      measurement_scope='immediate landing first parent versus landed proof; checker incumbent not separately acquired',
      conditional_quote_minor=s.curve(o,n,family='E01'),
      quote_conditions=['candidate E01 policy adopted for this scenario','immediate parent is the authorized anchor and historical low-water mark','same exact mathematical claim and assurance','independently verified practical benefit and nonoverlap','complete earlier claim census, ownership and legacy coverage reconciled'],
      entitlement_minor=None,**s.FLAGS)

def routes(root=ROOT):
    with (root/'evidence/category-map.csv').open(encoding='utf-8-sig',newline='') as f: rows=list(csv.DictReader(f))
    expected={f'{g}{i:02}' for g,n in [('A',11),('B',7),('C',8),('D',10),('E',6),('F',10)] for i in range(1,n+1)}
    s.require(len(rows)==52 and {r['Category'] for r in rows}==expected,'category census differs')
    out=[]
    for r in rows:
        c=r['Category']; template=r['Primary calculation template (candidate)']
        if c in s.CANDIDATE_MATH: state='existing mathematical route; fixed-price synthetic experiment; calibration and evidence adapter missing'
        elif c=='E01':state='cumulative shortening arithmetic; conditional historical example; low-water history and entitlement missing'
        elif c=='E02':state='matched CPU cumulative research variant; no qualified historical measurement'
        elif template=='OUTCOME':state='fixed independent effect template available; class admission and rate unqualified'
        elif template=='RESOURCE':state='metric-specific comparison and rate contract missing'
        else:state='prospective programme contract missing'
        out.append(dict(category=c,name=r['Existing contribution type'],template=template,required_evidence=r['Proposed independently verifiable value evidence'],readiness=state,production_scoring_enabled=False))
    return out

def history(root=ROOT):
    rec=s.strict_json((root/'evidence/receipt-acquisition.json').read_bytes());
    s.require(rec['status']=='PASS_BOUNDED_TRUSTED_LOG_ACQUISITION' and rec['full_production_receipts_admitted']==0,'historical evidence boundary')
    claims={ (str(x['pr']),x['proof_path']):x for x in rec['batch_records']}
    s.require(len(claims)==3,'batch receipt census')
    old=pilot.analyze(pilot.load_rows(root/'cohort.tsv'),s.strict_json((root/'source-index.json').read_bytes())['sources'])
    comp=exact_comparison(root);out=[]
    for r in old:
        key=(r['pr'],r['path']);j=claims.get(key);role=r['route_hint'];quote=None;gate=None
        missing=['authoritative admission chronology','existing legacy and contribution credit','complete attribution and nonoverlap','adopted calibrated rule']
        tier='normalized historical bot observation'
        if j:
            s.require(j['landing']==r['batch_reported_landing'] and j['landing_change']=='modified' and r['verification_report']=='reported_kernel_acceptance','historical join mismatch')
            tier='corroborated per-file checker and landing logs';role='E01 candidate replacement; first resolution not established'
            missing+=['historical anchor and best proof before admission','exact same-claim and independent benefit evidence','complete accepted checker receipt']
            if key==(str(comp['pr']),comp['path']):
                s.require(j['proof_blob']==comp['after_git_blob'],'historical proof mismatch');quote=comp['conditional_quote_minor'];gate=True
            else:missing+=['exact incumbent proof bytes']
        else:
            missing+=['exact outcome and accepted-artifact binding','independent distinct effect and comparison baseline']
        if r['reason']=='already_proved':
            gate=s.replacement_gate(int(r['incumbent_chars']),int(r['submitted_chars']));s.require(not gate,'reported gate mismatch')
        if r['reason']=='priority': missing+=['competing exact claim disposition']
        if r['reason']=='statement_review': missing+=['machine-verifiable source fidelity']
        if r['disposition']=='held': missing+=['historical hold resolution']
        if r['disposition']=='pending':missing+=['historical pending prerequisite: '+r['reason']]
        out.append(dict(pr=r['pr'],path=r['path'],reported_disposition=r['disposition'],reason=r['reason'],route_hint=role,
            evidence=tier,source_url=r['source_url'],landing=r['batch_reported_landing'],recorded_submitter=j['author_login_as_recorded'] if j else '',
            prior_chars=comp['before_chars'] if quote is not None else r['incumbent_chars'],candidate_chars=comp['after_chars'] if quote is not None else r['submitted_chars'],
            replacement_gate=gate,conditional_quote_minor=quote,conditional_scenario='parent is anchor and prior best; all other gates assumed' if quote is not None else '',
            entitlement_minor=None,status='pending_evidence',missing='; '.join(missing),**s.FLAGS))
    o=rec['ordinary_record']; s.require(o['pr']==209454 and o['proof_blob']=='05edc6a4da1fe1c82c2ebb62a2fffd1df498b240' and o['earned'] is False and o['scoring_authorized'] is False,'ordinary control identity')
    out.append(dict(pr=str(o['pr']),path='proofs/oeis-a389219.lean',reported_disposition='merged',reason='kernel',route_hint='A01/A02/A10 investigation only',evidence='ordinary checker archive and trusted landing log',source_url=f'{REPO}/actions/runs/47657069545/job/146105858177',landing=o['landing'],recorded_submitter=o['author_login_as_recorded'],prior_chars='',candidate_chars='',replacement_gate=None,conditional_quote_minor=None,conditional_scenario='',entitlement_minor=None,status='pending_evidence',missing='prior known scope; distinct effect; authenticated full verification context; admission chronology; ownership and credit coverage; calibrated rule',**s.FLAGS))
    s.require(len(out)==65 and len({(x['pr'],x['path']) for x in out})==65,'historical file census')
    return out,comp

def write_json(path,x): path.write_text(json.dumps(x,indent=2,sort_keys=True,allow_nan=False)+'\n')
def write_csv(path,rows):
    with path.open('w',encoding='utf-8',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)

def run(root=ROOT):
    check_pins(root);rt=routes(root);cats={r['category']:r['template'] for r in rt}
    f=s.strict_json((root/'fixture.json').read_bytes());s.require(f['mode']=='synthetic-only' and f['schema']=='lts.scoring.research.fixture.v1','fixture mode')
    base=s.simulate(f['registry'],f['events'],cats);exp=s.simulate(f['registry'],f['events'],cats,experimental_exceptional=True)
    hist,comp=history(root)
    totals=defaultdict(int)
    for x in base:
        for k,v in x.get('allocation',{}).items():totals[k]+=v
    s.require(sum(totals.values())==sum(x['hypothetical_minor'] or 0 for x in base),'allocation conservation')
    r=root/'results';r.mkdir(exist_ok=True)
    write_csv(r/'category-status.csv',rt);write_csv(r/'historical-assessment.csv',hist)
    write_json(r/'historical-assessment.json',hist);write_json(r/'conditional-shortening.json',comp)
    write_json(r/'synthetic-replay.json',{'mode':'synthetic-only','default':base,'exceptional_sensitivity':exp,'default_allocations_minor':dict(totals),**s.FLAGS})
    # Sensitivity: same real candidate, different invented opening histories.
    a,b=comp['before_chars'],comp['after_chars'];sens=[]
    for anchor,old_best in [(1339,1339),(1500,1339),(2000,1339),(1339,1246)]:
        before=s.curve(anchor,old_best,family='E01');after=s.curve(anchor,min(old_best,b),family='E01')
        sens.append({'scenario':'invented opening history','anchor':anchor,'prior_best':old_best,'candidate_chars':b,'opening_curve_minor':before,'closing_curve_minor':after,'conditional_increment_minor':None if None in (before,after) else after-before,'entitlement_minor':None})
    write_csv(r/'historical-sensitivity.csv',sens)
    summary={'status':'PASS_OFFLINE_NONPOSTING_SCORING_RESEARCH','category_routes':len(rt),'template_counts':dict(Counter(x['template'] for x in rt)),
       'category_codes_with_focused_arithmetic_fixtures':sorted(s.CANDIDATE_MATH|{'E01','E02'}),'historical_records':len(hist),'historical_merged_reported':sum(x['reported_disposition']!='rejected' for x in hist),
       'historical_log_or_archive_corroborated':4,'reported_length_rejection_gates_recomputed':sum(x['replacement_gate'] is False for x in hist),'exact_historical_length_pairs':1,
       'conditional_historical_quotes':sum(x['conditional_quote_minor'] is not None for x in hist),'historical_entitlements_established':0,
       'synthetic_events':len(base),'synthetic_pending_events':sum(x['hypothetical_minor'] is None for x in base),'synthetic_known_subtotal_minor':sum(x['hypothetical_minor'] or 0 for x in base),'synthetic_exceptional_sensitivity_known_subtotal_minor':sum(x['hypothetical_minor'] or 0 for x in exp),
       'actual_awards':0,'new_lean_runs':0,'production_scoring_authorized':False,'performance_hold_unchanged':True,'historical_cutoff_export_received':False}
    write_json(r/'summary.json',summary);return summary

if __name__=='__main__':
    try: print(json.dumps(run(),indent=2))
    except (ValueError,TypeError,KeyError,OSError,subprocess.SubprocessError) as e:
        print(json.dumps({'status':'BLOCKED','reason':str(e),**s.FLAGS}));sys.exit(2)
