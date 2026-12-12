#!/usr/bin/env python3
"""Read-only replay of a fixed historical receipt acquisition. Never contacts GitHub or issues authority."""
import argparse, datetime as dt, hashlib, io, json, re, stat, sys, zipfile
from pathlib import Path, PurePosixPath
ROOT=Path(__file__).resolve().parent
REPO='lefttosolve2/open-math-agents'; FC='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
AX='kernel accepted; axioms within propext, Classical.choice, Quot.sound'
FLAGS={k:False for k in ('authenticity_established','current_target_state_established','current_lease_state_established','independent_kernel_execution','production_equivalence_certified','proof_reuse_authorized','scoring_authorized','credit_denial_authorized','submission_authorized','issuance_enabled','earned','novelty_established','distinct_value_established','production_performance_qualified','authoritative_credit_established')}
FLAGS.update(actual_awards=0,actual_authenticated_checker_receipts=0,production_verified_relationships=0,amount_minor=None)
PINS={
 'baselines/v10.zip':'aa9c7927dc36a2a4feecfe3f719636d351431e42325f038c6137a0526c0e744e',
 'evidence/observations.json':'c6283cc5d2f6e866c2a80c8c597905bbaa1c19cd3ccd72aedf2598a30e5d8df0',
 'evidence/batch-job-extract.txt':'3287021b367810c3ffe492a554387d64202a012c6cc59e84888fe9620407aa28',
 'evidence/ordinary-job-extract.txt':'91ac4269f24e9f5d268ea7ea3e522ea945f151147aa263a8af112bc2af9b1b91',
 'evidence/backlog-job-extract.txt':'3c4f18534b9c81b1c0031f3672a8957483c19f84c314ad6f2a790b3c7252d859',
 'evidence/bv7-15582167355.zip':'d3ed55ec4d814465fc584a62fe5b38646295a719b4ac1beb2b609710fe318722',
 'evidence/bv7-15589015846.zip':'8049604ebd59f1da5dea7377f7d741517095bc444446fd048f989d8545b29a01',
 'evidence/bv7-15594974609.zip':'fad3abab6993c3b2b36217e17e5417dcebc4ff050d5b4476baf3f29eed9b3e9f',
 'evidence/sources/A-H2.lean':'6f3504505adb2814afe84ed65031fbe163dd0324eebd057afe8f331225916bf5',
 'evidence/sources/B-H2.lean':'96ba0ac5f04c1a5146a1f4405bb73b11b8c224cf922b96b536a7961cc04e07fb',
 'evidence/sources/C-H2.lean':'6cbc7b493bb3914164164d65de7e7e83901e43abd0b6233eececf8c07c118e55',
 'evidence/sources/erdos1052-branch-a.lean':'7e2520e1adb11c7e1a635ecf84247b20d9c8b5c74740bc46b8a6aafc63dac5ed',
 'evidence/sources/erdos1052-branch-b.lean':'a1ac44498a4a427bf2da98a3f03cfaada15657df685ab9a95e18644fd3b1ace8',
 'evidence/sources/erdos1052-branch-c.lean':'0518a766a199f4a9f55fe031a125b812f18f74d9ec3a398d9e63b23cfb52b1a0',
 'evidence/sources/lean-toolchain':'3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71',
 'evidence/sources/oeis-a389219.proof.lean':'d0758a7284281de29be04a4ad4337e2af3ba54a18d170aa83bbd2f2ce4d48708',
 'evidence/sources/oeis-a389219.statement.lean':'bb052c4b985c231022ba12d204ca046401685f4360812dcd92477099ddcb7312'}
def req(c,m):
 if not c:raise ValueError(m)
def sha(b):return hashlib.sha256(b).hexdigest()
def oid(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def hex40(x):return isinstance(x,str) and re.fullmatch('[a-f0-9]{40}',x)!=None
def strict(b):
 def pairs(items):
  d={}
  for k,v in items:req(k not in d,'duplicate JSON field');d[k]=v
  return d
 def invalid(x):raise ValueError('nonfinite JSON value')
 return json.loads(b,object_pairs_hook=pairs,parse_constant=invalid)
def load(root=ROOT):
 out={}
 for n,h in PINS.items():
  p=root/n;req(p.is_file() and not p.is_symlink() and p.stat().st_size<=4_000_000,'missing or invalid captured file: '+n);b=p.read_bytes();req(sha(b)==h,'changed captured file: '+n);out[n]=b
 return out
def archive(raw,limit=4_000_000):
 req(len(raw)<=2_000_000,'ZIP input limit')
 with zipfile.ZipFile(io.BytesIO(raw)) as z:
  infos=z.infolist();req(0<len(infos)<=40 and sum(i.file_size for i in infos)<=limit,'ZIP size/census limit')
  d={}
  for i in infos:
   p=PurePosixPath(i.filename);req(i.filename not in d and not p.is_absolute() and '..' not in p.parts and '\\' not in i.filename and '\0' not in i.filename and str(p)==i.filename and not i.is_dir() and stat.S_IFMT(i.external_attr>>16) in (0,stat.S_IFREG) and not i.flag_bits&1,'unsafe ZIP member');d[i.filename]=z.read(i)
  return d
def log_lines(b):
 out={};last=0;last_date=''
 for line in b.decode('utf-8').splitlines():
  n,s=line.split('\t',1);n=int(n);req(n>last and re.match(r'^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d\.\d+Z ',s) is not None,'log line ordering or timestamp');date=s.split(' ',1)[0];req(date>last_date,'log chronology');out[n]=s;last=n;last_date=date
 return out
def body(log,n):return log[n].split(' ',1)[1]
def historical_archives(o,files):
 p=o['batch']['pr'];req(o['marker_time']==1796195933 and p['number']==180935 and p['head']=='99ac05129b155505877d42458ff4dec30a61a4cb','unexpected historical batch');req([a['id'] for a in o['archives']]==[15582167355,15589015846,15594974609],'archive scope changed')
 results=[]
 for a in o['archives']:
  raw=files['evidence/'+a['file']];req(a['name']=='bv-'+str(p['number']%64) and a['repo_id']==a['head_repo_id']==1471973920 and a['branch']=='main' and a['expired'] is False and hex40(a['head']) and a['size']==len(raw) and a['digest']==sha(raw),'GitHub archive binding mismatch')
  f=archive(raw);req(set(f)=={'done.tsv','routes.tsv','verdicts.jsonl'},'archive member census changed')
  done=[l for l in f['done.tsv'].decode().splitlines() if l.split('\t',1)[0]==str(p['number'])];req(len(done)<=1 and (not done or done==[f"{p['number']}\t{p['head']}\t{o['marker_time']}"]),'completion marker binding')
  rows=[strict(l) for l in f['verdicts.jsonl'].splitlines() if l.strip()];req(all(isinstance(r,dict) and type(r.get('pr')) is int for r in rows),'bad verdict row')
  matched=[r for r in rows if r['pr']==p['number']];req(len(matched)<=1,'ambiguous earlier verdict')
  if matched:
   r=matched[0];req(done and r['head']==p['head'] and r['merge']==o['early_merge']['sha'] and r['t']==o['marker_time'] and r['verdict']=='rejected' and r['reason']=='a pull request must add exactly one file under proofs/, reductions/ or statements/ and change nothing else' and r['problem'] is None and r['kind'] is None and r['polarity'] is None,'earlier row is not exact procedural rejection');req(o['early_merge']['parents'][1]==p['head'] and o['early_merge']['files_count']==41,'early merge context differs')
  results.append({'archive_id':a['id'],'run_id':a['run'],'sha256':sha(raw),'member_sha256':sha(f['verdicts.jsonl']),'verdict_rows':len(rows),'completion_marker':bool(done),'matching_pr_rows':len(matched),'status':'PR_LEVEL_FILE_CONTRACT_REJECTION' if matched else 'COMPLETION_MARKER_ONLY' if done else 'NO_MATCH_IN_SELECTED_SHARD','matching_verdict':matched[0] if matched else None,'mathematical_rejection_established':False})
 req([r['status'] for r in results]==['NO_MATCH_IN_SELECTED_SHARD','PR_LEVEL_FILE_CONTRACT_REJECTION','COMPLETION_MARKER_ONLY'],'unexpected acquisition result census')
 return results
def batch_records(o,prior,files):
 b=o['batch'];p=b['pr'];r=b['run'];j=b['job'];l=log_lines(files['evidence/batch-job-extract.txt']);req(p==prior['batch']['pr'] and p['merged'] is True and p['state']=='closed' and b['landing_parents'][1]==p['head'],'batch PR/landing identity')
 req(r['id']==47669142016 and r['path']=='.github/workflows/batch-pr.yml' and r['event']=='workflow_dispatch' and r['repository']==r['head_repository']==REPO and r['branch']=='main' and r['attempt']==1 and r['status']=='completed' and r['conclusion']=='failure' and j=={'id':146145649823,'name':'batch (5)','status':'completed','conclusion':'success','check_and_land_step':'success'} and p['number']%6==5,'trusted run/job boundary')
 req(body(l,229)==b['checkout'] and body(l,328)=='Cache restored from key: lean-mnt-v1-'+FC and body(l,552)=='17:33:06 proofs: 18 files on '+b['checked_base'] and body(l,581)=='17:37:31 #180935 checked: it lands with the loop\'s next group','checkout/base/batch log binding')
 req(body(l,594)==f"**Batch #180935**: 41 files, {b['landing_file_count']} merged in {p['merge']}, 31 not merged.",'merge log binding')
 req([x['label'] for x in b['files']]==['A.H2','B.H2','C.H2'],'cohort differs');out=[]
 for x,t,c in zip(b['files'],prior['targets'][:3],prior['batch']['comment']['rows'][:3]):
  pp=x['proof_path'];rp=x['reduction_path'];pb=files['evidence/sources/'+x['proof_file']];rb=files['evidence/sources/'+x['reduction_file']];req(x['label']==t['label'] and x['occurrence']==t['id'] and pp==t['proof_path']==c['path'] and rp==t['reduction_path'],'wrong proposition or path')
  req(x['submitted']=={'ref':p['head'],'blob':oid(pb)} and x['landed']=={'ref':p['merge'],'blob':oid(pb),'change':'modified'} and oid(pb)==t['proof_blob']==x['frozen_proof_blob'],'submitted/landed proof binding')
  req(x['checked_reduction']=={'ref':b['checked_base'],'blob':oid(rb)} and x['landed_reduction']=={'ref':p['merge'],'blob':oid(rb)} and oid(rb)==t['reduction_blob'],'immediate proposition binding')
  req(body(l,x['accept_line']).strip()=='17:37:30 '+pp+': accepted '+AX,'exact per-file acceptance or axiom report missing')
  credit='merged, credit pending (trusted_caller_required)' if x['label']=='A.H2' else 'merged';req(body(l,x['landing_line']).strip()==f'| `{pp}` | {credit} | {AX}  |','per-file landing report mismatch')
  times=body(l,x['timing_line']);m=re.fullmatch(r'17:37:30 '+re.escape(pp)+r' times: (.+)',times);req(m is not None,'timing report path mismatch');fields={k:float(v) for k,v in re.findall(r'([a-z0-9_]+)=([0-9]+(?:\.[0-9]+)?)',m[1])};req(set(fields)=={'wall','cpu','maxrss_mb','lint','lintread','prepare','stage','build','lean','audit','total'} and fields['wall']>=fields['total']>0 and fields['total']>=fields['build'],'timing report incomplete')
  out.append({'label':x['label'],'status':'HISTORICAL_TRUSTED_MERGER_LOG_ACCEPTANCE_JOINED','pr':p['number'],'author_login_as_recorded':p['author_login'],'proof_path':pp,'proof_blob':oid(pb),'proof_sha256':sha(pb),'target_reduction_blob':oid(rb),'checked_phase_base':b['checked_base'],'submitted_head':p['head'],'landing':p['merge'],'landing_change':'modified','job_id':j['id'],'run_id':r['id'],'source_log_lines':[x['accept_line'],x['timing_line'],x['landing_line']],'credit_report_at_landing':'pending_trusted_caller_required' if x['label']=='A.H2' else 'not_explicitly_held_not_settlement_evidence','wall_seconds':fields['wall'],'build_seconds':fields['build'],'lean_seconds':fields['lean'],'exact_synthetic_check_commit_retained':False,'raw_per_file_verdict_retained':False,**FLAGS})
 d=prior['targets'][3];req(b['priority_path']==d['proof_path'] and b['competing_pr']==163801 and body(l,613)==f'| `{d["proof_path"]}` | rejected | an earlier open pull request from another author (#163801) is waiting with this problem: it goes first. Send this file again if that one is not merged |','priority control differs')
 return out,{'label':'D.H2','status':'HISTORICAL_PRIORITY_REJECTION_NOT_MATHEMATICAL_VERDICT','pr':p['number'],'competing_pr':163801,**FLAGS}
def ordinary_record(o,prior,basefiles,files):
 n=o['ordinary'];old=prior['ordinary'];p=n['pr'];r=n['run'];j=n['job'];a=n['artifact'];l=log_lines(files['evidence/ordinary-job-extract.txt']);m=log_lines(files['evidence/backlog-job-extract.txt']);req(all(n[k]==old[k] for k in ('pr','run','job','artifact','landing')),'ordinary prior identity changed');req(r['conclusion']=='success' and j['conclusion']=='success' and a['run_id']==r['id'] and a['head_sha']==p['head'],'ordinary run binding')
 req(n['checked_parents'][1]==p['head'] and body(l,232)==n['checked_merge'] and body(l,229)==f'HEAD is now at {n["checked_merge"][:7]} Merge {p["head"]} into {n["checked_parents"][0]}','ordinary checked merge mismatch')
 pb=files['evidence/sources/oeis-a389219.proof.lean'];sb=files['evidence/sources/oeis-a389219.statement.lean'];req(n['checked_file']=={'path':'proofs/oeis-a389219.lean','blob':oid(pb),'change':'added'} and oid(pb)==old['submitted_proof']['blob']==old['landing']['blob'] and n['checked_statement']=={'path':'statements/oeis-a389219.lean','blob':oid(sb)} and all(oid(sb)==old['statements'][k]['blob'] for k in ['landing_first_parent','landing','snapshot']),'ordinary source scope mismatch')
 raw=basefiles['evidence/ordinary-verdict.zip'];req(len(raw)==a['size'] and sha(raw)==a['digest'],'ordinary artifact digest mismatch');z=archive(raw);v=strict(z['verdict.json']);req(set(z)=={'verdict.json','pr.txt'} and z['pr.txt']==b'209454\n' and v['file']==n['checked_file']['path'] and v['verdict']=='accepted' and v['ok'] is True and v['polarity']=='proof' and v['errors']==[],'ordinary retained verdict mismatch');axs=re.findall(r"^'OMA\.solution' depends on axioms: \[([^\]]*)\]$",v['log'],re.M);req(len(axs)==1 and set(x.strip() for x in axs[0].split(','))<={'propext','Classical.choice','Quot.sound'},'ordinary axiom report mismatch')
 req(body(l,332)=='Cache restored from key: lean-mnt-v1-'+FC and body(l,371)=='accepted - '+AX and body(l,399)==f'Artifact verdict.zip successfully finalized. Artifact ID {a["id"]}' and body(l,400)==f'Artifact verdict has been successfully uploaded! Final size is {a["size"]} bytes. Artifact ID is {a["id"]}','ordinary upload/acceptance binding')
 br=n['backlog_run'];bj=n['backlog_job'];req(br['id']==47657069545 and br['repository']==br['head_repository']==REPO and br['branch']=='main' and br['path']=='.github/workflows/backlog.yml' and br['status']=='completed' and br['conclusion']=='success' and br['attempt']==1 and bj['id']==146105858177 and bj['conclusion']=='success' and body(m,219)==br['head_sha'],'trusted backlog job mismatch');req(re.fullmatch(r'#209454 run 47680443223\.1: 223s  Tphases=.*merged=219 end=223exit 0 merged by git',body(m,6878)) is not None,'trusted downstream exact run link missing')
 return {'label':'oeis-a389219','status':'ORDINARY_ARTIFACT_AND_TRUSTED_MERGER_LOG_JOINED','pr':p['number'],'author_login_as_recorded':p['author_login'],'checked_merge':n['checked_merge'],'submitted_head':p['head'],'landing':p['merge'],'proof_blob':oid(pb),'statement_blob':oid(sb),'artifact_id':a['id'],'archive_sha256':sha(raw),'verdict_sha256':sha(z['verdict.json']),'checker_run_id':r['id'],'trusted_merger_run_id':br['id'],'trusted_merger_job_id':bj['id'],'raw_per_file_verdict_retained':True,'environment_complete':False,**FLAGS}
def evaluate(files):
 o=strict(files['evidence/observations.json']);req(o['schema']=='lts.receipt-acquisition.observed-projection.v1' and o['repo']==REPO and o['repository_id']==1471973920,'scope changed')
 base=archive(files['baselines/v10.zip']);prefix='lts-outcome-shadow-v1.0/';req(all(k.startswith(prefix) for k in base),'baseline root mismatch');base={k[len(prefix):]:v for k,v in base.items()};prior=strict(base['evidence/github-observations.json']);env=o['environment'];req(env['formal_conjectures_ref']==FC and env['toolchain']=='leanprover/lean4:v4.33.1' and oid(files['evidence/sources/lean-toolchain'])==env['toolchain_blob'] and env['mathlib_revision']==env['packages']['mathlib'] and all(hex40(v) for v in env['packages'].values()) and env['runtime_binary_digests_retained'] is False and env['compiled_outputs_retained'] is False and env['full_import_closure_retained'] is False,'environment evidence scope mismatch')
 early=historical_archives(o,files);rows,d=batch_records(o,prior,files);ordinary=ordinary_record(o,prior,base,files)
 return {'status':'PASS_BOUNDED_TRUSTED_LOG_ACQUISITION','repository':REPO,'new_digest_matched_archives':len(early),'historical_batch_file_acceptances_joined':len(rows),'ordinary_acceptance_joined':1,'full_production_receipts_admitted':0,'archive_findings':early,'batch_records':rows,'priority_control':d,'ordinary_record':ordinary,'environment_observation':env,'aggregate_h2_reported_wall_seconds':round(sum(x['wall_seconds'] for x in rows),2),'aggregate_h2_reported_build_seconds':round(sum(x['build_seconds'] for x in rows),2),'live_performance_experiment_executed':False,'new_live_kernel_executions':0,**FLAGS}
def run(root=ROOT):return evaluate(load(root))
if __name__=='__main__':
 try:r=run();rc=0
 except (ValueError,TypeError,KeyError,OSError,UnicodeError,zipfile.BadZipFile) as e:r={'status':'BLOCKED','reason':str(e),**FLAGS};rc=2
 print(json.dumps(r,indent=2,sort_keys=True,allow_nan=False));sys.exit(rc)
