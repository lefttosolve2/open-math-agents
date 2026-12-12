#!/usr/bin/env python3
"""Bounded nonposting replay of observed GitHub metadata and actual artifact bytes.

No network, write, submission, issuer, point calculation or live assignment API.
Retained metadata projections are not signed production attestations.
"""
import argparse, datetime as dt, hashlib, io, json, os, re, stat, subprocess, sys, tempfile, time, zipfile
from pathlib import Path, PurePosixPath
ROOT=Path(__file__).resolve().parent
REPO='lefttosolve2/open-math-agents'; API='https://api.github.com/repos/'+REPO; WEB='https://github.com/'+REPO
PIN={
 'baselines/v09.zip':'d2863f5419af120756a4e7f0a19217cdea1052c770cc879439321e8cd2de97dd',
 'evidence/github-observations.json':'ccc52a397e012c5687bd6a947b481aca83361a0709ee183fbebb1deb88ec773d',
 'evidence/ordinary-submitted-proof.lean':'d0758a7284281de29be04a4ad4337e2af3ba54a18d170aa83bbd2f2ce4d48708',
 'evidence/ordinary-verdict.zip':'d0ec023013684da07c25c2486d9600302cf4de2a7113078c93c8f425b3ef1b9a',
 'evidence/batch-verdicts.zip':'48698b675af7baf1fdf1c717c6abff9d538a2c40f6c9ecd5bf46d83e4956937d'}
FLAGS={k:False for k in ('authenticity_established','current_target_state_established','independent_kernel_execution','production_equivalence_certified','proof_reuse_authorized','scoring_authorized','credit_denial_authorized','submission_authorized','issuance_enabled','earned','novelty_established','distinct_value_established','production_performance_qualified','current_lease_state_established','authoritative_credit_established')}
FLAGS.update(actual_awards=0,actual_authenticated_checker_receipts=0,production_verified_relationships=0,amount_minor=None)
AXIOMS={'propext','Classical.choice','Quot.sound'}
LABELS=tuple(b+'.H'+str(h) for b in 'ABCD' for h in range(1,5)); H2=tuple(b+'.H2' for b in 'ABCD')

def req(c,m):
 if not c:raise ValueError(m)
def sha(b):return hashlib.sha256(b).hexdigest()
def oid(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def ishex(x,n=40):return isinstance(x,str) and re.fullmatch('[a-f0-9]{'+str(n)+'}',x) is not None
def wire(x):return json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=True,allow_nan=False).encode()
def strict(raw):
 def pairs(xs):
  d={}
  for k,v in xs:req(k not in d,'duplicate JSON field');d[k]=v
  return d
 def invalid(x):raise ValueError('nonfinite JSON value')
 return json.loads(raw,object_pairs_hook=pairs,parse_constant=invalid)
def utc(s):
 req(isinstance(s,str) and re.fullmatch(r'\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ',s),'expected UTC timestamp')
 return dt.datetime.fromisoformat(s[:-1]+'+00:00')
def pinned(name,root=ROOT):
 p=root/name;req(name in PIN and p.is_file() and not p.is_symlink() and p.stat().st_size<=4_000_000,'invalid pinned input: '+name)
 b=p.read_bytes();req(sha(b)==PIN[name],'pinned input changed: '+name);return b

def members(raw,expected=None,max_files=40,max_bytes=3_000_000):
 req(isinstance(raw,bytes) and len(raw)<=2_000_000,'archive input limit')
 with zipfile.ZipFile(io.BytesIO(raw)) as z:
  infos=z.infolist();req(0<len(infos)<=max_files and sum(i.file_size for i in infos)<=max_bytes,'archive limits')
  seen=set();out={}
  for i in infos:
   n=i.filename;p=PurePosixPath(n)
   req(n not in seen and not p.is_absolute() and p.parts and '..' not in p.parts and '\\' not in n and '\x00' not in n and str(p)==n.rstrip('/') and not i.is_dir() and stat.S_IFMT(i.external_attr>>16) in (0,stat.S_IFREG) and not (i.flag_bits&1),'unsafe archive member')
   seen.add(n);out[n]=z.read(i)
  if expected is not None:req(set(out)==expected,'archive census differs')
  return out

def extract_v09(dest,root=ROOT):
 raw=pinned('baselines/v09.zip',root);dest.mkdir()
 for n,b in members(raw,max_files=40).items():
  p=PurePosixPath(n);req(p.parts[0]=='lts-outcome-discovery-v0.9' and len(p.parts)>1,'baseline root differs');q=dest.joinpath(*p.parts[1:]);q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(b)
 return dest

def previous(dest):
 p=subprocess.run([sys.executable,'-B',str(dest/'discover.py'),'--all','--json'],cwd=dest,stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=90)
 req(p.returncode==0 and len(p.stdout)<1_000_000,'V0.9 audit failed');rows=strict(p.stdout)
 req(isinstance(rows,list) and len(rows)==16 and {r['query'] for r in rows}==set(LABELS) and all(r['submission_authorized'] is False and r['scoring_authorized'] is False for r in rows),'V0.9 result census or authority differs')
 return {r['query']:r for r in rows}

def archive_binding(raw,a,run,name):
 req(type(a['size']) is int and a['size']==len(raw) and ishex(a['digest'],64) and sha(raw)==a['digest'] and a['expired'] is False and a['name']==name and type(a['id']) is int and a['id']>0 and a['run_id']==run['id'],'artifact binding differs')
 req(run['repository']==REPO and run['status']=='completed' and run['conclusion']=='success' and ishex(run['head_sha']) and type(run['run_attempt']) is int and run['run_attempt']==1,'run binding differs')

def ordinary(o,raw,proof,main):
 a=o['artifact'];r=o['run'];p=o['pr'];job=o['job'];l=o['landing'];s=o['submitted_proof'];c=o['current_proof'];w=o['workflow_trust']
 archive_binding(raw,a,r,'verdict')
 req(a['repository_id']==1471973920 and a['head_repository_id']==1476347153 and r['head_repository']=='DanielZagaynov/open-math-agents' and a['head_sha']==r['head_sha']==p['head']==job['head_sha']==s['ref'] and r['event']=='pull_request' and r['path']=='.github/workflows/check-proof.yml' and r['name']=='check-proof #'+str(p['number']),'ordinary run/head mismatch')
 req(job['conclusion']=='success' and job['steps']=={'Compile and audit axioms':'success','Run actions/upload-artifact@v4':'success','Fail unless accepted':'success'},'job evidence differs')
 req(p['base']=='main' and p['state']=='closed' and p['merged'] is True and p['merge']==l['sha'] and len(l['parents'])==2 and l['parents'][1]==p['head'] and l['change']=='added','merge lineage differs')
 req(s['path']==l['path']==c['path']=='proofs/oeis-a389219.lean' and oid(proof)==s['blob']==l['blob']==c['blob'] and c['ref']==main,'proof binding differs')
 f=members(raw,{'verdict.json','pr.txt'},max_files=2,max_bytes=16_384);req(f['pr.txt']==(str(p['number'])+'\n').encode(),'PR number differs')
 v=strict(f['verdict.json']);req(v['file']==s['path'] and v['problem']=='oeis-a389219' and v['type']=='proof' and v['verdict']=='accepted' and v['ok'] is True and v['polarity']=='proof' and v['errors']==[] and v['theorem']=='OMA.solution' and v['imports']=='OMAStatements.S_oeis_a389219' and v['decl']=='OMA.S_oeis_a389219.main' and v['target']=='type_of% @OMA.S_oeis_a389219.main' and v['prerequisite']=='statements/oeis-a389219.lean','verdict target differs')
 # The saved ordinary verdict is an untrusted-stage report, not a new local audit.
 matches=re.findall(r"^'OMA\.solution' depends on axioms: \[([^\]]*)\]$",v['log'],re.M);req(len(matches)==1,'missing or ambiguous recorded axiom report');axs=[x.strip() for x in matches[0].split(',') if x.strip()];req(len(axs)==len(set(axs)) and set(axs)<=AXIOMS,'recorded forbidden axiom')
 st=o['statements'];req(set(st)=={'submitted_head','landing_first_parent','landing','snapshot'} and all(x['path']==v['prerequisite'] for x in st.values()),'statement scope differs')
 req(st['submitted_head']=={'ref':p['head'],'path':v['prerequisite'],'status':'http_404_unresolved','blob':None},'submitted statement uncertainty differs')
 req(st['landing_first_parent']['ref']==l['parents'][0] and st['landing']['ref']==l['sha'] and st['snapshot']['ref']==main and all(st[k]['status']=='observed' and ishex(st[k]['blob']) for k in ('landing_first_parent','landing','snapshot')) and len({st[k]['blob'] for k in ('landing_first_parent','landing','snapshot')})==1,'statement observation differs')
 req(w['stage']=='untrusted_compilation' and w['trusted_stage_required']=='verdict.yml' and w['exact_checked_merge_context_retained'] is False and w['ref']==l['parents'][0],'workflow trust boundary differs')
 return {'status':'MATCHED_GITHUB_ARTIFACT_UNTRUSTED_STAGE','artifact_id':a['id'],'archive_sha256':sha(raw),'member_sha256':sha(f['verdict.json']),'run_id':r['id'],'pr':p['number'],'proof_blob':s['blob'],'proof_sha256':sha(proof),'statement_context':'incomplete_exact_checked_merge_context','observed_verdict':'accepted','reported_axioms':sorted(axs),'author_login_as_recorded':p['author_login'],'trusted_verdict_stage_retrieved':False,**FLAGS}

def batch(o,raw,rows):
 a=o['artifact'];r=o['run'];p=o['pr'];archive_binding(raw,a,r,'bv-'+str(p['number']%64))
 req(r['event']=='schedule' and r['path']=='.github/workflows/batch-check.yml' and r['head_repository']==REPO and p['state']=='closed' and p['merged'] is True and p['base']=='main' and o['ordinary_run']['conclusion']=='skipped','batch scope differs')
 f=members(raw,{'done.tsv','routes.tsv','verdicts.jsonl'},max_files=3,max_bytes=2_000_000)
 lines=f['done.tsv'].decode('utf-8').splitlines();hits=[l.split('\t') for l in lines if l.split('\t',1)[0]==str(p['number'])];req(len(hits)==1 and len(hits[0])==3 and hits[0][1]==p['head'] and hits[0][2].isdigit(),'batch completion entry differs')
 vv=[strict(l) for l in f['verdicts.jsonl'].splitlines() if l.strip()];req(all(isinstance(x,dict) and type(x.get('pr')) is int for x in vv),'batch verdict shape differs')
 matched=[x for x in vv if x['pr']==p['number']];req(not matched,'captured batch evidence changed; re-audit exact file receipts')
 comment=o['comment'];req(comment['author']=='github-actions[bot]' and [x['path'] for x in comment['rows']]==[x['proof_path'] for x in rows] and [x['reported'] for x in comment['rows']]==['merged_credit_pending_trusted_caller_required','merged_kernel_accepted','merged_kernel_accepted','rejected_earlier_pr_163801'],'comment projection differs')
 return {'status':'COMPLETION_MARKER_ONLY_PER_FILE_VERDICTS_MISSING','artifact_id':a['id'],'archive_sha256':sha(raw),'run_id':r['id'],'pr':p['number'],'done_head_matched':True,'target_pr_verdict_rows':len(matched),'all_retained_verdict_rows':len(vv),'excluded_other_pr_numbers':sorted({x['pr'] for x in vv}),'historical_comment_reports_three_accepted':True,'receipt_authorized':False,**FLAGS}

def validate_snapshot(o,prior):
 req(o['schema']=='lts.shadow-discovery.observed-projection.v1' and o['repository']==REPO and o['scope']=='bounded_read_only_research' and o['observations_are_projections_not_signed_raw_api_responses'] is True,'observation scope differs')
 m=o['main'];a=o['after'];window=o['collection_window_utc'];req(m['url']==a['url']==API+'/branches/main' and ishex(m['ref']) and ishex(a['ref']) and ishex(m['tree']) and m['ref']!=a['ref'] and utc(m['commit_time'])<=utc(window['started'])<=utc(window['ended']) and utc(m['commit_time'])<utc(a['commit_time'])<=utc(window['ended']),'snapshot chronology differs')
 rows=o['targets'];req([r['label'] for r in rows]==list(H2),'unexpected fresh target census')
 for r in rows:
  q=prior[r['label']]['target'];req(r['id']==q['id'] and r['proof_path']==q['proof_path'] and r['reduction_path']==q['reduction_path'] and r['reduction_blob']==q['reduction_git_blob'] and r['ref']==m['ref'] and ishex(r['proof_blob']),'target binding differs')
  req(r['proof_url']==WEB+'/blob/'+m['ref']+'/'+r['proof_path'] and r['reduction_url']==WEB+'/blob/'+m['ref']+'/'+r['reduction_path'],'observation URL differs')
  obs=prior[r['label']]['historical_target_proof_observation']
  if obs is not None:req(r['proof_blob']==obs['git_blob'],'known source changed; re-audit required')
 d=rows[-1];req(a['d_proof_blob']==d['proof_blob'] and a['d_proof_path']==d['proof_path'] and a['d_proof_url']==WEB+'/blob/'+a['ref']+'/'+d['proof_path'],'later target observation differs')
 p=o['priority'];req(type(p['pr']) is int and p['pr']==163801 and ishex(p['head']) and p['state']=='open' and p['merged'] is False and p['base']=='main' and p['changed_paths']==[d['proof_path']] and p['url']==WEB+'/pull/163801','competing PR scope differs')
 return {r['label']:r for r in rows}

def lookup(label,prior,o,observed,suppressed=False,source_suppressed=False):
 req(label in prior,'unknown or out-of-scope target')
 r=prior[label];t=observed.get(label);base={'query':label,'target':r['target'],'historical_status':r['status'],'candidate':None,'research_lead':None,'recommend_new_task':False,'live_availability':'unknown','lease_state':'unknown','historical_credit_state':'unverified','metadata_authentication':'connected_github_observation_not_production_attestation',**FLAGS}
 if suppressed:return dict(base,status='WITHHELD_LOCAL_RESTRICTION',reason='Local restriction suppresses retained evidence; no task suggested.')
 if t is None:return dict(base,status='OUTSIDE_FRESH_READ_SCOPE',reason='Historical evidence only; target not refreshed in this bounded cohort.')
 base.update(observed_main_commit=o['main']['ref'],proof_file_at_observed_commit='present',observed_proof_blob=t['proof_blob'],observed_proof_url=t['proof_url'],reduction_blob_matches_frozen=True,main_advanced_during_collection=True,latest_snapshot_ref=o['after']['ref'],full_current_import_closure_checked=False)
 if r['candidate'] and not source_suppressed:
  c=r['candidate'];base['research_lead']={'kind':c['kind'],'source_path':c['source_path'],'source_url':c['source_url'],'source_credit_as_recorded':c['source_credit_as_recorded'],'local_transfer_reported':c['target_witness'] is not None,'source_pr':c['pr'],'historical_only':True,'receipt_authorized':False}
 if label=='D.H2':base.update(second_pinned_observation={'ref':o['after']['ref'],'blob':o['after']['d_proof_blob'],'url':o['after']['d_proof_url']},competing_pr_observation=o['priority'])
 return dict(base,status='PROOF_FILE_PRESENT_AT_OBSERVED_COMMIT',reason='Do not recommend solving an apparently unfilled target. File presence is not current mathematical validity, lease status, or credit eligibility.')

def evidence(prior,root=ROOT):
 o=strict(pinned('evidence/github-observations.json',root));obs=validate_snapshot(o,prior)
 receipts=[ordinary(o['ordinary'],pinned('evidence/ordinary-verdict.zip',root),pinned('evidence/ordinary-submitted-proof.lean',root),o['main']['ref']),batch(o['batch'],pinned('evidence/batch-verdicts.zip',root),o['targets'])]
 return o,obs,receipts

def run(targets=None,suppressed=(),root=ROOT):
 with tempfile.TemporaryDirectory(prefix='lts-v10-v09-') as td:prior=previous(extract_v09(Path(td)/'baseline',root))
 o,obs,receipts=evidence(prior,root);targets=list(H2) if targets is None else targets
 req(isinstance(targets,list) and 1<=len(targets)<=16 and len(set(targets))==len(targets) and set(targets)<=set(LABELS),'invalid target selection')
 req(len(set(suppressed))==len(suppressed) and set(suppressed)<=set(LABELS),'unknown or duplicate restriction');rows=[lookup(q,prior,o,obs,q in suppressed,'A.H2' in suppressed) for q in targets]
 return {'status':'PASS_BOUNDED_READ_ONLY_SHADOW_OBSERVATION','repository':REPO,'observation_window':o['collection_window_utc'],'main_commit':o['main']['ref'],'later_main_commit':o['after']['ref'],'targets':rows,'checker_artifacts':receipts,'actual_downloaded_checker_archives':2,'actual_matched_ordinary_stage_verdicts':1,'actual_h2_per_file_receipts_admitted':0,'live_kernel_executions':0,'live_performance_experiment_executed':False,**FLAGS}

if __name__=='__main__':
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('targets',nargs='*');p.add_argument('--all',action='store_true');p.add_argument('--suppress',action='append',default=[]);args=p.parse_args()
 try:
  req(not(args.all and args.targets),'use --all or explicit targets');r=run(list(LABELS) if args.all else args.targets or None,args.suppress);rc=0
 except (ValueError,TypeError,KeyError,OSError,UnicodeError,zipfile.BadZipFile,subprocess.SubprocessError) as e:r={'status':'BLOCKED','reason':str(e),**FLAGS};rc=2
 print(json.dumps(r,indent=2,sort_keys=True,allow_nan=False));sys.exit(rc)
