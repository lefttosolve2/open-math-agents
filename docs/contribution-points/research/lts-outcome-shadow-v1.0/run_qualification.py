#!/usr/bin/env python3
"""Reproduce the bounded captured-evidence gate; never call GitHub or Lean."""
import argparse, json, re, subprocess, sys, tempfile
from pathlib import Path
import shadow as s
NEW_TESTS=58

def execute(args,cwd,counts):
 p=subprocess.run([sys.executable,'-B',*args],cwd=cwd,stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=300)
 log=p.stdout.decode('utf-8');print(log,end='',flush=True)
 s.req(p.returncode==0 and re.findall(r'^Ran (\d+) tests? in [0-9.]+s$',log,re.M)==list(map(str,counts)) and len(re.findall(r'^OK$',log,re.M))==len(counts) and not re.search(r'^FAILED|^OK \(',log,re.M),'qualification count or outcome differs')
 return log

def run(full):
 if full:
  with tempfile.TemporaryDirectory(prefix='lts-v10-regression-') as td:
   v09=s.extract_v09(Path(td)/'baseline');log=execute(['run_qualification.py','--full'],v09,[56,77,61,59,76,72]);s.req('PASS_OFFLINE_NONPOSTING_PROOF_DISCOVERY' in log,'baseline qualification status differs')
 execute(['-m','unittest','-v','test_shadow.py'],s.ROOT,[NEW_TESTS]);r=s.run(list(s.LABELS));s.req(sum(x['status']=='PROOF_FILE_PRESENT_AT_OBSERVED_COMMIT' for x in r['targets'])==4 and sum(x['status']=='OUTSIDE_FRESH_READ_SCOPE' for x in r['targets'])==12 and not any(x['recommend_new_task'] for x in r['targets']),'shadow result census differs')
 return {'status':r['status'],'new_offline_tests':NEW_TESTS,'inherited_offline_tests_executed':401 if full else 0,'total_offline_tests_executed':NEW_TESTS+(401 if full else 0),'actual_downloaded_checker_archives':2,'actual_matched_ordinary_stage_verdicts':1,'actual_h2_per_file_receipts_admitted':0,'fresh_target_paths_checked':4,'targets_present_at_observed_commit':4,'outside_fresh_read_scope':12,'new_task_recommendations':0,'live_performance_experiment_executed':False,'live_kernel_executions':0,**s.FLAGS}
if __name__=='__main__':
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--full',action='store_true');args=p.parse_args()
 try:r=run(args.full);rc=0
 except (ValueError,OSError,TypeError,KeyError,subprocess.SubprocessError) as e:r={'status':'FAIL_OR_BLOCKED','reason':str(e),**s.FLAGS};rc=2
 print(json.dumps(r,indent=2,sort_keys=True));sys.exit(rc)
