#!/usr/bin/env python3
"""Run V1.1 evidence checks and optionally the unchanged full inherited suite."""
import argparse,json,re,subprocess,sys,tempfile
from pathlib import Path,PurePosixPath
import audit as a
COUNTS=[56,77,61,59,76,72,58]
def suite(args,cwd,counts):
 p=subprocess.run([sys.executable,'-B',*args],cwd=cwd,stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=300)
 log=p.stdout.decode();print(log,end='',flush=True);a.req(p.returncode==0 and re.findall(r'^Ran (\d+) tests? in [0-9.]+s$',log,re.M)==list(map(str,counts)) and len(re.findall(r'^OK$',log,re.M))==len(counts) and not re.search(r'^FAILED|^OK \(',log,re.M),'test outcome or count differs');return log
def main(full):
 inputs=a.load()
 if full:
  with tempfile.TemporaryDirectory(prefix='lts-v11-v10-') as td:
   for name,raw in a.archive(inputs['baselines/v10.zip']).items():
    p=PurePosixPath(name);a.req(p.parts[0]=='lts-outcome-shadow-v1.0','baseline root');dest=Path(td).joinpath(*p.parts);dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(raw)
   log=suite(['run_qualification.py','--full'],Path(td)/'lts-outcome-shadow-v1.0',COUNTS);a.req('PASS_BOUNDED_READ_ONLY_SHADOW_OBSERVATION' in log,'baseline status')
 suite(['-m','unittest','-v','test_audit.py'],a.ROOT,[26]);r=a.evaluate(inputs)
 return {'status':r['status'],'inherited_offline_tests_executed':sum(COUNTS) if full else 0,'new_offline_tests':26,'total_offline_tests_executed':26+(sum(COUNTS) if full else 0),'new_digest_matched_archives':r['new_digest_matched_archives'],'historical_batch_file_acceptances_joined':r['historical_batch_file_acceptances_joined'],'ordinary_acceptance_joined':1,'full_production_receipts_admitted':0,**a.FLAGS}
if __name__=='__main__':
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--full',action='store_true');args=p.parse_args()
 try:r=main(args.full);rc=0
 except (ValueError,TypeError,KeyError,OSError,subprocess.SubprocessError) as e:r={'status':'FAIL_OR_BLOCKED','reason':str(e),**a.FLAGS};rc=2
 print(json.dumps(r,indent=2,sort_keys=True));sys.exit(rc)
