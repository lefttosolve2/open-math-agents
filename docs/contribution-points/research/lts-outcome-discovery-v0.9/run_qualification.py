#!/usr/bin/env python3
"""Repeat V0.9 offline tests; optional exact inherited regression (cryptography required)."""
import argparse, json, os, re, subprocess, sys, tempfile, zipfile
from pathlib import Path
from evidence_audit import ROOT, V08, FLAGS, COUNTS, pinned, extract_pinned_baseline, load_module, audit, require
from discover import verify_package, Catalogue
from collections import Counter

NEW_TESTS=72

def execute(args,cwd,counts):
    p=subprocess.run([sys.executable,'-B',*args],cwd=cwd,stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=240)
    log=p.stdout.decode('utf-8');print(log,end='',flush=True)
    require(p.returncode==0 and re.findall(r'^Ran (\d+) tests? in [0-9.]+s$',log,re.M)==list(map(str,counts)) and
            len(re.findall(r'^OK$',log,re.M))==len(counts) and not re.search(r'^FAILED|^OK \(',log,re.M),'qualification count or outcome differs')
    return log

def run(full):
    verify_package();a=audit();cat=Catalogue(a)
    if full:
        with tempfile.TemporaryDirectory(prefix='v09-regression-') as td:
            t=Path(td);v08=extract_pinned_baseline(pinned(ROOT/'baselines/v08.zip',V08),t/'v08');v8=load_module(v08/'reuse.py');v07,_=v8.extract_baselines(t,v08)
            log=execute(['run_qualification.py'],v07,[56,77,61,59]);require('PASS_OFFLINE_PROOF_REUSE_RECEIPT_CONTRACT_LAB_ONLY' in log,'V0.7 status differs')
            execute(['-m','unittest','-v','test_reuse.py'],v08,[76])
    execute(['-m','unittest','-v','test_discovery.py'],ROOT,[NEW_TESTS])
    rows=cat.lookup_many(cat.list_targets())
    counts=Counter(r['status'] for r in rows)
    require(counts=={'RELATIONSHIP_ONLY':8,'UNRESOLVED_RELATIONSHIP':4,'HISTORICAL_TARGET_PROOF_OBSERVED':2,'RETAINED_SOURCE_PROOF':1,'RETAINED_LOCAL_TRANSFER':1},'real discovery census differs')
    return {'status':'PASS_OFFLINE_NONPOSTING_PROOF_DISCOVERY','new_offline_tests':NEW_TESTS,
            'inherited_regression_tests_executed':329 if full else 0,'total_offline_tests_executed':NEW_TESTS+(329 if full else 0),
            'retained_v08_local_checks_reaudited':a['retained_local_checks'],'retained_v08_files_reaudited':a['raw_files_audited'],
            'retained_proposition_occurrences':len(rows),'retained_direct_transfer_targets':len(cat.transfers),
            'actual_lookup_status_counts':dict(counts),'real_frozen_checkout_snapshot_verified_this_run':False,
            'live_kernel_checks_executed_this_run':0,'production_performance_qualified':False,**FLAGS,**COUNTS}

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--full',action='store_true',help='also rerun all 329 inherited tests; V0.7 requires installed cryptography')
    try:r=run(p.parse_args().full);rc=0
    except (ValueError,OSError,KeyError,TypeError,subprocess.SubprocessError,zipfile.BadZipFile) as e:r={'status':'FAIL_OR_BLOCKED_OFFLINE_PROOF_DISCOVERY','reason':str(e),**FLAGS,**COUNTS};rc=2
    print(json.dumps(r,indent=2,sort_keys=True));sys.exit(rc)
