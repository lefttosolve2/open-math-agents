"""Re-derive a fixed archival proof-discovery catalogue; never execute Lean.

The exact retained archives are inputs, not production authentication.
"""
from pathlib import Path, PurePosixPath
import hashlib, importlib.util, io, json, math, re, stat, subprocess, sys, tempfile, zipfile

ROOT = Path(__file__).resolve().parent
V08 = 'fa04f1d8da924f273774659143fe3f5e435eb6548ab2fb249a9cdd54b43df53e'
RUN = 'faadf170e8b9931c550689ae9670a993bfc5e67bf396649072a48eadb3249961'
REF = '7b89561ebeec8b0fd1d224c8a0363128371f9de8'
REPO = 'lefttosolve2/open-math-agents'
UPSTREAM = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
ENV = '91b399a88887170d1ff07d5ef4961842b0ded6d7bbd739283b2dec6c224c3da4'
FLAGS = {k: False for k in ('authenticity_established','production_equivalence_certified',
    'independent_kernel_execution','proof_reuse_authorized','scoring_authorized',
    'credit_denial_authorized','submission_authorized','issuance_enabled','earned',
    'novelty_established','distinct_value_established','current_target_state_established')}
FLAGS['amount_minor'] = None
COUNTS = {'actual_awards': 0, 'actual_authenticated_checker_receipts': 0,
          'production_verified_relationships': 0}


def require(ok, msg):
    if not ok: raise ValueError(msg)


def sha(raw): return hashlib.sha256(raw).hexdigest()
def wire(value): return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=True, allow_nan=False).encode()
def hexpin(value, n=64): return isinstance(value, str) and re.fullmatch('[a-f0-9]{'+str(n)+'}', value) is not None

def strict_json(raw):
    def pairs(xs):
        d = {}
        for k, v in xs:
            require(k not in d, 'duplicate JSON field'); d[k] = v
        return d
    def reject(s): raise ValueError('nonfinite JSON value')
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=reject)


def pinned(path, digest, limit=8_000_000):
    require(path.is_file() and not path.is_symlink() and path.stat().st_size <= limit, 'invalid pinned input: '+path.name)
    raw = path.read_bytes(); require(sha(raw) == digest, 'pinned input changed: '+path.name)
    return raw


def archive_files(raw, top, max_files=128, max_bytes=8_000_000):
    """Return files beneath a single expected root, no extracted untrusted code."""
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        entries=z.infolist(); require(len(entries)<=max_files, 'archive entry limit')
        require(sum(x.file_size for x in entries)<=max_bytes, 'archive expansion limit')
        seen=set(); out={}
        for x in entries:
            n=x.filename; p=PurePosixPath(n)
            require(n not in seen and not p.is_absolute() and p.parts and p.parts[0]==top and
                    '..' not in p.parts and '\\' not in n and '\x00' not in n and
                    str(p)==n.rstrip('/') and not stat.S_ISLNK(x.external_attr>>16), 'unsafe or duplicate archive member')
            seen.add(n)
            if x.is_dir(): continue
            require(len(p.parts)>1 and stat.S_IFMT(x.external_attr>>16) in (0,stat.S_IFREG), 'invalid archive file type')
            out[str(PurePosixPath(*p.parts[1:]))]=z.read(x)
        return out


def extract_pinned_baseline(raw, dest):
    require(sha(raw)==V08,'V0.8 baseline changed')
    dest=Path(dest); dest.mkdir()
    for name,b in archive_files(raw,'lts-outcome-proof-reuse-v0.8').items():
        p=dest/name; p.parent.mkdir(parents=True,exist_ok=True); p.write_bytes(b)
    return dest


def load_module(path):
    # Only from the exact digest-pinned code archive, never from result ZIP.
    name='_lts_v09_frozen_v08_reuse'; spec=importlib.util.spec_from_file_location(name,path)
    mod=importlib.util.module_from_spec(spec); sys.modules[name]=mod
    try: spec.loader.exec_module(mod)
    finally: sys.modules.pop(name,None)
    return mod


def finite_seconds(v): return type(v) in (int,float) and math.isfinite(v) and v>=0

def check_test_log(raw, count):
    s=raw.decode('utf-8'); require(re.findall(r'^Ran (\d+) tests? in [0-9.]+s$',s,re.M)==[str(count)] and
        len(re.findall(r'^OK$',s,re.M))==1 and s.rstrip().endswith('\nOK') and
        not re.search(r'^FAILED|^OK \(',s,re.M),'retained test log differs')


def audit_records(files, v8, fresh, source_bytes):
    """Semantic consistency checks; public admission also requires exact archive pin.

    This cannot establish that the saved compiler output actually came from Lean.
    """
    names={'result.json','partial-result.json','plan.json','actual-audit.json','actual-audit.stderr',
           'staged-sources.json','build.log','build.stderr','v08-tests.log','sandbox-write-probe.txt',
           v8.SOURCE_FILE,'source-compile.jsonl','source-compile.stderr'}
    for b in 'ABCD': names.update({f'stage-{b}.log',f'stage-{b}.stderr'})
    for c in v8.CASES: names.update({f'LTSReuseWitness_{c.id}.lean',f'{c.id}.jsonl',f'{c.id}.stderr'})
    require(set(files)==names,'unexpected or missing retained files')
    require(wire(strict_json(files['actual-audit.json']))==wire(fresh),'saved registry audit differs from fresh replay')
    require(files['actual-audit.stderr']==b'','unexpected registry audit stderr')
    plan=v8.plan_from_audit(fresh, source_bytes)
    require(wire(strict_json(files['plan.json']))==wire(plan),'retained plan differs')
    require(files[v8.SOURCE_FILE]==v8.source_exact(source_bytes),'original proof bytes differ')
    r=strict_json(files['result.json']); require(r['status']=='PASS_LOCAL_NONPOSTING_PROOF_REUSE' and r['reason'] is None,'retained run did not pass')
    require(all(r[k] is v for k,v in FLAGS.items()) and all(type(r[k]) is int and r[k]==v for k,v in COUNTS.items()),'unexpected authority in retained result')
    require(r['repository']==REPO and r['frozen_ref']==REF and r['local_execution_reported'] is True and
            r['actual_registry_reaudit']==fresh['status'] and r['new_offline_tests']==76 and
            wire(r['source'])==wire(plan['source']) and r['plan_sha256']==sha(wire(plan)), 'result scope differs')
    require(r['repo_before']==r['repo_after']=={'head':REF,'tracked_status':''} and
            r['fc_before']==r['fc_after'] and r['fc_before']['head']==UPSTREAM,'reported source checkout differs')
    require(r['sandbox_external_write_probe']=='denied' and files['sandbox-write-probe.txt']==b'unchanged\n','reported sandbox probe differs')
    env=r['environment']; require(r['environment_digest']==sha(wire(env))==ENV,'environment digest differs')
    require(env['frozen_ref']==REF and env['formal_conjectures_ref']==UPSTREAM and env['source_sha256']==v8.SOURCE_SHA and
            env['plan_sha256']==r['plan_sha256'] and env['protocol']=='lts.local-proof-reuse.v0.8' and
            env['local_trusted_dependency_cache_assumed'] is True and env['stage_git_blob']=='e0e6064c6c70e6e184a9186571a4a4131bfc128b' and
            env['checker_git_blob']=='6098833f653126b3398d5827a352e3c171291b22','recorded checker context differs')
    for k in ('catalog_sha256','configured_lakefile_sha256','manifest_sha256','lean_binary_sha256','lake_binary_sha256'):
        require(hexpin(env[k]),'invalid environment digest')
    require(isinstance(env['dependency_revisions'],dict) and len(env['dependency_revisions'])==9 and all(hexpin(x,40) for x in env['dependency_revisions'].values()),'invalid dependency revision census')
    staged=strict_json(files['staged-sources.json']); require(isinstance(staged,list) and len(staged)==14 and sha(wire(staged))==env['staged_sources_sha256'],'staged source census/digest differs')
    by_path={}
    for row in staged:
        p=row['path']; require(set(row)=={'path','module','git_blob','sha256'} and p not in by_path and
            re.fullmatch(r'reductions/[A-Za-z0-9_.-]+\.lean',p) and hexpin(row['git_blob'],40) and hexpin(row['sha256']) and
            row['module']=='OMAReductions.R_'+p.split('/')[-1][:-5].replace('.','_'),'invalid staged source row')
        by_path[p]=row
    for b,stem in v8.STEMS.items():
        row=by_path['reductions/'+stem+'.lean'];require((row['git_blob'],row['sha256'])==v8.OCC[b][1:],'exact cohort source differs')
    build=r['build'];require(type(build['exit_code']) is int and build['exit_code']==0 and build['timed_out'] is False and finite_seconds(build['seconds']) and b'Build completed successfully' in files['build.log'],'reported build did not complete')
    sc=r['source_compile'];require(sc['passed'] is True and type(sc['return_code']) is int and sc['return_code']==0 and sc['timed_out'] is False and finite_seconds(sc['seconds']) and sc['source_sha256']==v8.SOURCE_SHA,'reported source compile failed')
    require(sc['stdout_sha256']==sha(files['source-compile.jsonl']) and sc['stderr_sha256']==sha(files['source-compile.stderr']) and all(m['severity']!='error' for m in v8.messages(files['source-compile.jsonl'])),'source compile logs differ')
    require(v8.SOURCE_MODULE+'.olean' in sc['compiled_outputs'] and all(hexpin(x) for x in sc['compiled_outputs'].values()),'missing recorded compiled module digest')
    check_test_log(files['v08-tests.log'],76)
    rows=r['witnesses']; require([x['id'] for x in rows]==[x.id for x in v8.CASES],'witness census or order differs')
    rederived=[]
    for case,row in zip(v8.CASES,rows):
        name='LTSReuseWitness_'+case.id+'.lean'; raw=files[name]
        nonce=re.findall(rb'^#print "(LTS_REUSE_[a-f0-9]{48})"$',raw,re.M);require(len(nonce)==1,'witness nonce differs')
        expected,meta=v8.witness(case,nonce[0].decode());require(expected==raw,'generated witness bytes differ')
        out=files[case.id+'.jsonl'];err=files[case.id+'.stderr']
        require(finite_seconds(row['elapsed_seconds']),'invalid elapsed time')
        observed={'id':case.id,'expected':case.expected,'target':v8.decl(case.branch,case.hyp),
            'return_code':row['return_code'],'timed_out':row['timed_out'],'elapsed_seconds':row['elapsed_seconds'],
            'witness_sha256':sha(raw),'stdout_sha256':sha(out),'stderr_sha256':sha(err),
            'environment_digest':ENV,'plan_sha256':sha(wire(plan)),**v8.classify(case,meta,name,row['return_code'],out,row['timed_out'])}
        require(wire(row)==wire(observed) and observed['passed'] is True,'witness classification or binding differs: '+case.id)
        rederived.append(observed)
    summary=v8.summarize(rederived,True);require(summary['all_passed'] is True and wire(summary)==wire(r['summary']),'reconstructed summary differs')
    partial=strict_json(files['partial-result.json']); expected=dict(r)
    for k in ('fc_after','repo_after','summary'):expected.pop(k)
    expected.update(local_execution_reported=False,status='BLOCKED')
    require(wire(partial)==wire(expected),'last intermediate state differs from completed run')
    return {'status':'PASS_RETAINED_V08_CONSISTENCY_ONLY','source':plan['source'],'plan':plan,
        'run_archive_sha256':RUN,'result_sha256':sha(files['result.json']),'environment_digest':ENV,
        'prior_evidence_id':plan['prior_local_evidence_id'],'registry_view':fresh['view'],
        'historical_proof_observations':fresh['proof_candidates'],
        'staged_sources':staged,'catalog_sha256':env['catalog_sha256'],'checker_git_blob':env['checker_git_blob'],
        'stage_git_blob':env['stage_git_blob'],'source_compiled_output_hashes_reported':sc['compiled_outputs'],
        'compiled_module_bytes_available':False,'raw_files_audited':len(files),
        'retained_local_checks':10,'witnesses':rederived,'summary':summary,
        **FLAGS,**COUNTS}


def audit(root=ROOT):
    root=Path(root); baseline=pinned(root/'baselines/v08.zip',V08); raw=pinned(root/'evidence/actual-v08-run.zip',RUN)
    with tempfile.TemporaryDirectory(prefix='lts-v09-audit-') as td:
        t=Path(td); p=extract_pinned_baseline(baseline,t/'v08'); v8=load_module(p/'reuse.py')
        v07,_=v8.extract_baselines(t,p)
        # No credentials or external network needed by this exact offline auditor.
        proc=subprocess.run([sys.executable,'-I','-B',str(v07/'actual_evidence.py')],cwd=v07,
            env={'PATH':'/usr/bin:/bin'},capture_output=True,timeout=120)
        require(proc.returncode==0,'independent registry replay failed: '+proc.stderr.decode('utf-8','replace')[-1000:])
        fresh=strict_json(proc.stdout); source=(v07/'evidence/A-H2.lean').read_bytes()
        result=audit_records(archive_files(raw,'proof-reuse-results-nkoondg_'),v8,fresh,source)
        observed=(v07/'evidence/github-observations.json').read_bytes()
        require(sha(observed)==fresh['observation_sha256'],'historical observation digest differs')
        obs=strict_json(observed)
        require(obs['repository']==REPO and obs['frozen_ref']==REF and obs['pr']==180935 and isinstance(obs['D_H2_note'],str),'historical target context differs')
        result['historical_d_h2_note']={'note':obs['D_H2_note'],'source_url':obs['comment_url'],'observed_at':obs['comment_created_at'],'current_status_established':False}
        return result


if __name__=='__main__':
    try:print(json.dumps(audit(),indent=2,sort_keys=True));sys.exit(0)
    except (ValueError,OSError,KeyError,TypeError,subprocess.SubprocessError,zipfile.BadZipFile) as e:
        print(json.dumps({'status':'BLOCKED','reason':str(e),**FLAGS,**COUNTS},indent=2));sys.exit(2)
