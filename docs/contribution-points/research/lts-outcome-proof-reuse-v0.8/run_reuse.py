#!/usr/bin/env python3
"""Disposable proof transfer; no repository writes, network, submissions or awards."""
import argparse, importlib, json, os, re, stat, subprocess, sys, tarfile, tempfile, zipfile
from pathlib import Path
from reuse import *

NEW_TESTS = 76
PACKAGE_FILES={'README.md','reuse.py','run_reuse.py','test_reuse.py','baselines/v07.zip'}


def verify_package(root=ROOT):
    seen=set()
    for line in (root/'SHA256SUMS.txt').read_text().splitlines():
        h,name=line.split('  ',1); need(name in PACKAGE_FILES and name not in seen and re.fullmatch(r'[a-f0-9]{64}',h),'invalid release checksum entry')
        p=root/name;need(p.is_file() and not p.is_symlink() and sha(p.read_bytes())==h,'release checksum differs: '+name);seen.add(name)
    need(seen==PACKAGE_FILES,'incomplete release manifest')


def write_json(path,value):
    p=path.with_suffix(path.suffix+'.tmp');p.write_text(json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n');p.replace(path)


def run_tests(output):
    p=subprocess.run([sys.executable,'-B','-m','unittest','-v','test_reuse.py'],cwd=ROOT,stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=180)
    (output/'v08-tests.log').write_bytes(p.stdout);log=p.stdout.decode('utf-8')
    need(p.returncode==0 and re.findall(r'^Ran (\d+) tests? in [0-9.]+s$',log,re.M)==[str(NEW_TESTS)] and re.search(r'^OK[ \t]*\n?\Z',log,re.M) is not None and not re.search(r'^FAILED|^OK \(',log,re.M),'V0.8 offline qualification failed')
    return NEW_TESTS


def audit_plan(v07,output):
    # The V0.7 auditor independently replays the pinned SQLite evidence. It is
    # stdlib-only; no cryptography dependency or signing key is needed on Mac.
    p=subprocess.run([sys.executable,'-B','actual_evidence.py'],cwd=v07,stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=120)
    (output/'actual-audit.stderr').write_bytes(p.stderr)
    need(p.returncode==0,'actual V0.7 evidence audit failed')
    audit=strict_json(p.stdout);raw=(v07/'evidence/A-H2.lean').read_bytes()
    plan=plan_from_audit(audit,raw);write_json(output/'actual-audit.json',audit);write_json(output/'plan.json',plan)
    return plan,raw


def compile_good(rc,timed,raw,oleans):
    # Compilation alone is insufficient: the separate source_guard is required.
    if type(rc) is not int or rc!=0 or timed is not False:return False
    try:
        return all(m['severity']!='error' for m in messages(raw)) and isinstance(oleans,dict) and SOURCE_MODULE+'.olean' in oleans and all(re.fullmatch(r'[0-9a-f]{64}',v) for v in oleans.values())
    except (ValueError,TypeError,KeyError,AttributeError,UnicodeError):return False


def module_outputs(directory):
    result={}
    for p in sorted(directory.glob(SOURCE_MODULE+'.olean*')):
        need(p.is_file() and not p.is_symlink() and p.stat().st_size>0,'unsafe or empty compiled original module')
        result[p.name]=sha(p.read_bytes())
    return result


def run_live(eq,cmd,repo,project,source,source_bytes,output,state,build_timeout,lean,lake,stage,manifest_hash,pins,plan):
    """Only called inside the inherited network-denied scratch sandbox."""
    eq.configure_libraries(project)
    eq.make_stage_repo(cmd,repo,source)
    stage_file=cmd.scratch/'oma_stage.lean';stage_file.write_bytes(stage)
    for b in ('A','B','C','D'):
        print('Staging',b,flush=True)
        rc,timed,_=cmd.logged([lean,'--run',stage_file,source,module(b),'--git'],project,output/f'stage-{b}.log',output/f'stage-{b}.stderr',120)
        eq.require(rc==0 and not timed,'official selective staging failed for '+b)
    staged=eq.verify_staged(cmd,repo,project);write_json(output/'staged-sources.json',staged)
    context=state['environment'];context.update(staged_sources_sha256=sha(wire(staged)),configured_lakefile_sha256=eq.digest_file(project/'lakefile.toml'))
    state['environment_digest']=sha(wire(context))
    print('Building four staged modules (existing local dependency cache)...',flush=True)
    rc,timed,seconds=cmd.logged([lake,'build',*[module(b) for b in ('A','B','C','D')]],project,output/'build.log',output/'build.stderr',build_timeout)
    state['build']={'exit_code':rc,'timed_out':timed,'seconds':seconds}
    eq.require(rc==0 and not timed,'staged module build failed or timed out')
    eq.require(staged==eq.verify_staged(cmd,repo,project),'staged sources changed during build')
    eq.require(eq.digest_file(project/'lake-manifest.json')==manifest_hash,'dependency manifest changed')
    # Compile the exact source into a private, uniquely named module. Do not
    # rename OMA.solution or otherwise rewrite the original Lean file.
    source_file=project/SOURCE_FILE;need(not source_file.exists(),'original source module collision')
    source_file.write_bytes(source_exact(source_bytes));(output/SOURCE_FILE).write_bytes(source_bytes)
    compiled_dir=project/'.lake/build/lib/lean';need(compiled_dir.is_dir(),'missing project Lean build directory')
    need(not module_outputs(compiled_dir),'compiled original module collision')
    for dep in pins:
        d=project/'.lake/packages'/dep/'.lake/build/lib/lean'
        need(not module_outputs(d),'original source module collides with dependency')
    out=output/'source-compile.jsonl';err=output/'source-compile.stderr'
    destination=(compiled_dir/(SOURCE_MODULE+'.olean')).relative_to(project)
    print('Compiling unchanged A.H2 proof...',flush=True)
    rc,timed,seconds=cmd.logged([lake,'env',str(lean),'--json','-o',destination,SOURCE_FILE],project,out,err,180)
    oleans=module_outputs(compiled_dir)
    raw=out.read_bytes() if out.stat().st_size<=MAX_LOG else b'\xff'
    compiled=compile_good(rc,timed,raw,oleans)
    state['source_compile']={'passed':compiled,'return_code':rc,'timed_out':timed,'seconds':seconds,'source_sha256':SOURCE_SHA,'compiled_outputs':oleans,'stdout_sha256':eq.digest_file(out),'stderr_sha256':eq.digest_file(err)}
    eq.require(compiled,'exact original proof did not compile into a private module')
    for case in CASES:
        body,meta=witness(case);name='LTSReuseWitness_'+case.id+'.lean';p=project/name
        need(not p.exists(),'witness file collision');p.write_bytes(body);(output/name).write_bytes(body)
        out=output/(case.id+'.jsonl');err=output/(case.id+'.stderr')
        rc,timed,seconds=cmd.logged([lake,'env',str(lean),'--json',name],project,out,err,90)
        raw=out.read_bytes() if out.stat().st_size<=MAX_LOG else b'\xff'
        record={'id':case.id,'expected':case.expected,'target':decl(case.branch,case.hyp),'return_code':rc,'timed_out':timed,'elapsed_seconds':seconds,'witness_sha256':sha(body),'stdout_sha256':eq.digest_file(out),'stderr_sha256':eq.digest_file(err),'environment_digest':state['environment_digest'],'plan_sha256':sha(wire(plan)),**classify(case,meta,name,rc,raw,timed)}
        need(p.read_bytes()==body,'witness bytes changed during check')
        need(source_exact(source_file.read_bytes())==source_bytes and module_outputs(compiled_dir)==oleans,'source or compiled module changed during check')
        state['witnesses'].append(record);print(case.id,record['status'],flush=True)
        write_json(output/'partial-result.json',state)
    # The source guard and target checks must all have passed. No failure can
    # be promoted by an earlier equality receipt, a reported verdict or a summary.
    state['summary']=summarize(state['witnesses'],compiled)
    eq.require(staged==eq.verify_staged(cmd,repo,project),'staged sources changed during witnesses')
    eq.require(eq.digest_file(project/'lake-manifest.json')==manifest_hash,'dependency manifest changed')
    eq.require(eq.digest_file(project/'lakefile.toml')==context['configured_lakefile_sha256'],'configured Lake project changed')
    eq.verify_packages(cmd,project/'.lake/packages',pins)
    return state['summary']['all_passed']


def main(argv=None):
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo',type=Path,help='existing open-math-agents checkout containing frozen Git objects')
    p.add_argument('--fc',type=Path,help='existing pinned formal-conjectures checkout/cache')
    p.add_argument('--lean-bin-dir',type=Path,help='direct installed pinned Lean/Lake binaries')
    p.add_argument('--output-dir',type=Path,default=ROOT,help='parent of new evidence directory')
    p.add_argument('--scratch-dir',type=Path,help='optional scratch parent with enough disk for private dependency copy')
    p.add_argument('--build-timeout',type=int,default=1200)
    p.add_argument('--offline',action='store_true',help='run new tests and actual registry re-audit only, no Lean')
    a=p.parse_args(argv);need(1<=a.build_timeout<=3600,'invalid build timeout')
    parent=a.output_dir.expanduser().resolve();need(parent.is_dir(),'output parent does not exist')
    repo=a.repo.expanduser().resolve() if a.repo else None
    if not a.offline:need(repo is not None and repo.is_dir(),'live qualification requires --repo')
    if repo:need(not parent.is_relative_to(repo),'output must be outside original repository')
    scratch_parent=a.scratch_dir.expanduser().resolve() if a.scratch_dir else Path(tempfile.gettempdir()).resolve()
    need(scratch_parent.is_dir() and (repo is None or not scratch_parent.is_relative_to(repo)),'scratch parent invalid or inside original repository')
    output=Path(tempfile.mkdtemp(prefix='proof-reuse-results-',dir=parent));print('Evidence directory:',output,flush=True)
    state={'status':'BLOCKED','repository':REPO,'frozen_ref':REF,'reason':None,'witnesses':[],'actual_awards':0,'actual_authenticated_checker_receipts':0,'production_verified_relationships':0,'local_execution_reported':False,'independent_kernel_execution':False,'current_target_state_established':False,**FLAGS};rc=2
    try:
        verify_package()
        with tempfile.TemporaryDirectory(prefix='lts-reuse-',dir=scratch_parent) as tmp:
            scratch=Path(tmp).resolve();v07,v051=extract_baselines(scratch)
            state['new_offline_tests']=run_tests(output)
            plan,raw=audit_plan(v07,output);state['actual_registry_reaudit']='PASS_ACTUAL_RETAINED_REGISTRY_REAUDIT';state['plan_sha256']=sha(wire(plan));state['source']=plan['source']
            sys.path.insert(0,str(v051));eq=importlib.import_module('run_equivalence')
            try:
                eq.verify_package();_,retained=eq.verify_baseline(scratch)
                if a.offline:
                    state['status']='PASS_OFFLINE_PROOF_REUSE_PREPARATION_ONLY';rc=0
                else:
                    eq.require(sys.platform=='darwin' and Path('/usr/bin/sandbox-exec').is_file(),'live qualification requires the existing macOS network-denied sandbox')
                    profile=scratch/'local.sb';profile.write_text(eq.sandbox_text(scratch))
                    cmd=eq.Commands(scratch,profile)
                    probe=output/'sandbox-write-probe.txt';probe.write_text('unchanged\n');cmd.capture(['/usr/bin/true'])
                    try:
                        cmd.capture(['/bin/sh','-c','printf modified > "$1"','sh',probe]);raise eq.Blocked('sandbox permitted external probe write')
                    except eq.Blocked as e:eq.require(str(e).startswith('command failed:') and probe.read_text()=='unchanged\n','sandbox external-write denial was not established')
                    state['sandbox_external_write_probe']='denied'
                    initial,stage,upstream,catalog_hash=eq.inspect_repo(cmd,repo,retained);state['repo_before']=initial
                    eq.require(upstream==UPSTREAM,'formal-conjectures pin differs from actual cohort')
                    eq.require(eq.frozen_blob(cmd,repo,SOURCE_PATH,SOURCE_BLOB)==raw,'exact source proof differs from frozen Git object')
                    fc=eq.select_fc(repo,a.fc);eq.require(fc is not None,'missing existing pinned formal-conjectures checkout')
                    eq.require(not scratch.is_relative_to(fc) and not output.is_relative_to(fc),'scratch/output inside dependency checkout')
                    fc_before=eq.git_snapshot(cmd,fc);state['fc_before']=fc_before
                    eq.require(fc_before['head']==upstream,'formal-conjectures HEAD differs from pin')
                    toolchain=cmd.git(fc,'cat-file','blob',upstream+':lean-toolchain').decode().strip()
                    bindir,version=eq.select_bin(toolchain,a.lean_bin_dir);cmd=eq.Commands(scratch,profile,bindir);lean=bindir/'lean';lake=bindir/'lake'
                    lean_version=cmd.capture([lean,'--version']).decode().strip()
                    eq.require(re.search(r'\bversion '+re.escape(version.removeprefix('v'))+r'(?=[,\s)]|$)',lean_version),'installed Lean version differs from pin')
                    project=scratch/'fc';pins,manifest_hash=eq.prepare_fc(cmd,fc,upstream,project)
                    state['environment']={'protocol':'lts.local-proof-reuse.v0.8','frozen_ref':REF,'formal_conjectures_ref':upstream,'catalog_sha256':catalog_hash,'lean_toolchain':toolchain,'lean_version':lean_version,'lean_binary_sha256':eq.digest_file(lean),'lake_binary_sha256':eq.digest_file(lake),'manifest_sha256':manifest_hash,'dependency_revisions':pins,'stage_git_blob':eq.STAGE_OID,'checker_git_blob':eq.CHECK_OID,'local_trusted_dependency_cache_assumed':True,'source_sha256':SOURCE_SHA,'plan_sha256':state['plan_sha256']}
                    try:
                        passed=run_live(eq,cmd,repo,project,scratch/'source',raw,output,state,a.build_timeout,lean,lake,stage,manifest_hash,pins,plan)
                    finally:
                        state['fc_after']=eq.git_snapshot(cmd,fc);state['repo_after']=eq.git_snapshot(cmd,repo)
                        eq.require(state['fc_after']==fc_before and state['repo_after']==initial,'original checkout changed')
                    state['local_execution_reported']=True
                    if passed:state['status']='PASS_LOCAL_NONPOSTING_PROOF_REUSE';rc=0
                    else:state['status']='FAIL_LOCAL_PROOF_REUSE';rc=1
            except eq.Blocked as e:raise ValueError(str(e)) from e
    except (ValueError,OSError,KeyError,TypeError,subprocess.SubprocessError,tarfile.TarError,zipfile.BadZipFile) as e:
        state['status']='BLOCKED';state['reason']=str(e);rc=2
    finally:
        write_json(output/'result.json',state)
        print(json.dumps({k:v for k,v in state.items() if k not in ('environment','witnesses','source')},indent=2),flush=True)
    return rc

if __name__=='__main__':
    try:sys.exit(main())
    except (ValueError,OSError) as e:print('BLOCKED:',e,file=sys.stderr);sys.exit(2)
