#!/usr/bin/env python3
"""Disposable, local-only proposition conversion qualification. Python 3.12+.
No network downloads, commits, PRs, production calls, points or scoring changes.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import stat
import subprocess
import sys
import tarfile
import tempfile
import time
import zipfile

from equivalence import (REF, REPO, STAGE_OID, CHECK_OID, BRANCHES, SOURCES, HEX40,
                         cases, module, witness, classify, summarize, need, sha,
                         git_blob, wire, verify_baseline_plan, MAX_LOG)

ROOT=Path(__file__).resolve().parent
BASELINE_HASH='1038a0cfceacabce50b99f203952a86d2ea61174c0a578c1e3e334a238cb2e17'
BASELINE_NAME='lts-valuation-rulebook-v0.4'
OLD_TESTS=56
NEW_TESTS=77


class Blocked(RuntimeError):
    pass


def require(ok, message):
    if not ok: raise Blocked(message)


def digest_file(path):
    with Path(path).open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()


def verify_package(root=ROOT):
    expected={'README.md','equivalence.py','run_equivalence.py','test_equivalence.py','v04-baseline.zip','offline-tests.log'}
    listed=set()
    for line in (root/'SHA256SUMS.txt').read_text().splitlines():
        parts=line.split('  ',1)
        require(len(parts)==2 and re.fullmatch(r'[0-9a-f]{64}',parts[0]),'invalid V0.5.1 checksum manifest')
        h,name=parts
        require(name in expected and name not in listed,'unexpected V0.5.1 checksum member')
        p=root/name
        require(p.is_file() and not p.is_symlink() and digest_file(p)==h,'V0.5.1 package file differs: '+name)
        listed.add(name)
    require(listed==expected,'incomplete V0.5.1 checksum manifest')


def verify_baseline(destination):
    archive=ROOT/'v04-baseline.zip'
    require(digest_file(archive)==BASELINE_HASH,'V0.4 baseline archive differs')
    with zipfile.ZipFile(archive) as z:
        names=z.namelist()
        require(len(names)==len(set(names)), 'duplicate baseline ZIP member')
        for item in z.infolist():
            p=Path(item.filename)
            require(not p.is_absolute() and p.parts[0]==BASELINE_NAME and '..' not in p.parts
                    and not stat.S_ISLNK(item.external_attr>>16),'unsafe baseline ZIP member')
        z.extractall(destination)
    p=destination/BASELINE_NAME
    listed=set()
    for line in (p/'SHA256SUMS.txt').read_text().splitlines():
        h,name=line.split('  ',1); rel=Path(name)
        require(not rel.is_absolute() and '..' not in rel.parts and name not in listed,'invalid baseline checksum manifest')
        listed.add(name)
        require(digest_file(p/rel)==h,'baseline checksum differs: '+name)
    files={x.relative_to(p).as_posix() for x in p.rglob('*') if x.is_file()}
    require(files==listed|{'SHA256SUMS.txt'},'unexpected baseline file census')
    return p,verify_baseline_plan(p)


def strict_unittest_count(output,rc,expected):
    counts=re.findall(r'^Ran (\d+) tests? in [0-9.]+s$',output,re.M)
    return (rc==0 and counts==[str(expected)] and re.search(r'^OK[ \t]*\n?\Z',output,re.M) is not None
            and re.search(r'^FAILED|^OK \(',output,re.M) is None)


def env_for(scratch,bin_dir=None):
    path=[str(bin_dir)] if bin_dir else []
    path += ['/opt/homebrew/bin','/usr/local/bin','/usr/bin','/bin','/usr/sbin','/sbin']
    return {'PATH':':'.join(path),'HOME':str(scratch/'home'),'TMPDIR':str(scratch/'tmp'),
            'LC_ALL':'C','LANG':'C','GIT_CONFIG_NOSYSTEM':'1','GIT_CONFIG_GLOBAL':'/dev/null',
            'GIT_OPTIONAL_LOCKS':'0','GIT_TERMINAL_PROMPT':'0','GIT_NO_LAZY_FETCH':'1',
            'GIT_ALLOW_PROTOCOL':'file','PYTHONDONTWRITEBYTECODE':'1'}


def sandbox_text(scratch):
    # All real Lean/Lake/Git subprocesses are constrained to scratch writes,
    # with no network. This is a local rehearsal, not a production sandbox.
    p=json.dumps(str(scratch.resolve()),ensure_ascii=False)
    return '(version 1)\n(allow default)\n(deny network*)\n(deny file-write*)\n(allow file-write* (subpath '+p+') (literal "/dev/null"))\n'


class Commands:
    def __init__(self,scratch,profile=None,bin_dir=None):
        self.scratch=scratch; self.profile=profile; self.env=env_for(scratch,bin_dir)
        (scratch/'home').mkdir(exist_ok=True); (scratch/'tmp').mkdir(exist_ok=True)
    def command(self,args):
        return (['/usr/bin/sandbox-exec','-f',str(self.profile)] if self.profile else [])+list(map(str,args))
    def capture(self,args,cwd=None,timeout=60):
        try:
            r=subprocess.run(self.command(args),cwd=cwd,env=self.env,stdin=subprocess.DEVNULL,
                             capture_output=True,timeout=timeout,check=False)
        except (OSError,subprocess.TimeoutExpired) as e:
            raise Blocked(f'preflight command unavailable: {args[0]} ({e})') from e
        if r.returncode!=0:
            raise Blocked(f'command failed: {args[0]} {args[1] if len(args)>1 else ""}: '
                          +r.stderr.decode(errors='replace')[-1000:])
        return r.stdout
    def git(self,root,*args,timeout=60):
        return self.capture(['git','-C',root,*args],timeout=timeout)
    def logged(self,args,cwd,out,err,timeout):
        start=time.monotonic()
        with tempfile.TemporaryDirectory(prefix='logs-',dir=self.scratch) as logdir:
            scratch_out=Path(logdir)/'stdout';scratch_err=Path(logdir)/'stderr'
            try:
                with scratch_out.open('wb') as stdout,scratch_err.open('wb') as stderr:
                    p=subprocess.Popen(self.command(args),cwd=cwd,env=self.env,stdin=subprocess.DEVNULL,
                                       stdout=stdout,stderr=stderr,start_new_session=True)
                    timed=False
                    try:
                        rc=p.wait(timeout=timeout)
                    except subprocess.TimeoutExpired:
                        timed=True
                        try: os.killpg(p.pid,signal.SIGKILL)
                        except ProcessLookupError: pass
                        rc=p.wait()
                    except BaseException:
                        try: os.killpg(p.pid,signal.SIGKILL)
                        except ProcessLookupError: pass
                        p.wait(); raise
            finally:
                for src,dst in [(scratch_out,out),(scratch_err,err)]:
                    if src.is_file():shutil.copyfile(src,dst)
        return rc,timed,round(time.monotonic()-start,6)


def git_snapshot(cmd,repo):
    return {'head':cmd.git(repo,'rev-parse','--verify','HEAD^{commit}').decode().strip(),
            'tracked_status':cmd.git(repo,'status','--porcelain','--untracked-files=no',timeout=120).decode()}


def frozen_blob(cmd,repo,path,expected=None):
    data=cmd.git(repo,'cat-file','blob',f'{REF}:{path}',timeout=120)
    oid=cmd.git(repo,'rev-parse','--verify',f'{REF}:{path}').decode().strip()
    require(HEX40.fullmatch(oid) and git_blob(data)==oid and (expected is None or oid==expected),
            'frozen Git object mismatch: '+path)
    return data


def inspect_repo(cmd,repo,retained):
    require(cmd.git(repo,'rev-parse','--verify',REF+'^{commit}').decode().strip()==REF,
            'frozen repository commit missing')
    initial=git_snapshot(cmd,repo)
    for path,oid in SOURCES.items():
        require(sha(frozen_blob(cmd,repo,path,oid))==retained[path],'retained bytes differ: '+path)
    stage=frozen_blob(cmd,repo,'tools/oma_stage.lean',STAGE_OID)
    frozen_blob(cmd,repo,'tools/check.sh',CHECK_OID)
    catalog=frozen_blob(cmd,repo,'data/catalog.json')
    upstream=json.loads(catalog)['meta']['upstreamCommit']
    require(isinstance(upstream,str) and HEX40.fullmatch(upstream),'unexpected upstream commit pin')
    return initial,stage,upstream,sha(catalog)


def select_fc(repo,explicit=None):
    if explicit: return Path(explicit).expanduser().resolve()
    paths=[]
    if os.environ.get('OMA_FC'): paths.append(Path(os.environ['OMA_FC']).expanduser())
    paths.extend([repo/'.oma/formal-conjectures',repo.parent/'formal-conjectures'])
    for p in paths:
        if p.is_dir(): return p.resolve()
    return None


def safe_toolchain_name(toolchain):
    # Elan's standard directory spelling for a fully pinned Lean release.
    m=re.fullmatch(r'leanprover/lean4:(v4\.[0-9]+\.[0-9]+(?:-[A-Za-z0-9.]+)?)',toolchain)
    require(m is not None,'unsupported or unpinned Lean toolchain: '+toolchain)
    return 'leanprover--lean4---'+m[1],m[1]


def select_bin(toolchain,explicit=None):
    name,version=safe_toolchain_name(toolchain)
    if explicit: p=Path(explicit).expanduser().resolve()
    else: p=(Path(os.environ.get('ELAN_HOME',str(Path.home()/'.elan')))/'toolchains'/name/'bin').resolve()
    require(all((p/x).is_file() and os.access(p/x,os.X_OK) for x in ('lean','lake')),
            f'Pinned Lean/Lake executables not found: {p}. Install {toolchain} separately or supply --lean-bin-dir.')
    return p,version


def manifest_packages(raw):
    obj=json.loads(raw); require(isinstance(obj,dict),'invalid Lake manifest');pkgs=obj.get('packages'); directory=obj.get('packagesDir','.lake/packages')
    require(directory=='.lake/packages' and isinstance(pkgs,list) and 1<=len(pkgs)<=100,
            'unsupported Lake dependency layout')
    result={}
    for x in pkgs:
        require(isinstance(x,dict),'invalid Lake dependency record')
        name=x.get('name'); rev=x.get('rev')
        require(x.get('type')=='git' and isinstance(name,str) and re.fullmatch(r'[A-Za-z0-9_-]+',name)
                and name not in result and isinstance(rev,str) and HEX40.fullmatch(rev),
                'unsupported/unpinned Lake dependency')
        result[name]=rev
    return result


def verify_packages(cmd,packages,pins):
    require(packages.is_dir(),'missing existing Lake dependency cache; prepare the pinned project separately')
    for name,rev in sorted(pins.items()):
        path=packages/name
        require(path.is_dir() and not path.is_symlink() and (path/'.git').is_dir() and not (path/'.git').is_symlink(),
                'dependency is not a self-contained Git checkout: '+name)
        require(cmd.git(path,'rev-parse','--verify','HEAD^{commit}').decode().strip()==rev,
                'wrong dependency revision: '+name)
        require(not cmd.git(path,'status','--porcelain','--untracked-files=all',timeout=120),
                'dependency contains dirty or untracked nonignored files: '+name)
    return dict(sorted(pins.items()))


def verify_symlinks(root):
    root=root.resolve()
    for folder,dirs,files in os.walk(root,followlinks=False):
        for name in dirs+files:
            p=Path(folder)/name
            if p.is_symlink():
                require(p.resolve().is_relative_to(root),'external symlink in dependency copy: '+str(p.relative_to(root)))


def prepare_fc(cmd,fc,upstream,project):
    require(fc.is_dir(),'formal-conjectures checkout missing')
    have=cmd.git(fc,'rev-parse','--verify','HEAD^{commit}').decode().strip()
    require(have==upstream,f'formal-conjectures at {have}, expected {upstream}')
    original_manifest=cmd.git(fc,'cat-file','blob',upstream+':lake-manifest.json')
    pins=manifest_packages(original_manifest)
    verify_packages(cmd,fc/'.lake/packages',pins)
    project.mkdir(); archive=project.parent/'fc.tar'
    # Archive only tracked upstream bytes, never the existing altered lakefile or OMA builds.
    cmd.capture(['git','-C',fc,'archive','--format=tar','-o',archive,upstream],timeout=180)
    with tarfile.open(archive) as tar: tar.extractall(project,filter='data')
    archive.unlink()
    make_stage_repo(cmd,fc,project,upstream)
    require(not cmd.git(project,'status','--porcelain','--untracked-files=all',timeout=120),'upstream archive does not match frozen tracked files')
    require((project/'lake-manifest.json').read_bytes()==original_manifest,'upstream manifest differs')
    require(not any((project/x).exists() for x in ('OMAReductions','OMAStatements','.lake')),
            'unexpected project library/cache collision')
    (project/'.lake/packages').mkdir(parents=True)
    # APFS clone-copy is attempted for installed dependencies; fallback to ordinary
    # independent copy. No symlinks to live workspaces, no shared writable cache.
    for name in sorted(pins):
        source=fc/'.lake/packages'/name; dest=project/'.lake/packages'/name
        try:
            cmd.capture(['/bin/cp','-cR',source,dest],timeout=900)
        except Blocked:
            if dest.exists(): shutil.rmtree(dest)
            shutil.copytree(source,dest,symlinks=True)
    verify_symlinks(project/'.lake/packages')
    verify_packages(cmd,project/'.lake/packages',pins)
    return pins,sha(original_manifest)


def frozen_tree(cmd,repo,directory):
    raw=cmd.git(repo,'ls-tree','-z',REF+':'+directory,timeout=120)
    entries={}
    prefix='R_' if directory=='reductions' else 'S_'
    for row in raw.split(b'\0'):
        if not row: continue
        meta,name=row.split(b'\t',1); mode,kind,oid=meta.decode('ascii').split(' ')
        filename=name.decode('utf-8')
        if not filename.endswith('.lean') or filename.startswith('.'):continue
        key=prefix+re.sub(r'[^A-Za-z0-9]','_',filename[:-5])+'.lean'
        entries.setdefault(key,[]).append((directory+'/'+filename,oid,mode,kind))
    return entries


def make_stage_repo(cmd,repo,destination,ref=REF):
    destination.mkdir(exist_ok=True)
    require(not (destination/'.git').exists(),'disposable Git directory already exists')
    cmd.capture(['git','init','--template=',destination])
    obj=Path(cmd.git(repo,'rev-parse','--path-format=absolute','--git-path','objects').decode().strip()).resolve()
    require(obj.is_dir() and '\n' not in str(obj),'cannot locate local frozen Git object database')
    info=destination/'.git/objects/info';info.mkdir(parents=True,exist_ok=True)
    (info/'alternates').write_text(str(obj)+'\n')
    cmd.git(destination,'update-ref','--no-deref','HEAD',ref)
    cmd.git(destination,'read-tree',ref,timeout=180)
    require(cmd.git(destination,'rev-parse','HEAD').decode().strip()==ref,'disposable source ref differs')


def configure_libraries(project):
    path=project/'lakefile.toml';text=path.read_text()
    for name in ('OMAReductions','OMAStatements'):
        require(f'name = "{name}"' not in text,'existing conflicting library configuration')
        (project/name).mkdir()
        # Exactly the existing frozen checker library options.
        text += f'\n[[lean_lib]]\nname = "{name}"\nglobs = ["{name}.+"]\nleanOptions = {{ autoImplicit = true, relaxedAutoImplicit = true }}\n'
    path.write_text(text)


def verify_staged(cmd,repo,project):
    manifest=[]
    for lib,directory in [('OMAReductions','reductions'),('OMAStatements','statements')]:
        tree=frozen_tree(cmd,repo,directory)
        for p in sorted((project/lib).iterdir()):
            require(p.is_file() and not p.is_symlink() and p.suffix=='.lean','unexpected staged entry')
            candidates=tree.get(p.name,[])
            require(len(candidates)==1,'ambiguous or missing frozen module: '+p.name)
            path,oid,mode,kind=candidates[0]
            require(mode in ('100644','100755') and kind=='blob' and git_blob(p.read_bytes())==oid,
                    'staged source differs: '+p.name)
            manifest.append({'module':lib+'.'+p.stem,'path':path,'git_blob':oid,'sha256':digest_file(p)})
    by_mod={m['module']:m for m in manifest}
    require(all('OMAReductions.'+module(b) in by_mod for b in BRANCHES),'missing comparison module')
    require(len(manifest)<=512,'import closure exceeded local rehearsal bound')
    return manifest


def write_json(path,value):
    tmp=path.with_suffix(path.suffix+'.tmp'); tmp.write_text(json.dumps(value,indent=2,sort_keys=True)+'\n'); tmp.replace(path)


def run_tests(scratch,baseline,output):
    results={}
    for label,where,file,count in [('v04',baseline,'test_outcome_index.py',OLD_TESTS),('v051',ROOT,'test_equivalence.py',NEW_TESTS)]:
        r=subprocess.run([sys.executable,'-B','-m','unittest','-v',file],cwd=where,stdin=subprocess.DEVNULL,
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=120)
        (output/(label+'-tests.log')).write_bytes(r.stdout)
        require(strict_unittest_count(r.stdout.decode(errors='replace'),r.returncode,count),label+' test count/exit mismatch')
        results[label]=count
    return results


def main(argv=None):
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo',type=Path,required=True,help='local open-math-agents checkout')
    p.add_argument('--fc',type=Path,help='existing trusted pinned formal-conjectures checkout/cache')
    p.add_argument('--lean-bin-dir',type=Path,help='direct installed pinned Lean/Lake binaries (not Elan shims)')
    p.add_argument('--preflight',action='store_true',help='check baseline and local pins only; no Lean execution')
    p.add_argument('--scratch-dir',type=Path,help='optional scratch parent with enough disk for private dependency copy')
    p.add_argument('--output-dir',type=Path,default=ROOT,help='parent of new evidence directory')
    p.add_argument('--build-timeout',type=int,default=1200)
    a=p.parse_args(argv);require(1<=a.build_timeout<=3600,'invalid build timeout')
    repo=a.repo.expanduser().resolve(); parent=a.output_dir.expanduser().resolve()
    require(repo.is_dir() and parent.is_dir(),'repository and output parent must exist')
    require(not parent.is_relative_to(repo),'output must be outside original repository')
    scratch_parent=a.scratch_dir.expanduser().resolve() if a.scratch_dir else Path(tempfile.gettempdir()).resolve()
    require(scratch_parent.is_dir() and not scratch_parent.is_relative_to(repo),'scratch parent must be outside original repository')
    output=Path(tempfile.mkdtemp(prefix='equivalence-results-',dir=parent)); print('Evidence directory:',output,flush=True)
    state={'repository':REPO,'frozen_ref':REF,'overall':'BLOCKED','earned':False,'issuance_enabled':False,
           'production_equivalence_certified':False,'distinct_value_established':False,'amount_minor':None,
           'comparisons':[],'reason':None}
    rc=2
    try:
        verify_package()
        with tempfile.TemporaryDirectory(prefix='lts-eq-',dir=scratch_parent) as tmp:
            scratch=Path(tmp).resolve(); baseline,retained=verify_baseline(scratch)
            state['offline_tests']=run_tests(scratch,baseline,output)
            profile=None
            if sys.platform=='darwin':
                require(Path('/usr/bin/sandbox-exec').is_file(),'macOS sandbox-exec unavailable')
                profile=scratch/'local.sb';profile.write_text(sandbox_text(scratch))
            else:
                require(a.preflight,'Live qualification requires the macOS network-denied sandbox; Linux preflight only')
            cmd=Commands(scratch,profile)
            if profile:
                probe=output/'sandbox-write-probe.txt';probe.write_text('unchanged\n')
                cmd.capture(['/usr/bin/true'])
                try:
                    cmd.capture(['/bin/sh','-c','printf modified > "$1"','sh',probe])
                    raise Blocked('sandbox permitted external probe write')
                except Blocked as e:
                    require(str(e).startswith('command failed:') and probe.read_text()=='unchanged\n',
                            'sandbox external-write denial was not established')
                state['sandbox_external_write_probe']='denied'
            initial,stage,upstream,catalog_hash=inspect_repo(cmd,repo,retained)
            state.update(repo_before=initial,source_blobs_verified=len(retained),catalog_sha256=catalog_hash,
                         formal_conjectures_required=upstream,stage_git_blob=STAGE_OID,checker_git_blob=CHECK_OID)
            fc=select_fc(repo,a.fc)
            print('Required formal-conjectures commit:',upstream,flush=True)
            if a.preflight:
                state['formal_conjectures_path']=str(fc) if fc else None
                if fc:
                    state['formal_conjectures_head']=cmd.git(fc,'rev-parse','--verify','HEAD^{commit}').decode().strip()
                    if state['formal_conjectures_head']==upstream:
                        state['lean_toolchain']=cmd.git(fc,'cat-file','blob',upstream+':lean-toolchain').decode().strip()
                state['overall']='PASS_PREFLIGHT_ONLY';rc=0
            else:
                require(fc is not None,'no existing formal-conjectures checkout found; see README setup instructions')
                require(not scratch.is_relative_to(fc) and not output.is_relative_to(fc),'scratch/output inside dependency checkout')
                fc_before=git_snapshot(cmd,fc);state['fc_before']=fc_before
                require(fc_before['head']==upstream,'formal-conjectures HEAD is not the pinned upstream commit')
                toolchain=cmd.git(fc,'cat-file','blob',upstream+':lean-toolchain').decode().strip()
                bindir,version=select_bin(toolchain,a.lean_bin_dir)
                cmd=Commands(scratch,profile,bindir)
                lean=bindir/'lean';lake=bindir/'lake'
                lean_version=cmd.capture([lean,'--version']).decode().strip()
                require(re.search(r'\bversion '+re.escape(version.removeprefix('v'))+r'(?=[,\s)]|$)',lean_version),
                        'installed Lean version differs from pinned release')
                project=scratch/'fc';pins,manifest_hash=prepare_fc(cmd,fc,upstream,project)
                configure_libraries(project)
                source=scratch/'source';make_stage_repo(cmd,repo,source)
                stage_file=scratch/'oma_stage.lean';stage_file.write_bytes(stage)
                print('Preparing exact frozen import closure...',flush=True)
                for b in BRANCHES:
                    mod='OMAReductions.'+module(b)
                    ret,timed,_=cmd.logged([lean,'--run',stage_file,source,mod,'--git'],project,
                        output/f'stage-{b}.log',output/f'stage-{b}.stderr',120)
                    require(ret==0 and not timed,'official selective staging failed for '+b+' (no full-copy fallback)')
                staged=verify_staged(cmd,repo,project);write_json(output/'staged-sources.json',staged)
                context={'frozen_ref':REF,'formal_conjectures_ref':upstream,'lean_toolchain':toolchain,
                         'lean_version':lean_version,'lean_binary_sha256':digest_file(lean),'lake_binary_sha256':digest_file(lake),
                         'manifest_sha256':manifest_hash,'dependency_revisions':pins,'staged_sources_sha256':sha(wire(staged)),
                         'configured_lakefile_sha256':digest_file(project/'lakefile.toml'),'stage_git_blob':STAGE_OID,
                         'checker_git_blob':CHECK_OID,'local_trusted_dependency_cache_assumed':True,
                         'protocol':'lts.local-definitional-conversion.v0.5.1'}
                state['environment']=context; state['environment_digest']=sha(wire(context))
                print('Building four staged modules (existing local dependency cache)...',flush=True)
                ret,timed,seconds=cmd.logged([lake,'build',*['OMAReductions.'+module(b) for b in BRANCHES]],project,
                    output/'build.log',output/'build.stderr',a.build_timeout)
                state['build']={'exit_code':ret,'timed_out':timed,'seconds':seconds}
                require(ret==0 and not timed,'staged module build failed or timed out')
                require(staged==verify_staged(cmd,repo,project),'staged sources changed during build')
                require(digest_file(project/'lake-manifest.json')==manifest_hash,'Lake dependency manifest changed')
                for case in cases():
                    body,meta=witness(case);name='LTSWitness_'+case.id+'.lean';path=project/name;path.write_text(body)
                    (output/name).write_text(body)
                    out=output/(case.id+'.jsonl');err=output/(case.id+'.stderr')
                    ret,timed,seconds=cmd.logged([lake,'env',str(lean),'--json',name],project,out,err,90)
                    raw=out.read_bytes() if out.stat().st_size<=MAX_LOG else b''
                    record={'id':case.id,'group':case.group,'left':case.left,'right':case.right,'expected':case.expected,
                            'return_code':ret,'elapsed_seconds':seconds,'witness_sha256':sha(body.encode()),
                            'stdout_sha256':digest_file(out),'stderr_sha256':digest_file(err),
                            'environment_digest':state['environment_digest'],**classify(case,meta,name,ret,raw,timed_out=timed)}
                    state['comparisons'].append(record)
                    print(case.id,record['status'],flush=True)
                    write_json(output/'partial-result.json',state)
                state['summary']=summarize(state['comparisons'])
                require(staged==verify_staged(cmd,repo,project),'staged source changed during witnesses')
                require(digest_file(project/'lake-manifest.json')==manifest_hash,'dependency manifest changed')
                require(digest_file(project/'lakefile.toml')==context['configured_lakefile_sha256'],'configured Lake project changed')
                verify_packages(cmd,project/'.lake/packages',pins)
                state['fc_after']=git_snapshot(cmd,fc)
                require(state['fc_after']==fc_before,'original formal-conjectures checkout changed')
                if state['summary']['all_passed']:
                    state['overall']='PASS_LOCAL_OUTCOME_EQUIVALENCE_REHEARSAL';rc=0
                else:
                    state['overall']='FAIL_LOCAL_OUTCOME_EQUIVALENCE_REHEARSAL';rc=1
            state['repo_after']=git_snapshot(cmd,repo)
            require(state['repo_after']==initial,'original repository checkout changed')
    except (Blocked,ValueError,KeyError,OSError,subprocess.SubprocessError,tarfile.TarError,zipfile.BadZipFile) as e:
        state['overall']='BLOCKED';state['reason']=str(e);rc=2
    finally:
        write_json(output/'result.json',state)
        print(json.dumps({k:v for k,v in state.items() if k not in ('comparisons','environment')},indent=2),flush=True)
    return rc

if __name__=='__main__':
    try: sys.exit(main())
    except Blocked as e: print('BLOCKED:',e,file=sys.stderr);sys.exit(2)
