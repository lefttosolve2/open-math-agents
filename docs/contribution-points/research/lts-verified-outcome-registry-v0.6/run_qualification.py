#!/usr/bin/env python3
"""Run the complete offline V0.6 suite, without Lean, a checkout, or network access."""
import hashlib,json,re,stat,subprocess,sys,tempfile,zipfile
from pathlib import Path
from frozen import ROOT,verify_pins,require,sha,V04
from bundle_audit import FIXED_NONPOSTING

def verify_manifest():
    seen=set()
    for line in (ROOT/'SHA256SUMS.txt').read_text().splitlines():
        digest,name=line.split('  ',1);p=Path(name)
        require(not p.is_absolute() and '..' not in p.parts and name not in seen,'unsafe checksum member')
        f=ROOT/p;require(f.is_file() and not f.is_symlink() and sha(f.read_bytes())==digest,'checksum differs: '+name);seen.add(name)
    require({'run_qualification.py','run_registry.py','registry.py','bundle_audit.py','frozen.py','test_registry.py','examples/reported-audit.json'}<=seen,'incomplete manifest')

def extract(path,dest,root):
    with zipfile.ZipFile(path) as z:
        names=z.namelist();require(len(names)==len(set(names)),'duplicate archive member')
        for f in z.infolist():
            p=Path(f.filename);require(not p.is_absolute() and p.parts[0]==root and '..' not in p.parts and not stat.S_ISLNK(f.external_attr>>16),'unsafe baseline archive')
        z.extractall(dest)
    return dest/root

def run():
    verify_manifest();verify_pins()
    with tempfile.TemporaryDirectory(prefix='lts-registry-tests-') as tmp:
        tmp=Path(tmp);v051=extract(ROOT/'baselines/v051.zip',tmp,'lts-outcome-equivalence-v0.5.1')
        require(sha((v051/'v04-baseline.zip').read_bytes())==V04,'embedded V0.4 archive differs')
        v04=extract(v051/'v04-baseline.zip',tmp,'lts-valuation-rulebook-v0.4')
        phases=[('v04',v04,'test_outcome_index.py',56),('v051',v051,'test_equivalence.py',77),('v06',ROOT,'test_registry.py',61)]
        counts={}
        for label,where,file,count in phases:
            r=subprocess.run([sys.executable,'-B','-m','unittest','-v',file],cwd=where,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=120)
            log=r.stdout.decode(errors='replace');print(log,end='',flush=True)
            require(r.returncode==0 and re.findall(r'^Ran (\d+) tests? in [0-9.]+s$',log,re.M)==[str(count)] and re.search(r'^OK[ \t]*\n?\Z',log,re.M) and not re.search(r'^FAILED|^OK \(',log,re.M),'test failure or count differs: '+label)
            counts[label]=count
    return {'status':'PASS_OFFLINE_NONPOSTING_OUTCOME_REGISTRY','offline_tests':counts,'total_offline_tests':sum(counts.values()),**FIXED_NONPOSTING}

if __name__=='__main__':
    try:out=run();rc=0
    except (ValueError,OSError,KeyError,TypeError,subprocess.SubprocessError,zipfile.BadZipFile) as e:
        out={'status':'FAIL_OR_BLOCKED_OFFLINE_REGISTRY','reason':str(e),**FIXED_NONPOSTING};rc=1
    print(json.dumps(out,indent=2,sort_keys=True));sys.exit(rc)
