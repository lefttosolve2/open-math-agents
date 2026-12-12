"""V0.9 owner package *transport* preflight, not semantic admission.
Requires independently enrolled/pinned external trust and a pinned manifest.
No production keys are included, no scoring/writer, and no direct store access.
Even a fully validated package remains pending source-semantic qualification.
"""
from pathlib import Path
from hashlib import sha256
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey
from cryptography.exceptions import InvalidSignature
import json,re,argparse,stat
from public_adapter import ROLES,FLAGS,require,ts,path_for,OPEN,CLOSE
ROOT=Path(__file__).resolve().parent
PROTOCOL='lts-historical-pilot-transport-v09'; REPO='lefttosolve2/open-math-agents'; PILOT='pr-180935-three-h2'
PRIMARY=sorted(path_for(s) for s in ('R2.H1.R1.H1.R2.H1.R1.H1.R3.H2','R2.H1.R1.H1.R3.H2.R2.H3.R3.H2','R2.H1.R1.H2.R1.H2.R2.H3.R3.H2'))
# Required native evidence families, not assertions that production has these exact tables.
KINDS={
 'registry':('opening_frontier','accepted_history','benefit_scope_and_coverage'),
 'ingress':('opening_inflight','submission_history','priority_and_competitors'),
 'checker':('checked_artifacts_and_receipts','landing_and_revision_history'),
 'preservation':('comparable_measurements','declarations_and_consumers','preservation_and_benefit_evidence'),
 'ownership':('beneficiary_and_share_history',),
 'credit_inventory':('opening_obligations','expected_obligation_lifecycle'),
 'pg':('opening_credit_state','credit_lifecycle'),
 'kv':('opening_credit_state','credit_lifecycle'),
 'policy':('historical_policy_versions','candidate_rate_status'),
}
# Explicitly reject the publicly known V0.8 fixture keys. No real trust roots shipped.
FORBIDDEN_FIXTURE_KEYS=set('782d9741d12b617e3cd747fcd25ea7234d3197b743e33f46cad7cf2a0c32f750 210c30586918e7d1c84d4b14b8634877382652424c2ebc21668d7381ba79fcfb 9a334dca9b079be3d383ad971baec10020a8f42b6e4ffc82fcadac9d089ac2b4 d4817cf244e5b9576b468674d8e8957c15ab605ec22ed94afb7887f8377bd0d2 81141f1b0d8f7ce4a0de193d6378767bd82f6608590d1b276ebff033e3bea90e 2efb95667f5bb7ada137560db72206d0302b824bf35981324864cd8d4169a06b 304e7af941ab744e41afb1a7e5f322e63baf7d9b0edd72e198de1f29dc1326d3 03412abdeded7c4e92c05cdcf03ed6ea7069756f5f324cb359f1a9936090f617 a5160e10a949f65a236d7081a7bb24d2a886fcb35a2263166f11e3f55b237c58 f7aa6f0382e7e5908de36d841232298d85421e5a356c3804e4a61072c08f9385'.split())
MAX_JSON=1_000_000; MAX_OBJECT=8_000_000; MAX_TOTAL=40_000_000; MAX_OBJECTS=100

def keys(x,names):require(type(x) is dict and set(x)==set(names.split()),'unexpected/missing fields')
def dig(b):return sha256(b).hexdigest()
def hexstr(s,n=64):require(type(s) is str and re.fullmatch('[a-f0-9]{'+str(n)+'}',s),'invalid hex');return s
def ident(s):require(type(s) is str and re.fullmatch('[A-Za-z0-9][A-Za-z0-9_.:/-]{0,199}',s),'invalid identifier');return s
def canon(x):return json.dumps(x,ensure_ascii=False,sort_keys=True,separators=(',',':'),allow_nan=False).encode('utf-8')
def parse(b):
    require(type(b) is bytes and len(b)<=MAX_JSON,'JSON size limit')
    def pairs(xs):
        d={}
        for k,v in xs:require(k not in d,'duplicate JSON key');d[k]=v
        return d
    try:return json.loads(b.decode('utf-8','strict'),object_pairs_hook=pairs,parse_constant=lambda x:(_ for _ in ()).throw(ValueError('nonfinite JSON')))
    except (RecursionError,UnicodeDecodeError) as e:raise ValueError('invalid JSON') from e
def bounded_read(p,limit):
    require(not p.is_symlink(),'symlink prohibited');s=p.stat();require(stat.S_ISREG(s.st_mode) and s.st_size<=limit,'invalid or oversized file')
    with p.open('rb') as f:b=f.read(limit+1)
    require(len(b)==s.st_size<=limit,'file changed or oversized');return b

def member(root,relative,limit):
    p=root/relative; require(root.resolve() in p.resolve().parents,'member escapes package')
    for par in p.parents:
        if par==root:break
        require(not par.is_symlink(),'symlink parent prohibited')
    return bounded_read(p,limit)
def verify(env,pub,role):
    keys(env,'payload signature');hexstr(env['signature'],128);require(type(env['payload']) is dict,'invalid payload')
    try:Ed25519PublicKey.from_public_bytes(bytes.fromhex(pub)).verify(bytes.fromhex(env['signature']),('LTS-V09-TRANSPORT:'+role+':').encode()+canon(env['payload']))
    except InvalidSignature:raise ValueError('signature/role binding failure '+role) from None
    return env['payload']

def blocked(reason):return dict(status='OWNER_PILOT_BLOCKED',reason=reason,transport_manifest_validated=False,semantic_admission_qualified=False,owner_authorization_verified=False,actual_authoritative_partitions=0,actual_authenticated_receipts=0,actual_entitlements=0,aggregate_hypothetical_minor=None,**FLAGS)

def preflight(package=None,trust_path=None,trust_sha256=None):
    if package is None:return blocked('owner_export_not_received')
    if trust_path is None or trust_sha256 is None:return blocked('independently_enrolled_trust_and_pin_required')
    root=Path(package).absolute();tpath=Path(trust_path).absolute();require(root.is_dir() and not root.is_symlink(),'invalid package directory');require(root.resolve() not in tpath.resolve().parents and root.resolve()!=tpath.resolve(),'trust file must be outside export')
    tb=bounded_read(tpath,MAX_JSON);require(dig(tb)==hexstr(trust_sha256),'out-of-band trust pin mismatch');t=parse(tb)
    keys(t,'protocol repository pilot approval snapshot opening closing primary_paths manifest_sha256 owner_public_key roles');require(t['protocol']==PROTOCOL and t['repository']==REPO and t['pilot']==PILOT,'wrong trust protocol/scope');ident(t['approval']);ident(t['snapshot']);require(t['primary_paths']==PRIMARY,'wrong primary scope');require(t['opening']==OPEN and ts(t['closing'])>=ts(CLOSE),'invalid pinned cut');hexstr(t['manifest_sha256']);hexstr(t['owner_public_key']);require(type(t['roles']) is dict and set(t['roles'])==set(ROLES),'role enrollment incomplete')
    pubs=[t['owner_public_key']]
    for role,x in t['roles'].items():keys(x,'public_key source schema');pubs.append(hexstr(x['public_key']));ident(x['source']);ident(x['schema'])
    require(len(pubs)==len(set(pubs)) and not (set(pubs)&FORBIDDEN_FIXTURE_KEYS),'duplicate or fixture authority key')
    mb=member(root,'manifest.json',MAX_JSON);require(dig(mb)==t['manifest_sha256'],'manifest pin mismatch');m=verify(parse(mb),t['owner_public_key'],'owner')
    keys(m,'protocol repository pilot approval snapshot opening closing extracted primary_paths commitments purpose');require(all(m[k]==t[k] for k in ('protocol','repository','pilot','approval','snapshot','opening','closing','primary_paths')),'manifest authorization scope mismatch');require(m['purpose']=='historical-read-only-nonposting' and ts(m['extracted'])>=ts(m['closing']),'invalid purpose or extraction cut');require(type(m['commitments']) is dict and set(m['commitments'])==set(ROLES),'manifest role census')
    roles={};objects={};total=0;missing=[]
    for role in ROLES:
        com=m['commitments'][role]
        if com is None:
            missing.append(role);roles[role]={'state':'missing_partition','objects':0};continue
        rb=member(root,'partitions/'+role+'.json',MAX_JSON);require(dig(rb)==hexstr(com),'role commitment mismatch');r=verify(parse(rb),t['roles'][role]['public_key'],role)
        keys(r,'protocol repository pilot approval snapshot opening closing extracted primary_paths role source schema coverage omissions objects');require(all(r[k]==m[k] for k in ('protocol','repository','pilot','approval','snapshot','opening','closing','extracted','primary_paths')),'mixed cuts or scope rebound');require(r['role']==role and r['source']==t['roles'][role]['source'] and r['schema']==t['roles'][role]['schema'],'source-role-schema mismatch')
        require(r['coverage'] in ('complete_claimed','partial','unavailable'),'invalid coverage');require(type(r['omissions']) is list and all(type(z) is str and 0<len(z)<=500 for z in r['omissions']) and len(r['omissions'])<=100,'invalid omissions');require((r['coverage']=='complete_claimed')== (not r['omissions']),'coverage/omissions mismatch')
        require(type(r['objects']) is list and len(r['objects'])<=len(KINDS[role]),'object inventory bound');kinds=set()
        for o in r['objects']:
            keys(o,'kind sha256 bytes');kind=o['kind'];require(kind in KINDS[role] and kind not in kinds,'invalid or duplicate evidence kind');kinds.add(kind);d=hexstr(o['sha256']);n=o['bytes'];require(type(n) is int and 0<n<=MAX_OBJECT,'invalid evidence byte count')
            if d in objects:require(objects[d]==n,'conflicting object length')
            else:
                total+=n;require(total<=MAX_TOTAL and len(objects)<MAX_OBJECTS,'package budget exceeded');b=member(root,'objects/'+d,MAX_OBJECT);require(len(b)==n and dig(b)==d,'referenced object mismatch');objects[d]=n
        if r['coverage']=='complete_claimed':require(kinds==set(KINDS[role]),'claimed complete role missing required evidence family')
        if r['coverage']=='unavailable':require(not kinds,'unavailable role carries objects')
        if r['coverage']!='complete_claimed':missing.append(role)
        roles[role]={'state':r['coverage'],'objects':len(kinds),'missing_kinds':sorted(set(KINDS[role])-kinds),'omissions':r['omissions']}
    # A signed claim of completeness is not independently verified completeness.
    return dict(status='TRANSPORT_PARTIAL_HOLD' if missing else 'TRANSPORT_COMPLETE_SEMANTIC_VALIDATION_REQUIRED',transport_manifest_validated=True,external_trust_pin_matched=True,semantic_admission_qualified=False,owner_authorization_verified=False,owner_authorization_binding_checked=True,approval=t['approval'],snapshot=t['snapshot'],manifest_sha256=t['manifest_sha256'],primary_paths=PRIMARY,roles=roles,missing_or_partial_roles=missing,unique_object_count=len(objects),verified_object_bytes=total,actual_authoritative_partitions=0,actual_authenticated_receipts=0,actual_entitlements=0,aggregate_hypothetical_minor=None,**FLAGS)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--package');p.add_argument('--trust');p.add_argument('--trust-sha256');a=p.parse_args();print(json.dumps(preflight(a.package,a.trust,a.trust_sha256),indent=2,sort_keys=True))
