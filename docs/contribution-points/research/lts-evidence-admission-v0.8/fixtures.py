"""PUBLIC deterministic fixture signing seeds. NEVER use as real credentials."""
from copy import deepcopy
from hashlib import sha256
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.hazmat.primitives.serialization import Encoding,PublicFormat
from v05_scoring import canonical,digest
ROLES=('registry','ingress','checker','preservation','ownership','credit_inventory','pg','kv','policy')
MODE='synthetic-signed-v08';OPEN='2026-12-04T00:00:00Z';CLOSE='2026-12-07T00:00:00Z'
def key(role):return Ed25519PrivateKey.from_private_bytes(sha256(('PUBLIC-LTS-V08-TEST-KEY:'+role).encode()).digest())
def public():return {r:key(r).public_key().public_bytes(Encoding.Raw,PublicFormat.Raw).hex() for r in (*ROLES,'coordinator')}
def sign(p,role):return dict(payload=deepcopy(p),signature=key(role).sign(b'LTS-V08:'+role.encode()+b':'+canonical(p)).hex())
def h(s):return sha256(s.encode()).hexdigest()
def data():
    d={r:[] for r in ROLES}
    for s,w,cat,rate,ord,src in [('lemma','w1','A04',None,1,[]),('partial','w2','A03',1000,2,[]),('transfer','w3','C07',300,3,['w1','w2']),('shorten','w4','E01',None,4,[])]:
        islen=cat=='E01';art=h(w);old=h('old') if islen else None
        d['registry'].append(dict(scope=s,problem='fixture-problem',benefit='benefit-'+s,kind='length' if islen else 'outcome',category=cat,overlap_resolved=True,opening_covered=False,anchor=1000 if islen else None,best=1000 if islen else None,incumbent=1000 if islen else None,incumbent_blob=old,context=h('context-'+s),opening_polarity=None))
        d['ingress'].append(dict(scope=s,work=w,origin_work='origin-'+w,receipt='receipt-'+w,ordinal=ord,admitted_at=f'2026-12-04T0{ord}:00:00Z',artifact=art,old_blob=old,old_chars=1000 if islen else None,new_chars=800 if islen else None,sources=src,context=h('context-'+s),polarity=None if islen else 'effect'))
        d['checker'].append(dict(scope=s,work=w,receipt='receipt-'+w,artifact=art,revision=1,supersedes=None,verdict='accepted',verified_at=f'2026-12-04T0{ord}:10:00Z',recorded_at=f'2026-12-04T0{ord}:11:00Z',context=h('context-'+s),landing_ordinal=ord,landed_at=f'2026-12-04T0{ord}:10:30Z'))
        d['preservation'].append(dict(scope=s,work=w,old_blob=old,new_blob=art,old_declarations=['helper','solution'] if islen else [],new_declarations=['solution'],removed_evidence=[dict(declaration='helper',disposition='retained_equivalent',evidence=h('equivalent'))] if islen else [],independent_benefit=True,comparable_context=True,context=h('context-'+s),old_chars=1000 if islen else None,new_chars=800 if islen else None))
        d['ownership'].append(dict(scope=s,work=w,beneficiaries=['alice','bob'] if s=='transfer' else ['bob'] if s=='partial' else ['alice'],artifact=art))
        d['policy'].append(dict(scope=s,version='experimental-fixture-v08',category=cat,rate=rate))
    obligation=dict(id='legacy1',scope='transfer',owner='alice',amount=275,state='outstanding',purpose='distinct')
    d['pg']=[deepcopy(obligation)];d['kv']=[deepcopy(obligation)];d['credit_inventory']=[dict(id='legacy1',scope='transfer',stores=['pg','kv'])]
    return d

def bundle(d=None,*,coverage=None,missing=(),sequence=1,previous=None,closing=CLOSE,snapshot='test-cut-1'):
    if d is None:d=data()
    scopes=sorted({x['scope'] for x in d['registry']}); common=dict(mode=MODE,snapshot=snapshot,opening=OPEN,closing=closing,extracted='2026-12-08T12:00:00Z')
    p={r:sign(dict(**common,complete_scopes=(coverage or {}).get(r,scopes),row_count=len(d[r]),rows=d[r]),r) for r in ROLES}
    root=sign(dict(**common,sequence=sequence,previous=previous,scopes=scopes,commitments={r:digest(p[r]) for r in ROLES}),'coordinator')
    return dict(root=root,partitions={r:x for r,x in p.items() if r not in missing})

def raw(*args,**kwargs):return canonical(bundle(*args,**kwargs))
def successor():
    from admission import admit
    old=raw();d=data();r=d['checker'][0];d['checker'].append(dict(r,revision=2,supersedes=digest(r),verdict='withdrawn',recorded_at='2026-12-07T01:00:00Z'))
    return old,raw(d,sequence=2,previous=admit(old)['digest'],closing='2026-12-08T00:00:00Z',snapshot='test-cut-2')
