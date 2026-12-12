"""V0.7 research-only receipt verifier. No production trust root or issuer exists here.
A valid result means a LAB receipt pair matches pinned observations. It never authorizes reuse or points.
"""
import re,hashlib
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey
from cryptography.exceptions import InvalidSignature
from actual_evidence import sha,wire,require,REPO,REF
MODE='local-fixture-only'
DOMAIN='lts.proof-reuse.lab.v0.7'
ALLOWED={'propext','Classical.choice','Quot.sound'}
FLAGS={'production_equivalence_certified':False,'authenticity_established':False,'independent_kernel_execution':False,
       'proof_reuse_authorized':False,'submission_authorized':False,'scoring_authorized':False,'credit_denial_authorized':False,
       'novelty_established':False,'distinct_value_established':False,'earned':False,'issuance_enabled':False,'amount_minor':None}

def hexn(x,n):return isinstance(x,str) and re.fullmatch('[a-f0-9]{'+str(n)+'}',x) is not None
def integer(x):return type(x) is int and 0<=x<=2**53-1
def exact(x,keys):return type(x) is dict and set(x)==set(keys.split())
def same(x,y):return wire(x)==wire(y)
def envelope_id(e):return sha(wire(e))
def signable(body):return wire([DOMAIN,body])
def distinct_list(x):return type(x) is list and all(type(y) is str for y in x) and len(set(x))==len(x)

def validate_policy(policy,pin,now):
    require(hexn(pin,64) and sha(wire(policy))==pin,'trust policy pin differs')
    require(exact(policy,'schema mode repository frozen_ref valid_from valid_through keys revoked_receipts') and
            (policy['schema'],policy['mode'],policy['repository'],policy['frozen_ref'])==(DOMAIN,MODE,REPO,REF),'wrong trust policy scope')
    require(integer(now) and integer(policy['valid_from']) and integer(policy['valid_through']) and policy['valid_from']<=now<policy['valid_through'],'trust policy not current')
    keys=policy['keys'];rev=policy['revoked_receipts']
    require(type(keys) is dict and 2<=len(keys)<=8 and distinct_list(rev) and len(rev)<=4096 and all(hexn(d,64) for d in rev),'invalid trust policy census')
    pubs=[]
    for issuer,key in keys.items():
        require(type(issuer) is str and re.fullmatch(r'fixture:[a-z0-9-]{1,60}',issuer) is not None,'nonfixture issuer')
        require(exact(key,'role public_key revoked') and key['role'] in ('proof-checker','relationship-checker') and hexn(key['public_key'],64) and type(key['revoked']) is bool,'invalid key')
        pubs.append(key['public_key'])
    require(len(set(pubs))==len(pubs),'issuer keys are not distinct')
    return keys,set(rev)

def verify(e,role,keys,revoked,now,pin):
    require(exact(e,'body signature') and type(e['body']) is dict and hexn(e['signature'],128),'invalid signed envelope')
    b=e['body'];issuer=b.get('issuer');require(type(issuer) is str and issuer in keys,'unknown issuer');key=keys[issuer]
    require(key['role']==role and not key['revoked'] and envelope_id(e) not in revoked,'wrong role or revoked evidence')
    require(b.get('schema')==DOMAIN and b.get('mode')==MODE and b.get('repository')==REPO and b.get('frozen_ref')==REF,'wrong receipt scope')
    # Signature is over a versioned domain and canonical exact JSON. Policy validity is checked separately.
    start,end=b.get('issued_at'),b.get('expires_at')
    require(integer(start) and integer(end) and start<=now<end and 0<end-start<=3600,'expired, future or overlong receipt')
    require(hexn(b.get('environment_digest'),64),'invalid environment')
    require(b.get('policy_digest')==pin,'wrong receipt policy')
    try:Ed25519PublicKey.from_public_bytes(bytes.fromhex(key['public_key'])).verify(bytes.fromhex(e['signature']),signable(b))
    except InvalidSignature:raise ValueError('invalid signature') from None
    return b

BASE='schema mode repository frozen_ref kind issuer issued_at expires_at environment_digest policy_digest'
PROOF=BASE+' source_id target_declaration proposition_blob proof_path proof_blob proof_sha256 proof_declaration pr head landing verdict_sha256 axioms'
REL=BASE+' relation source_id target_id evidence_id case witness_sha256'
VERDICT='schema mode repository frozen_ref source_id target_declaration proof_path proof_sha256 proof_blob proof_declaration pr head landing environment_digest disposition polarity exact_type_guard axioms'

def match_observation(b,c):
    pairs={'source_id':'occurrence_id','target_declaration':'target_declaration','proposition_blob':'proposition_blob','proof_path':'path','proof_blob':'git_blob','proof_sha256':'sha256','pr':'pr','head':'head','landing':'landing'}
    require(all(same(b[x],c[y]) for x,y in pairs.items()),'proof observation binding differs')
    require(b['proof_declaration']=='OMA.solution','wrong proof declaration')

def validate_pair(actual,proof,relationship,verdict,proof_bytes,policy,policy_pin,now):
    """Use actual only from the re-audited pinned V0.6 package; never from an untrusted caller's JSON.
    This lab verifier demonstrates receipt binding. A successful result explicitly does not certify kernel execution.
    """
    keys,revoked=validate_policy(policy,policy_pin,now)
    p=verify(proof,'proof-checker',keys,revoked,now,policy_pin);r=verify(relationship,'relationship-checker',keys,revoked,now,policy_pin)
    require(exact(p,PROOF) and exact(r,REL) and p['kind']=='accepted-proof' and r['kind']=='direct-relation' and r['relation']=='definitional-equality','wrong receipt contract')
    require(p['issuer']!=r['issuer'] and p['source_id']==r['source_id'] and r['source_id']!=r['target_id'] and p['environment_digest']==r['environment_digest'],'receipt scope mismatch')
    require(all(hexn(x,64) for x in (p['source_id'],r['target_id'],r['evidence_id'],r['witness_sha256'])),'invalid identity')
    candidates=[c for c in actual['proof_candidates'] if c['occurrence_id']==p['source_id']];require(len(candidates)==1,'proof source not in retained census');c=candidates[0]
    match_observation(p,c)
    require(type(proof_bytes) is bytes and 0<len(proof_bytes)<=1048576 and sha(proof_bytes)==p['proof_sha256'] and hashlib.sha1(b'blob '+str(len(proof_bytes)).encode()+b'\0'+proof_bytes).hexdigest()==p['proof_blob'],'proof bytes differ')
    require(distinct_list(p['axioms']) and set(p['axioms'])<=ALLOWED,'forbidden or malformed axiom audit')
    require(exact(verdict,VERDICT) and sha(wire(verdict))==p['verdict_sha256'],'verdict bytes differ')
    for field in ('schema','mode','repository','frozen_ref','source_id','target_declaration','proof_path','proof_sha256','proof_blob','proof_declaration','pr','head','landing','environment_digest','axioms'):
        require(same(verdict[field],p[field]),'verdict binding differs: '+field)
    require(verdict['disposition']=='accepted' and verdict['polarity']=='proof' and verdict['exact_type_guard'] is True,'proof not accepted for exact proposition')
    envs=[e for e in actual['view']['active_local_environments'] if e['environment_digest']==r['environment_digest']]
    require(len(envs)==1,'no active exact environment');env=envs[0]
    edges=[e for e in env['direct_edges'] if e['case']==r['case'] and {e['left_id'],e['right_id']}=={r['source_id'],r['target_id']}]
    require(len(edges)==1,'no exact direct relation; inferred connectivity is insufficient')
    w=[w for w in edges[0]['witnesses'] if w['evidence_id']==r['evidence_id'] and w['witness_sha256']==r['witness_sha256']]
    require(len(w)==1 and set(w[0]['axioms'])<=ALLOWED,'wrong or withdrawn relationship witness')
    return {'status':'PASS_LAB_RECEIPT_BINDING_ONLY','mode':MODE,'proof_receipt_id':envelope_id(proof),'relationship_receipt_id':envelope_id(relationship),
            'source_id':p['source_id'],'target_id':r['target_id'],'environment_digest':r['environment_digest'],'signature_checks_passed':True,
            'target_recheck_required':True,**FLAGS}


def find_candidates(actual,selector):
    occ=actual['view']['occurrences'];targets=[o for o in occ if selector in (o['id'],o['branch']+'.'+o['hypothesis'],o['declaration'])];require(len(targets)==1,'unknown target');target=targets[0]
    found=[]
    for env in actual['view']['active_local_environments']:
        for g in env['groups']:
            if target['id'] not in g['member_ids']:continue
            for c in actual['proof_candidates']:
                if c['occurrence_id'] in g['member_ids'] and c['occurrence_id']!=target['id']:
                    direct=any({e['left_id'],e['right_id']}=={target['id'],c['occurrence_id']} for e in env['direct_edges'])
                    found.append({**c,'relationship_hint':'direct_local_consistency' if direct else 'inferred_local_group_connectivity','environment_digest':env['environment_digest']})
    return {'status':'PENDING_AUTHENTICATED_PROOF_AND_RELATIONSHIP_RECEIPTS' if found else 'UNRESOLVED_NO_RETAINED_PROOF_CANDIDATE','target':target,'candidates':found,'target_status_currently_verified':False,'target_recheck_required':True,**FLAGS}
