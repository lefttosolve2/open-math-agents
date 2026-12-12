import copy,json,unittest
from pathlib import Path
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.hazmat.primitives.serialization import Encoding,PublicFormat
from actual_evidence import audit_actual,ROOT,sha,wire,REPO,REF
from receipt_contract import DOMAIN,MODE,FLAGS,signable,envelope_id,validate_pair,find_candidates,validate_policy

class Receipts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):cls.real=audit_actual()
    def setUp(self):
        self.actual=copy.deepcopy(self.real);self.now=110
        self.keys={k:Ed25519PrivateKey.generate() for k in ('fixture:proof','fixture:relation')}
        self.policy={'schema':DOMAIN,'mode':MODE,'repository':REPO,'frozen_ref':REF,'valid_from':100,'valid_through':200,
                     'keys':{k:{'role':role,'public_key':self.keys[k].public_key().public_bytes(Encoding.Raw,PublicFormat.Raw).hex(),'revoked':False} for k,role in [('fixture:proof','proof-checker'),('fixture:relation','relationship-checker')]},'revoked_receipts':[]}
        self.pin=sha(wire(self.policy))
        c=self.actual['proof_candidates'][0];env=self.actual['view']['active_local_environments'][0];e=next(e for e in env['direct_edges'] if e['case']=='h2_a_d');w=e['witnesses'][0]
        self.proof_bytes=(ROOT/'evidence'/c['file']).read_bytes()
        base={'schema':DOMAIN,'mode':MODE,'repository':REPO,'frozen_ref':REF,'issued_at':105,'expires_at':150,'environment_digest':env['environment_digest'],'policy_digest':self.pin}
        self.p={**base,'kind':'accepted-proof','issuer':'fixture:proof','source_id':c['occurrence_id'],'target_declaration':c['target_declaration'],'proposition_blob':c['proposition_blob'],
                'proof_path':c['path'],'proof_blob':c['git_blob'],'proof_sha256':c['sha256'],'proof_declaration':'OMA.solution','pr':c['pr'],'head':c['head'],'landing':c['landing'],'axioms':['propext']}
        self.v={k:self.p[k] for k in 'schema mode repository frozen_ref source_id target_declaration proof_path proof_sha256 proof_blob proof_declaration pr head landing environment_digest axioms'.split()}
        self.v.update(disposition='accepted',polarity='proof',exact_type_guard=True);self.p['verdict_sha256']=sha(wire(self.v))
        self.r={**base,'kind':'direct-relation','issuer':'fixture:relation','relation':'definitional-equality','source_id':e['left_id'],'target_id':e['right_id'],'evidence_id':w['evidence_id'],'case':e['case'],'witness_sha256':w['witness_sha256']}
    def signed(self,b):return {'body':copy.deepcopy(b),'signature':self.keys[b['issuer']].sign(signable(b)).hex()}
    def reseal(self):self.p['verdict_sha256']=sha(wire(self.v))
    def repin(self):self.pin=sha(wire(self.policy));self.p['policy_digest']=self.r['policy_digest']=self.pin
    def check(self,proof=None,relation=None):return validate_pair(self.actual,proof or self.signed(self.p),relation or self.signed(self.r),self.v,self.proof_bytes,self.policy,self.pin,self.now)
    def bad(self,regex=None):
        if regex is None:
            with self.assertRaises(ValueError):self.check()
        else:
            with self.assertRaisesRegex(ValueError,regex):self.check()
    def test_actual_evidence_reaudit(self):
        self.assertEqual(self.real['file_count'],73);self.assertTrue(self.real['exact_replay']);self.assertTrue(self.real['database_unchanged']);self.assertEqual(self.real['authenticated_checker_receipts'],0)
    def test_candidate_census(self):self.assertEqual(len(self.real['proof_candidates']),3);self.assertTrue(self.real['same_script_after_explicit_target_replacement'])
    def test_actual_candidate_lookup(self):
        d=find_candidates(self.actual,'D.H2');self.assertEqual([x['branch'] for x in d['candidates']],['A','B','C']);self.assertEqual([x['relationship_hint'] for x in d['candidates']],['direct_local_consistency','inferred_local_group_connectivity','inferred_local_group_connectivity']);self.assertFalse(d['proof_reuse_authorized'])
    def test_unmatched_no_novelty(self):
        d=find_candidates(self.actual,'D.H4');self.assertFalse(d['novelty_established']);self.assertEqual(d['candidates'],[])
    def test_known_target_not_source(self):self.assertNotIn('A',[x['branch'] for x in find_candidates(self.actual,'A.H2')['candidates']])
    def test_unknown_target(self):
        with self.assertRaises(ValueError):find_candidates(self.actual,'absent')
    def test_valid_lab_only(self):
        d=self.check();self.assertEqual(d['status'],'PASS_LAB_RECEIPT_BINDING_ONLY');self.assertTrue(d['signature_checks_passed']);self.assertTrue(d['target_recheck_required']);self.assertEqual({k:d[k] for k in FLAGS},FLAGS)
    def test_exact_replay(self):self.assertEqual(self.check(),self.check())
    def test_bad_proof_signature(self):
        e=self.signed(self.p);e['signature']='00'*64
        with self.assertRaisesRegex(ValueError,'invalid signature'):self.check(proof=e)
    def test_bad_relation_signature(self):
        e=self.signed(self.r);e['signature']='00'*64
        with self.assertRaisesRegex(ValueError,'invalid signature'):self.check(relation=e)
    def test_body_tamper(self):
        e=self.signed(self.p);e['body']['pr']+=1
        with self.assertRaisesRegex(ValueError,'invalid signature'):self.check(proof=e)
    def test_signature_domain(self):
        e=self.signed(self.p);e['signature']=self.keys['fixture:proof'].sign(wire(self.p)).hex()
        with self.assertRaisesRegex(ValueError,'invalid signature'):self.check(proof=e)
    def test_policy_pin(self):self.pin='00'*32;self.bad('policy pin')
    def test_production_policy_rejected(self):self.policy['mode']='production';self.repin();self.bad('scope')
    def test_production_receipt_rejected(self):self.p['mode']='production';self.bad('scope')
    def test_expired_policy(self):self.now=200;self.bad('not current')
    def test_expired_receipt(self):self.now=150;self.bad('expired')
    def test_future_receipt(self):self.p['issued_at']=111;self.bad('expired')
    def test_overlong_receipt(self):self.p['expires_at']=99999;self.bad('overlong')
    def test_boolean_clock(self):self.now=True;self.bad('not current')
    def test_revoked_key(self):self.policy['keys']['fixture:proof']['revoked']=True;self.repin();self.bad('revoked')
    def test_policy_rotation_blocks_old_receipts(self):
        e=self.signed(self.p);self.policy['revoked_receipts']=[envelope_id(e)];self.repin()
        with self.assertRaisesRegex(ValueError,'revoked'):self.check(proof=e)
    def test_duplicate_keys(self):self.policy['keys']['fixture:relation']['public_key']=self.policy['keys']['fixture:proof']['public_key'];self.repin();self.bad('not distinct')
    def test_wrong_role(self):self.policy['keys']['fixture:proof']['role']='relationship-checker';self.repin();self.bad('wrong role')
    def test_unknown_key(self):
        self.p['issuer']='fixture:unknown';self.keys['fixture:unknown']=Ed25519PrivateKey.generate();self.bad('unknown issuer')
    def test_wrong_ref(self):self.p['frozen_ref']='0'*40;self.bad('scope')
    def test_wrong_repo(self):self.r['repository']='other/repo';self.bad('scope')
    def test_wrong_environment(self):self.r['environment_digest']='0'*64;self.bad('scope mismatch')
    def test_unknown_environment(self):
        for b in (self.p,self.r,self.v):b['environment_digest']='0'*64
        self.reseal();self.bad('no active exact environment')
    def test_changed_source(self):self.p['source_id']='0'*64;self.bad('scope mismatch')
    def test_unknown_source(self):self.p['source_id']=self.r['source_id']='0'*64;self.bad('not in retained census')
    def test_changed_proof_bytes(self):self.proof_bytes+=b'\n';self.bad('proof bytes differ')
    def test_changed_proof_sha(self):self.p['proof_sha256']='0'*64;self.bad('observation binding')
    def test_changed_proof_path(self):self.p['proof_path']='proofs/other.lean';self.bad('observation binding')
    def test_changed_landing(self):self.p['landing']='0'*40;self.bad('observation binding')
    def test_changed_head(self):self.p['head']='0'*40;self.bad('observation binding')
    def test_changed_pr(self):self.p['pr']=1;self.bad('observation binding')
    def test_changed_statement_blob(self):self.p['proposition_blob']='0'*40;self.bad('observation binding')
    def test_changed_declaration(self):self.p['target_declaration']='False';self.bad('observation binding')
    def test_wrong_proof_declaration(self):self.p['proof_declaration']='Other.theorem';self.bad('wrong proof declaration')
    def test_unbound_verdict(self):self.v['disposition']='rejected';self.bad('verdict bytes differ')
    def test_resealed_rejected_verdict(self):self.v['disposition']='rejected';self.reseal();self.bad('not accepted')
    def test_resealed_disproof_verdict(self):self.v['polarity']='disproof';self.reseal();self.bad('not accepted')
    def test_resealed_missing_guard(self):self.v['exact_type_guard']=False;self.reseal();self.bad('not accepted')
    def test_resealed_wrong_target(self):self.v['target_declaration']='False';self.reseal();self.bad('verdict binding')
    def test_forbidden_axiom(self):self.p['axioms']=self.v['axioms']=['sorryAx'];self.reseal();self.bad('forbidden')
    def test_duplicate_axiom(self):self.p['axioms']=self.v['axioms']=['propext','propext'];self.reseal();self.bad('malformed axiom')
    def test_relation_kind(self):self.r['relation']='implication';self.bad('wrong receipt contract')
    def test_self_relation(self):self.r['target_id']=self.r['source_id'];self.bad('scope mismatch')
    def test_unresolved_h4(self):self.r['target_id']=next(x['id'] for x in self.actual['view']['occurrences'] if x['branch']=='D' and x['hypothesis']=='H4');self.bad('no exact direct relation')
    def test_wrong_witness(self):self.r['witness_sha256']='0'*64;self.bad('wrong or withdrawn')
    def test_wrong_evidence(self):self.r['evidence_id']='0'*64;self.bad('wrong or withdrawn')
    def test_withdrawn_environment(self):self.actual['view']['active_local_environments']=[];self.bad('no active exact environment')
    def test_withdrawn_edge(self):self.actual['view']['active_local_environments'][0]['direct_edges']=[];self.bad('no exact direct relation')
    def test_indirect_relation_rejected(self):
        # B and D share a group but have no direct V0.6 witness.
        c=self.actual['proof_candidates'][1];self.p.update(source_id=c['occurrence_id'],target_declaration=c['target_declaration'],proposition_blob=c['proposition_blob'],proof_path=c['path'],proof_blob=c['git_blob'],proof_sha256=c['sha256']);self.r['source_id']=c['occurrence_id']
        for k in self.v:
            if k in self.p:self.v[k]=self.p[k]
        self.proof_bytes=(ROOT/'evidence'/c['file']).read_bytes();self.reseal();self.bad('no exact direct relation')
    def test_no_extra_scoring_field(self):self.p['amount_minor']=1000;self.bad('wrong receipt contract')
    def test_wrong_policy_in_receipt(self):self.p['policy_digest']='0'*64;self.bad('wrong receipt policy')
    def test_policy_revocation_census(self):self.policy['revoked_receipts']=['0'*64,'0'*64];self.repin();self.bad('census')
    def test_bogus_verdict_earned_flag(self):self.v['earned']=True;self.reseal();self.bad('verdict bytes differ')

if __name__=='__main__':unittest.main(verbosity=2)
