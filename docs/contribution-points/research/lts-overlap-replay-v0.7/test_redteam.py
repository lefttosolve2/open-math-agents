"""Additional adversarial harness with an independently written arithmetic oracle.
No external trust claims; generated histories are fixture ground truth only.
"""
import copy,random,unittest
from replay import fixture_replay
from fixtures import doc,scope,event,length,example,commitment

def expected_curve(anchor,n):
    saved=anchor-n
    if saved<20:return 0
    if 5*saved>=4*anchor:return None
    if 5*saved>=3*anchor:return 2000
    if 20*saved>=7*anchor:return 1000
    if 20*saved>=3*anchor:return 300
    if 20*saved>=anchor:return 50
    return 0

class Adversarial(unittest.TestCase):
    def test_independent_curve_oracle_300_histories(self):
        for seed in range(300):
            rng=random.Random(seed);a=rng.randint(1000,100000);old=a;rows=[];expected={}
            while old>a*0.4 and len(rows)<8:
                saved=rng.randint(max(20,(old+19)//20),max(20,old//5));n=old-saved
                if expected_curve(a,n) is None:break
                key='e'+str(len(rows));rows.append(length(key,len(rows)+1,old,n));expected['work:'+key]=expected_curve(a,n)-expected_curve(a,old);old=n
            d=doc([scope('shortening',kind='length',anchor=a,best=a,incumbent=a)],rows)
            rng.shuffle(d['events']);x=fixture_replay(d)
            self.assertEqual({r['work']:r['hypothetical_minor'] for r in x['results']},expected)
            self.assertEqual(x['complete_hypothetical_total_minor'],expected_curve(a,old))
    def test_distinct_benefit_same_origin_work(self):
        s=[scope('a'),scope('b',cats=['C02'])];e=[event('a','a',1,work='shared-origin'),event('b','b',1,work='shared-origin',category='C02')];x=fixture_replay(doc(s,e));self.assertEqual(x['complete_hypothetical_total_minor'],600)
    def test_unknown_evidence_not_a_zero_even_when_other_scope_known(self):
        d=example();d['scopes'][2]['gates']['benefit_verified']=False;x=fixture_replay(d);self.assertEqual(x['scope_totals_minor']['lemma'],1000);self.assertIsNone(x['scope_totals_minor']['shortening']);self.assertIsNone(x['complete_hypothetical_total_minor'])
    def test_duplicate_effect_across_families_forbidden(self):
        a=scope('a');b=scope('shortening',kind='length');b['benefit_key']=a['benefit_key'];self.assertRaises(ValueError,fixture_replay,doc([a,b],[]))
    def test_prior_work_receipt_rebound_to_same_scope_different_work(self):
        d=doc([scope('a')],[event('a1','a',1,receipt='shared'),event('a2','a',2,receipt='shared')]);x=fixture_replay(d);self.assertIsNone(x['scope_totals_minor']['a']);self.assertIn('receipt_binding_conflict',x['scope_reasons']['a'])
    def test_conflicting_cross_store_scope_cannot_hide_credit(self):
        d=example();d['credit_sources'][1]['rows'][0]['scope']='shortening';x=fixture_replay(d);self.assertIsNone(x['scope_totals_minor']['lemma']);self.assertIsNone(x['scope_totals_minor']['shortening']);self.assertEqual(x['preserved_legacy'],[]);self.assertEqual(len(x['retained_credit_observations']),2)
    def test_conflicting_work_permutation(self):
        d=example();d['events'][1]['ordinal']=11;d['events'][1]['beneficiaries']=['person:attacker'];x=fixture_replay(d)
        for seed in range(25):
            r=random.Random(seed);v=copy.deepcopy(d);r.shuffle(v['events']);r.shuffle(v['scopes']);self.assertEqual(fixture_replay(v),x)
    def test_conflicting_store_three_observations_permutations(self):
        d=example();r=d['credit_sources'][0]['rows'][0];d['credit_sources'][0]['rows']=[r,dict(r,scope='shortening',amount=1),dict(r,scope='transfer',amount=2)];x=fixture_replay(d)
        for seed in range(25):
            v=copy.deepcopy(d);random.Random(seed).shuffle(v['credit_sources'][0]['rows']);self.assertEqual(fixture_replay(v),x)
    def test_excluded_work_cannot_supply_exact_handoff(self):
        d=example();d['events'][0]['disposition']=d['events'][1]['disposition']='excluded';x=fixture_replay(d);self.assertIsNone(x['scope_totals_minor']['transfer'])
    def test_unqualified_exceptional_preserves_ordinary_prior_distinct_scope(self):
        d=example();d['events'][-1]['new']=100;x=fixture_replay(d);self.assertEqual(x['scope_totals_minor']['lemma'],1000);self.assertIsNone(x['scope_totals_minor']['shortening']);self.assertIsNone(x['complete_hypothetical_total_minor'])
    def test_input_flags_override_disallowed(self):
        d=example();d['posting_authorized']=True;self.assertRaises(ValueError,fixture_replay,d)
if __name__=='__main__':unittest.main()
