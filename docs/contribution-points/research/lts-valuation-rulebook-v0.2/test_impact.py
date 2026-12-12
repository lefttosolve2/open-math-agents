import copy
import itertools
import unittest
from impact import Registry, Model, digest, amount
from fixtures import reg, doc, scope, receipt, pin, KEY, ISSUER

class TestImpact(unittest.TestCase):
    def model(self, r, mode='resolution-floor'): return Model(r,{ISSUER:KEY},mode)
    def apply(self,m,name,event=None,**changes): return m.apply(receipt(m.registry,name,event,**changes))
    def load(self,d): return Registry.load(d,digest(d))
    def test_single_root_count_bias(self):
        r=reg(scope('r','target',root=True)); m=self.model(r,'count'); self.assertEqual(self.apply(m,'r:proof').award_minor,50)
    def test_resolution_floor(self):
        r=reg(scope('r','target',root=True)); m=self.model(r); self.assertEqual(self.apply(m,'r:proof').award_minor,2000)
    def test_disproof_same_floor(self):
        m=self.model(reg(scope('r','target',root=True))); self.assertEqual(self.apply(m,'r:disproof').award_minor,2000)
    def test_ordinary_one_unit(self):
        m=self.model(reg(scope('a','target',1))); self.assertEqual(self.apply(m,'a:m0').award_minor,50)
    def test_ordinary_four_units(self):
        m=self.model(reg(scope('a','target',4))); self.assertEqual([self.apply(m,f'a:m{i}').award_minor for i in range(4)],[50,250,700,1000])
    def test_exceptional_continues(self):
        m=self.model(reg(scope('a','target',6))); self.assertEqual([self.apply(m,f'a:m{i}').award_minor for i in range(6)][-2:],[500,500]); self.assertEqual(m.total(),3000)
    def test_no_exceptional_rate(self):
        m=self.model(reg(scope('a','target',5),rate=None)); [self.apply(m,f'a:m{i}') for i in range(4)]
        self.assertEqual(self.apply(m,'a:m4').reason,'exceptional_rate_unavailable'); self.assertEqual(m.total(),2000)
    def test_root_floor_does_not_replace_missing_rate(self):
        m=self.model(reg(scope('a','target',4,root=True),rate=None)); self.assertEqual(self.apply(m,'a:proof').reason,'exceptional_rate_unavailable'); self.assertEqual(m.total(),0)
    def test_independent_scopes_same_problem(self):
        m=self.model(reg(scope('a','target',root=True),scope('b','target',5),scope('c','target',1)))
        self.assertEqual(self.apply(m,'a:proof').award_minor,2000)
        self.assertEqual(sum(self.apply(m,f'b:m{i}').award_minor for i in range(5)),2500)
        self.assertEqual(self.apply(m,'c:m0').award_minor,50); self.assertEqual(m.total(),4550)
    def test_alias_zero(self):
        m=self.model(reg(scope('a','target',1))); self.apply(m,'a:m0'); self.assertEqual(self.apply(m,'a:alias-m0').award_minor,0)
    def test_root_alias_zero(self):
        m=self.model(reg(scope('a','target',root=True))); self.apply(m,'a:proof'); self.assertEqual(self.apply(m,'a:proof-alias').award_minor,0)
    def test_exact_replay(self):
        m=self.model(reg(scope('a','target',1))); self.apply(m,'a:m0'); self.assertEqual(self.apply(m,'a:m0').reason,'exact_event_replay')
    def test_new_receipt_same_effect(self):
        m=self.model(reg(scope('a','target',1))); self.apply(m,'a:m0','event1'); self.assertEqual(self.apply(m,'a:m0','event2').award_minor,0)
    def test_event_id_conflict(self):
        m=self.model(reg(scope('a','target',2))); self.apply(m,'a:m0','event1'); self.assertEqual(self.apply(m,'a:m1','event1').reason,'event_id_conflict'); self.assertEqual(m.total(),50)
    def test_relabelled_artifact(self):
        m=self.model(reg(scope('a','target',1))); self.apply(m,'a:m0','event1'); self.assertEqual(self.apply(m,'a:m0','event2',artifact=pin('new')).award_minor,0)
    def test_unknown_claim(self):
        m=self.model(reg(scope('a','target',1))); self.assertEqual(self.apply(m,'new:claim').reason,'unregistered_outcome'); self.assertEqual(m.total(),0)
    def test_self_reported_units_not_allowed(self):
        m=self.model(reg(scope('a','target',1))); self.assertEqual(self.apply(m,'a:m0',units=100).reason,'invalid_receipt_shape')
    def test_unsigned(self):
        m=self.model(reg(scope('a','target',1))); r=receipt(m.registry,'a:m0');r['signature']='0'*64;self.assertEqual(m.apply(r).reason,'untrusted_verifier')
    def test_unknown_issuer(self):
        m=self.model(reg(scope('a','target',1))); self.assertEqual(self.apply(m,'a:m0',issuer='submitter').reason,'untrusted_verifier')
    def test_tampered_receipt(self):
        m=self.model(reg(scope('a','target',1))); r=receipt(m.registry,'a:m0');r['body']['artifact']=pin('tamper');self.assertEqual(m.apply(r).reason,'untrusted_verifier')
    def test_not_accepted(self):
        m=self.model(reg(scope('a','target',1))); self.assertEqual(self.apply(m,'a:m0',accepted=False).reason,'acceptance_or_overlap_unresolved')
    def test_overlap_unresolved(self):
        m=self.model(reg(scope('a','target',1))); self.assertEqual(self.apply(m,'a:m0',overlapClear=False).reason,'acceptance_or_overlap_unresolved')
    def test_wrong_registry(self):
        m=self.model(reg(scope('a','target',1))); self.assertEqual(self.apply(m,'a:m0',registry=pin('old')).reason,'wrong_or_late_registry')
    def test_retroactive_registration(self):
        m=self.model(reg(scope('a','target',1))); self.assertEqual(self.apply(m,'a:m0',ordinal=10).reason,'wrong_or_late_registry')
    def test_opening_history_not_awarded(self):
        m=self.model(reg(scope('a','target',4,opening=3))); self.assertEqual(self.apply(m,'a:m0').award_minor,0); self.assertEqual(self.apply(m,'a:m3').award_minor,50)
    def test_closed_root_not_reawarded(self):
        m=self.model(reg(scope('a','target',root=True,closed='proof'))); self.assertEqual(self.apply(m,'a:proof').award_minor,0)
    def test_conflicting_polarity_quarantine(self):
        m=self.model(reg(scope('a','target',root=True))); self.apply(m,'a:proof'); self.assertEqual(self.apply(m,'a:disproof').reason,'conflicting_mathematical_evidence'); self.assertEqual(self.apply(m,'a:proof-alias').reason,'conflicting_mathematical_evidence');self.assertEqual(m.total(),2000)
    def test_prior_closed_contradiction(self):
        m=self.model(reg(scope('a','target',root=True,closed='proof'))); self.assertEqual(self.apply(m,'a:disproof').reason,'conflicting_mathematical_evidence');self.assertEqual(m.total(),0)
    def test_partial_to_root_increment(self):
        m=self.model(reg(scope('a','target',3,root=True))); self.assertEqual([self.apply(m,f'a:m{i}').award_minor for i in range(3)],[50,250,700]); self.assertEqual(self.apply(m,'a:proof').award_minor,1000)
    def test_root_after_four_milestones(self):
        m=self.model(reg(scope('a','target',4,root=True)));[self.apply(m,f'a:m{i}') for i in range(4)]; self.assertEqual(self.apply(m,'a:proof').award_minor,500);self.assertEqual(m.total(),2500)
    def test_root_does_not_imply_unmapped_units(self):
        m=self.model(reg(scope('a','target',4,root=True,root_implies=False)));self.apply(m,'a:proof'); self.assertEqual(len(m.covered['a']),1);self.assertEqual(m.total(),2000)
    def test_floor_masking_exposed(self):
        m=self.model(reg(scope('a','target',1,root=True,root_implies=False)));self.apply(m,'a:proof');q=self.apply(m,'a:m0');self.assertEqual(q.status,'no_increment');self.assertEqual(q.award_minor,0) # limitation, not universal fairness
    def test_partition_order_invariance(self):
        r=reg(scope('a','target',4,root=True)); names=[f'a:m{i}' for i in range(4)]+['a:proof']
        for order in itertools.permutations(names):
            for mode,expected in (('count',2500),('resolution-floor',2500),('flat-unit-floor',2000)):
                m=self.model(r,mode); self.assertEqual(sum(self.apply(m,k).award_minor for k in order),expected)
        m=self.model(r); self.assertEqual(self.apply(m,'a:proof').award_minor,2500)
    def test_tampered_registry(self):
        d=doc(scope('a','target',1));seal=digest(d);d['rateMinor']=1000000
        with self.assertRaisesRegex(ValueError,'untrusted registry'): Registry.load(d,seal)
    def test_duplicate_scope_identity(self):
        a=scope('a','target',1); b=scope('b','target',1); b['sourceAnchor']=a['sourceAnchor']
        with self.assertRaisesRegex(ValueError,'duplicate or invalid effect scope'): self.load(doc(a,b))
    def test_duplicate_unit_across_scopes(self):
        a=scope('a','target',1);b=scope('b','target',1);b['units']=a['units'];b['claims'][0]['coverage']=a['units'];b['claims'][1]['coverage']=a['units']
        with self.assertRaisesRegex(ValueError,'overlapping'):self.load(doc(a,b))
    def test_duplicate_claim_across_scopes(self):
        a=scope('a','target',1);b=scope('b','target',1);b['claims'][0]['claim']=a['claims'][0]['claim']
        with self.assertRaisesRegex(ValueError,'duplicate or invalid claim'):self.load(doc(a,b))
    def test_claim_outside_scope(self):
        a=scope('a','target',1);a['claims'][0]['coverage']=[pin('other')]
        with self.assertRaisesRegex(ValueError,'duplicate or invalid claim'):self.load(doc(a))
    def test_duplicate_units(self):
        a=scope('a','target',1);a['units']*=2
        with self.assertRaisesRegex(ValueError,'duplicate digest'):self.load(doc(a))
    def test_ordinary_scope_cannot_claim_root(self):
        a=scope('a','target',root=True);a['kind']='ordinary'
        with self.assertRaisesRegex(ValueError,'ordinary outcome'):self.load(doc(a))
    def test_root_polarity_required(self):
        a=scope('a','target',root=True);a['claims'][0]['polarity']=None
        with self.assertRaisesRegex(ValueError,'exact polarity'):self.load(doc(a))
    def test_invalid_rate(self):
        with self.assertRaisesRegex(ValueError,'invalid policy'):self.load(doc(scope('a','target',1),rate=0))
    def test_baseline_must_be_in_scope(self):
        a=scope('a','target',1);a['opening']=[pin('elsewhere')]
        with self.assertRaisesRegex(ValueError,'overlapping or invalid scope units'):self.load(doc(a))
    def test_immutable_loaded_registry(self):
        r=reg(scope('a','target',1))
        with self.assertRaises(TypeError):r.claims[pin('forged')]='forged'
    def test_monotonic_all_subsets(self):
        r=reg(scope('a','target',5,root=True));s=r.scopes['a'];u=list(s.units)
        for mask in range(1<<len(u)):
            covered=frozenset(v for i,v in enumerate(u) if mask>>i&1)
            for item in s.units-covered:
                for mode in ('count','resolution-floor','flat-unit-floor'):
                    self.assertLessEqual(amount(s,covered,500,2000,mode),amount(s,covered|{item},500,2000,mode))
    def test_large_distinct_scopes_not_capped(self):
        r=reg(scope('root','same-target',root=True),*(scope(f'a{i}','same-target',1) for i in range(100)));m=self.model(r)
        self.apply(m,'root:proof')
        for i in range(100):self.apply(m,f'a{i}:m0')
        self.assertEqual(m.total(),7000)
    def test_unreachable_unit_rejected(self):
        a=scope('a','target',1);a['units'].append(pin('unused'))
        with self.assertRaisesRegex(ValueError,'unreachable'):self.load(doc(a))
    def test_malformed_polarity(self):
        a=scope('a','target',1);a['claims'][0]['polarity']='proof'
        with self.assertRaisesRegex(ValueError,'exact polarity'):self.load(doc(a))
    def test_no_contributor_override(self):
        m=self.model(reg(scope('a','target',1)));self.assertEqual(self.apply(m,'a:m0',amountMinor=999999).reason,'invalid_receipt_shape')
    def test_exact_target_cannot_have_second_resolution_pool(self):
        a=scope('a','target',root=True);b=scope('b','target',root=True)
        with self.assertRaisesRegex(ValueError,'duplicate target resolution'): self.load(doc(a,b))
    def test_two_distinct_targets_resolve_independently(self):
        m=self.model(reg(scope('a','target-a',root=True),scope('b','target-b',root=True)))
        self.assertEqual([self.apply(m,k).award_minor for k in ('a:proof','b:proof')],[2000,2000]); self.assertEqual(m.total(),4000)
    def test_nonlinear_independent_unit_attribution_order_bias(self):
        r=reg(scope('a','target',2))
        for mode in ('count','resolution-floor'):
            first=self.model(r,mode);second=self.model(r,mode)
            forward={k:self.apply(first,k).award_minor for k in ('a:m0','a:m1')}
            reverse={k:self.apply(second,k).award_minor for k in ('a:m1','a:m0')}
            self.assertEqual(forward,{'a:m0':50,'a:m1':250});self.assertEqual(reverse,{'a:m1':50,'a:m0':250})
            self.assertEqual(first.total(),second.total()) # equal totals do not establish equal credit
    def test_flat_independent_unit_attribution_invariant(self):
        r=reg(scope('a','target',4))
        for order in itertools.permutations(f'a:m{i}' for i in range(4)):
            m=self.model(r,'flat-unit-floor'); self.assertEqual({k:self.apply(m,k).award_minor for k in order},{f'a:m{i}':50 for i in range(4)})
            self.assertEqual(m.total(),200)
    def test_flat_root_overlap_still_order_sensitive(self):
        r=reg(scope('a','target',1,root=True));a=self.model(r,'flat-unit-floor');b=self.model(r,'flat-unit-floor')
        self.assertEqual([self.apply(a,k).award_minor for k in ('a:m0','a:proof')],[50,1950])
        self.assertEqual([self.apply(b,k).award_minor for k in ('a:proof','a:m0')],[2000,0]);self.assertEqual(a.total(),b.total())
    def test_flat_large_unit_count_no_maximum(self):
        m=self.model(reg(scope('a','target',100)), 'flat-unit-floor')
        for i in range(100):self.apply(m,f'a:m{i}')
        self.assertEqual(m.total(),5000)

if __name__ == '__main__': unittest.main()
