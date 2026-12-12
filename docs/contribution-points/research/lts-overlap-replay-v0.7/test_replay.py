import unittest,random,copy,itertools,json
from pathlib import Path
from replay import fixture_replay as run, GATES, FLAGS
from fixtures import scope,event,length,doc,example,commitment
from historical import inventory,cohort

def outcome():return doc([scope('a')],[event('a1','a',1)])
def measured():return doc([scope('shortening',kind='length')],[length('m1',1,1000,800),length('m2',2,800,600)])
def total(d):return run(d)['complete_hypothetical_total_minor']
def amounts(d):return {r['work']:r['hypothetical_minor'] for r in run(d)['results']}
def reasons(d,k):return run(d)['scope_reasons'][k]

class Replay(unittest.TestCase):
    def test_example(self): self.assertEqual(total(example()),2300)
    def test_same_work_multiple_categories_and_placements(self):
        x=run(example());r=[a for a in x['results'] if a['work']=='work:lemma-original'][0];self.assertEqual(r['observation_ids'],['lemma-original','lemma-refile']);self.assertEqual(r['hypothetical_minor'],1000)
    def test_redundant_placement_no_increment(self):self.assertEqual(amounts(example())['work:redundant-placement'],0)
    def test_separate_verified_transfer(self):self.assertEqual(amounts(example())['work:actual-use'],300)
    def test_joint_pool_conserved(self):
        r=next(r for r in run(example())['results'] if r['work']=='work:lemma-original');self.assertEqual(r['allocation'],{'person:alice':500,'person:bob':500})
    def test_protected_legacy_cross_store_once(self):self.assertEqual(run(example())['preserved_legacy'],[commitment()])
    def test_prior_same_purpose_holds(self):
        d=example();d['credit_sources'][0]['rows'][0]['purpose']='same';d['credit_sources'][1]['rows'][0]['purpose']='same';x=run(d);self.assertIsNone(x['complete_hypothetical_total_minor']);self.assertEqual(x['preserved_legacy'][0]['amount'],275);self.assertIsNone(x['scope_totals_minor']['lemma']);self.assertEqual(x['scope_totals_minor']['shortening'],1000)
    def test_distinct_legacy_never_subtracted(self):self.assertEqual(total(example()),2300)
    def test_missing_credit_store(self):
        d=example();d['credit_sources'].pop();self.assertEqual(run(d)['pending_scope_count'],3)
    def test_missing_obligation_counterpart(self):
        d=example();d['credit_sources'][1]['rows']=[];self.assertIn('credit_inventory_mismatch',reasons(d,'lemma'));self.assertEqual(len(run(d)['retained_credit_observations']),1)
    def test_credit_amount_conflict(self):
        d=example();d['credit_sources'][1]['rows'][0]['amount']+=1;x=run(d);self.assertIn('credit_payload_mismatch',x['scope_reasons']['lemma']);self.assertEqual(x['preserved_legacy'],[]);self.assertEqual(len(x['retained_credit_observations']),2)
    def test_cut_conflict_no_reconciled_projection(self):
        d=example();d['credit_sources'][1]['cut']='different';x=run(d);self.assertEqual(x['pending_scope_count'],3);self.assertEqual(x['preserved_legacy'],[])
    def test_incomplete_partition(self):
        d=outcome();d['credit_sources'][1]['complete']=False;self.assertIsNone(total(d))
    def test_unexpected_credit_obligation(self):
        d=example();d['credit_inventory']=[];self.assertIn('unexpected_credit_obligation',reasons(d,'lemma'))
    def test_duplicate_credit_retry(self):
        d=example();d['credit_sources'][0]['rows']*=2;self.assertEqual(run(d),run(example()))
    def test_conflicting_store_retry_deterministic(self):
        d=example();r=copy.deepcopy(d['credit_sources'][0]['rows'][0]);r['amount']+=1;d['credit_sources'][0]['rows'].append(r);x=run(d);self.assertIsNone(x['scope_totals_minor']['lemma']);self.assertEqual(x['preserved_legacy'],[]);d['credit_sources'][0]['rows'].reverse();self.assertEqual(run(d),x)
    def test_same_receipt_conflicting_scope(self):
        d=doc([scope('a'),scope('b')],[event('a1','a',1,receipt='receipt:shared'),event('b1','b',2,receipt='receipt:shared')]);self.assertEqual(run(d)['pending_scope_count'],2)
    def test_unknown_overlap_both_held_unrelated_unaffected(self):
        d=example();d['possible_overlap']=[dict(left='lemma',right='transfer',evidence='candidate:1')];x=run(d);self.assertIsNone(x['scope_totals_minor']['lemma']);self.assertIsNone(x['scope_totals_minor']['transfer']);self.assertEqual(x['scope_totals_minor']['shortening'],1000);self.assertIsNone(x['complete_hypothetical_total_minor'])
    def test_overlap_chain_no_heuristic_union(self):
        d=doc([scope('a'),scope('b'),scope('c')],[event(k+'1',k,i+1) for i,k in enumerate('abc')],overlap=[dict(left='a',right='b',evidence='ab'),dict(left='b',right='c',evidence='bc')]);x=run(d);self.assertEqual(x['pending_scope_count'],3);self.assertEqual(len(x['scope_totals_minor']),3)
    def test_no_cap_500_distinct_effects(self):
        s=[scope('s'+str(i),rate=2000) for i in range(500)];e=[event('e'+str(i),s[i]['id'],i+1) for i in range(500)];self.assertEqual(total(doc(s,e)),1000000)
    def test_cross_problem_same_benefit_rejected(self):
        s=[scope('a'),scope('b',problem='other')];s[1]['benefit_key']=s[0]['benefit_key'];self.assertRaises(ValueError,run,doc(s,[]))
    def test_duplicate_alias_rejected(self):
        d=outcome();d['scopes'].append(scope('b',aliases=['a']));self.assertRaises(ValueError,run,d)
    def test_wrong_category_rejected(self):
        d=outcome();d['events'][0]['category']='E01';self.assertRaises(ValueError,run,d)
    def test_unknown_event_alias_rejected(self):
        d=outcome();d['events'][0]['alias']='new';self.assertRaises(ValueError,run,d)
    def test_caller_amount_rejected(self):
        d=outcome();d['events'][0]['amount']=2000;self.assertRaises(ValueError,run,d)
    def test_live_mode_rejected(self):
        d=outcome();d['mode']='production';self.assertRaises(ValueError,run,d)
    def test_all_missing_gates_hold(self):
        for g in GATES:
            with self.subTest(gate=g):
                d=outcome();del d['scopes'][0]['gates'][g];self.assertIsNone(total(d));self.assertIn('unresolved_'+g,reasons(d,'a'))
    def test_false_gate_not_denial(self):
        d=outcome();d['scopes'][0]['gates']['benefit_verified']=False;self.assertIsNone(total(d))
    def test_unknown_opening_coverage(self):
        d=outcome();d['scopes'][0]['opening']['covered']=None;self.assertIsNone(total(d))
    def test_already_covered_outcome(self):
        d=outcome();d['scopes'][0]['opening'].update(covered=True,polarity='effect');self.assertEqual(total(d),0)
    def test_unpriced_outcome(self):
        d=outcome();d['scopes'][0]['opening']['rate']=None;self.assertIsNone(total(d))
    def test_contradictory_polarity_holds(self):
        d=doc([scope('a',cats=['A01'])],[event('a1','a',1,category='A01',polarity='proof'),event('a2','a',2,category='A01',polarity='disproof')]);self.assertIsNone(total(d))
    def test_earlier_unresolved_competition_holds(self):
        d=outcome();d['events'][0]['ordinal']=2;d['events'].append(event('a0','a',1,disposition='unresolved'));self.assertIsNone(total(d))
    def test_same_ordinal_competitors_hold(self):
        d=outcome();d['events'].append(event('a2','a',1));self.assertIn('ambiguous_priority',reasons(d,'a'))
    def test_earlier_excluded_verified_fixture(self):
        d=outcome();d['events'][0]['ordinal']=2;d['events'].append(event('a0','a',1,disposition='excluded'));self.assertEqual(amounts(d),{'work:a0':0,'work:a1':300})
    def test_retry_exact_idempotent(self):
        d=example();d['events']*=2;self.assertEqual(run(d),run(example()))
    def test_conflicting_observation_id(self):
        d=outcome();e=copy.deepcopy(d['events'][0]);e['ordinal']=2;d['events'].append(e);self.assertRaises(ValueError,run,d)
    def test_conflicting_same_work_ownership(self):
        d=example();d['events'][1]['beneficiaries']=['person:other'];self.assertIsNone(run(d)['scope_totals_minor']['lemma'])
    def test_missing_owner(self):
        d=outcome();d['events'][0]['beneficiaries']=[];self.assertRaises(ValueError,run,d)
    def test_duplicate_owner(self):
        d=outcome();d['events'][0]['beneficiaries']*=2;self.assertRaises(ValueError,run,d)
    def test_allocation_granularity(self):
        d=outcome();d['scopes'][0]['opening']['rate']=50;d['events'][0]['beneficiaries']=sorted('person:'+str(i) for i in range(51));self.assertIn('ownership_granularity',reasons(d,'a'))
    def test_missing_dependency_work(self):
        d=example();d['scopes'][1]['deps'][0]['work']='not-observed';self.assertIn('upstream_exact_work_not_verified',reasons(d,'transfer'))
    def test_nonprior_dependency(self):
        d=example();d['events'][3]['ordinal']=1;self.assertIn('upstream_work_not_prior',reasons(d,'transfer'))
    def test_excluded_source_not_dependency_evidence(self):
        d=example();d['events'][0]['disposition']=d['events'][1]['disposition']='excluded';self.assertIn('upstream_exact_work_not_verified',reasons(d,'transfer'))
    def test_cycle_rejected(self):
        d=example();d['scopes'][0]['deps']=[dict(scope='transfer',work='work:actual-use')];self.assertRaises(ValueError,run,d)
    def test_two_step_cumulative(self):self.assertEqual(amounts(measured()),{'work:m1':300,'work:m2':700})
    def test_direct_and_split_same_total(self):self.assertEqual(total(measured()),total(doc([scope('shortening',kind='length')],[length('direct',1,1000,600)])))
    def test_missing_anchor_hold(self):
        d=measured();d['scopes'][0]['opening']['anchor']=None;self.assertIsNone(total(d))
    def test_incumbent_chain_mismatch_hold_entire_scope(self):
        d=measured();d['events'][1]['old']=1000;self.assertEqual(list(amounts(d).values()),[None,None])
    def test_unqualified_length_gate_hold(self):
        d=measured();d['events'][1]['new']=790;self.assertIsNone(total(d))
    def test_degraded_incumbent_does_not_reset_low_water(self):
        d=doc([scope('shortening',kind='length',anchor=1000,best=600,incumbent=900)],[length('return',1,900,700)]);self.assertEqual(total(d),0)
    def test_improvement_beyond_old_frontier(self):
        d=doc([scope('shortening',kind='length',anchor=1000,best=600,incumbent=900)],[length('better',1,900,400)]);self.assertEqual(total(d),1000)
    def test_unpriced_exceptional_pending_no_cap(self):
        d=measured();d['events'][1]['new']=199;self.assertIsNone(total(d));self.assertIn('unpriced_exceptional',reasons(d,'shortening'))
    def test_earlier_exceptional_pending(self):
        d=doc([scope('shortening',kind='length',anchor=1000,best=150,incumbent=150)],[length('better',1,150,100)]);self.assertIsNone(total(d))
    def test_flags_never_post(self):
        for x in [run(example()),*run(example())['results']]:
            for k,v in FLAGS.items():self.assertEqual(x[k],v)
    def test_permutation_and_retry_invariance(self):
        base=example();x=run(base)
        for seed in range(250):
            r=random.Random(seed);d=copy.deepcopy(base);r.shuffle(d['scopes']);r.shuffle(d['events']);r.shuffle(d['credit_sources']);r.shuffle(d['credit_inventory']);d['events'].append(copy.deepcopy(d['events'][0]));self.assertEqual(run(d),x)
    def test_immutable_inputs(self):
        d=example();old=copy.deepcopy(d);run(d);self.assertEqual(d,old)
    def test_random_monotone_chains_conserve(self):
        from v05_scoring import curve
        for seed in range(200):
            rng=random.Random(seed);a=10000;old=a;e=[]
            while old>2500 and len(e)<12:
                new=max(2200,old-rng.randint((old+19)//20,old//5));e.append(length('m'+str(len(e)),len(e)+1,old,new));old=new
            self.assertEqual(total(doc([scope('shortening',kind='length',anchor=a,best=a,incumbent=a)],e)),curve(a,old,family='E01'))

class Historical(unittest.TestCase):
    def test_exact_three_pairs(self):
        h,_=inventory();self.assertEqual([(r['before_chars'],r['after_chars']) for r in h],[(7341,1246),(1339,1246),(1339,1246)])
    def test_removed_helpers(self):
        h,_=inventory();self.assertEqual([r['removed_public_theorem_count'] for r in h],[19,4,4])
    def test_same_candidate_overlap_not_aggregate(self):
        _,o=inventory();self.assertEqual(o['normalized_replacement_body_groups'],1);self.assertEqual(o['normalized_H2_statement_groups'],1);self.assertIsNone(o['aggregate_conditional_minor'])
    def test_exact_local_quotes_only(self):
        h,_=inventory();self.assertEqual([r['local_immediate_predecessor_scenario_minor'] for r in h],[None,50,50]);self.assertTrue(all(r['entitlement_minor'] is None for r in h))
    def test_retained_census(self):
        h,p=cohort();self.assertEqual(len(h),65);self.assertEqual(sum(r['source_kind']=='retained_batch_report' for r in h),64);self.assertEqual(len(p),23)
    def test_priority_refs_not_denials(self):
        _,p=cohort();self.assertEqual(len({r['earlier_pr'] for r in p}),23);self.assertTrue(all(r['disposition']=='unresolved_prior_work_history' for r in p))
    def test_A_pending_credit_kept_separate_from_acceptance(self):
        h,_=cohort();r=next(r for r in h if r['reported_reason']=='trusted_caller_required');self.assertEqual(r['reported_disposition'],'pending');self.assertIn('landed_and_reported_kernel_accepted',r['stage'])
    def test_no_historical_entitlement(self):
        h,_=cohort();self.assertTrue(all(r['entitlement_minor'] is None and r['actual_awards']==0 and not r['posting_authorized'] for r in h))
if __name__=='__main__':unittest.main()
