import unittest,random,json
from copy import deepcopy
from admission import admit,replay,ROLES,MAX_BYTES
from fixtures import data,raw,bundle,sign,h,successor
from v05_scoring import canonical,digest

def row(d,role,scope):return next(x for x in d[role] if x['scope']==scope)
def work(r,w):return next(x for x in r['works'] if x['work']==w)

def resign(doc,role):
    p=doc['partitions'][role]['payload'];doc['partitions'][role]=sign(p,role)
    root=doc['root']['payload'];root['commitments'][role]=digest(doc['partitions'][role]);doc['root']=sign(root,'coordinator');return canonical(doc)

def amended(d,old):return raw(d,sequence=2,previous=admit(old)['digest'],closing='2026-12-08T00:00:00Z',snapshot='test-cut-2')

class AdmissionTests(unittest.TestCase):
    def test_baseline(self):
        a=admit(raw());self.assertEqual(len(a['coverage']),9);self.assertEqual(len(a['missing']),0)
    def test_signature_tamper(self):
        d=bundle();d['root']['signature']='00'*64
        with self.assertRaises(ValueError):admit(canonical(d))
    def test_row_mutation(self):
        d=bundle();d['partitions']['checker']['payload']['rows'][0]['verdict']='withdrawn'
        with self.assertRaises(ValueError):admit(canonical(d))
    def test_recommit_without_source_signature(self):
        d=bundle();d['partitions']['checker']['payload']['rows'][0]['verdict']='withdrawn';r=d['root']['payload'];r['commitments']['checker']=digest(d['partitions']['checker']);d['root']=sign(r,'coordinator')
        with self.assertRaisesRegex(ValueError,'signature'):admit(canonical(d))
    def test_role_impersonation(self):
        d=bundle();d['partitions']['checker']=sign(d['partitions']['checker']['payload'],'ownership');r=d['root']['payload'];r['commitments']['checker']=digest(d['partitions']['checker']);d['root']=sign(r,'coordinator')
        with self.assertRaisesRegex(ValueError,'signature'):admit(canonical(d))
    def test_mixed_cut(self):
        d=bundle();d['partitions']['pg']['payload']['closing']='2026-12-06T00:00:00Z'
        with self.assertRaisesRegex(ValueError,'mixed source cuts'):admit(resign(d,'pg'))
    def test_mix_snapshots(self):
        d=bundle();d['partitions']['checker']=bundle(snapshot='other')['partitions']['checker'];r=d['root']['payload'];r['commitments']['checker']=digest(d['partitions']['checker']);d['root']=sign(r,'coordinator')
        with self.assertRaisesRegex(ValueError,'mixed source cuts'):admit(canonical(d))
    def test_row_count(self):
        d=bundle();d['partitions']['pg']['payload']['row_count']=0
        with self.assertRaisesRegex(ValueError,'census'):admit(resign(d,'pg'))
    def test_extra_scope(self):
        d=bundle();d['partitions']['pg']['payload']['rows'][0]['scope']='other'
        with self.assertRaisesRegex(ValueError,'out-of-scope'):admit(resign(d,'pg'))
    def test_duplicate_key(self):
        with self.assertRaises(ValueError):admit(b'{"root":{},"root":{},"partitions":{}}')
    def test_size_bound(self):
        with self.assertRaises(ValueError):admit(b' '* (MAX_BYTES+1))
    def test_bad_mode(self):
        d=bundle();r=d['root']['payload'];r['mode']='production';d['root']=sign(r,'coordinator')
        with self.assertRaisesRegex(ValueError,'nonfixture'):admit(canonical(d))
    def test_missing_all_partitions(self):
        r=replay(raw(missing=ROLES));self.assertTrue(all(v is None for v in r['scope_totals_minor'].values()));self.assertIsNone(r['complete_hypothetical_total_minor'])
    def test_each_missing_partition(self):
        for p in ROLES:
            with self.subTest(p=p):
                r=replay(raw(missing=(p,)));self.assertIn(p,r['missing_partitions']);self.assertTrue(all(v is None for v in r['scope_totals_minor'].values()))
    def test_incomplete_scope(self):
        r=replay(raw(coverage={'pg':['lemma','partial','shorten']}));self.assertIsNone(r['scope_totals_minor']['transfer']);self.assertEqual(r['scope_totals_minor']['partial'],1000);self.assertEqual(r['preserved_legacy'],[])
    def test_unknown_partition(self):
        d=bundle();d['partitions']['extra']={}
        with self.assertRaises(ValueError):admit(canonical(d))
    def test_cut_semantics(self):
        d=bundle();r=d['root']['payload'];r['opening']='2026-12-03T00:00:00Z';d['root']=sign(r,'coordinator')
        with self.assertRaises(ValueError):admit(canonical(d))
    def test_postcut_verification(self):
        d=data();d['checker'][0]['recorded_at']='2026-12-07T00:00:00Z'
        with self.assertRaisesRegex(ValueError,'chronology'):replay(raw(d))
    def test_preopening_ingress(self):
        d=data();d['ingress'][0]['admitted_at']='2026-12-03T23:59:59Z'
        with self.assertRaisesRegex(ValueError,'interval'):replay(raw(d))
    def test_clock_inversion(self):
        d=data();d['checker'][0]['verified_at']='2026-12-04T00:59:59Z'
        with self.assertRaisesRegex(ValueError,'chronology'):replay(raw(d))
    def test_wrong_order(self):
        d=data();d['ingress'][0]['ordinal']=5
        with self.assertRaisesRegex(ValueError,'admission order'):replay(raw(d))
    def test_tied_ordinal(self):
        d=data();d['ingress'][1]['ordinal']=1
        with self.assertRaisesRegex(ValueError,'ambiguous'):replay(raw(d))
    def test_checker_rebound(self):
        for field in ('artifact','receipt','context','scope'):
            with self.subTest(field=field):
                d=data();d['checker'][0][field]=h('different') if field in ('artifact','context') else 'partial'
                with self.assertRaises(ValueError):replay(raw(d))
    def test_owner_rebound(self):
        d=data();d['ownership'][0]['artifact']=h('other')
        with self.assertRaisesRegex(ValueError,'ownership rebound'):replay(raw(d))
    def test_missing_checker_complete_partition(self):
        d=data();d['checker'].pop(0);r=replay(raw(d));self.assertIn('missing_checker_receipt',work(r,'w1')['evidence']['reasons']);self.assertIsNone(r['scope_totals_minor']['transfer'])
    def test_checker_orphan(self):
        d=data();d['checker'][0]['work']='orphan'
        with self.assertRaisesRegex(ValueError,'orphan'):replay(raw(d))
    def test_duplicate_receipt(self):
        d=data();d['ingress'][1]['receipt']=d['ingress'][0]['receipt']
        with self.assertRaisesRegex(ValueError,'receipt rebound'):replay(raw(d))
    def test_origin_duplicate(self):
        d=data();d['ingress'].append(dict(d['ingress'][0],work='alias',receipt='alias',ordinal=5,admitted_at='2026-12-04T05:00:00Z'))
        with self.assertRaisesRegex(ValueError,'duplicate origin'):replay(raw(d))
    def test_distinct_benefit_same_origin(self):
        d=data();d['ingress'][2]['origin_work']=d['ingress'][0]['origin_work'];self.assertEqual(work(replay(raw(d)),'w3')['hypothetical_minor'],300)
    def test_conflicting_retry(self):
        d=data();d['ingress'].append(dict(d['ingress'][0],ordinal=7))
        with self.assertRaisesRegex(ValueError,'conflicting immutable'):replay(raw(d))
    def test_identical_retries(self):
        d=data();[d[k].extend(deepcopy(d[k])) for k in ROLES];a=replay(raw(d));b=replay(raw());self.assertEqual(a['scope_totals_minor'],b['scope_totals_minor']);self.assertEqual(a['works'],b['works']);self.assertEqual(len(a['preserved_legacy']),1)
    def test_100_permutations(self):
        rng=random.Random(3108);base=replay(raw());
        for _ in range(100):
            d=data();[rng.shuffle(v) for v in d.values()];r=replay(raw(d));self.assertEqual(r['works'],base['works']);self.assertEqual(r['scope_totals_minor'],base['scope_totals_minor'])

class ReplayTests(unittest.TestCase):
    def test_separate_price(self):
        r=replay(raw());self.assertEqual(work(r,'w1')['evidence']['state'],'verified_fixture');self.assertIsNone(work(r,'w1')['hypothetical_minor']);self.assertEqual(work(r,'w3')['hypothetical_minor'],300);self.assertEqual(work(r,'w3')['allocation'],{'alice':150,'bob':150});self.assertIsNone(r['complete_hypothetical_total_minor'])
    def test_unpriced_source_missing_policy(self):
        d=data();d['policy'].pop(0);r=replay(raw(d));self.assertEqual(work(r,'w3')['hypothetical_minor'],300)
    def test_source_missing_ownership(self):
        d=data();d['ownership'].pop(0);r=replay(raw(d));self.assertEqual(work(r,'w3')['hypothetical_minor'],300);self.assertIn('missing_ownership',work(r,'w1')['pricing_reasons'])
    def test_source_missing_credit(self):
        r=replay(raw(coverage={'pg':['partial','shorten','transfer']}));self.assertEqual(work(r,'w3')['hypothetical_minor'],300)
    def test_second_source_required(self):
        d=data();d['checker'][1]['verdict']='withdrawn';r=replay(raw(d));self.assertIsNone(work(r,'w3')['hypothetical_minor']);self.assertIn('unverified_or_nonprior_source',work(r,'w3')['evidence']['reasons'])
    def test_nonprior_source(self):
        d=data();d['ingress'][0]['sources']=['w3'];r=replay(raw(d));self.assertIsNone(work(r,'w3')['hypothetical_minor'])
    def test_unknown_source(self):
        d=data();d['ingress'][2]['sources']=['other'];self.assertIsNone(work(replay(raw(d)),'w3')['hypothetical_minor'])
    def test_source_recorded_after_use(self):
        d=data();d['checker'][0]['recorded_at']='2026-12-04T03:01:00Z';r=replay(raw(d));self.assertIn('source_not_verified_before_use',work(r,'w3')['evidence']['reasons'])
    def test_missing_removed_helper(self):
        d=data();row(d,'preservation','shorten')['removed_evidence']=[];r=replay(raw(d));self.assertIn('functional_preservation_unresolved',work(r,'w4')['evidence']['reasons'])
    def test_lost_helper(self):
        d=data();row(d,'preservation','shorten')['removed_evidence'][0]['disposition']='lost';self.assertIsNone(work(replay(raw(d)),'w4')['hypothetical_minor'])
    def test_unknown_helper(self):
        d=data();row(d,'preservation','shorten')['removed_evidence'][0]['disposition']='unknown';self.assertIsNone(work(replay(raw(d)),'w4')['hypothetical_minor'])
    def test_verified_nonmaterial_helper(self):
        d=data();row(d,'preservation','shorten')['removed_evidence'][0]['disposition']='verified_nonmaterial';self.assertEqual(work(replay(raw(d)),'w4')['hypothetical_minor'],300)
    def test_unbound_helper(self):
        d=data();row(d,'preservation','shorten')['removed_evidence'][0]['declaration']='fake'
        with self.assertRaises(ValueError):replay(raw(d))
    def test_missing_independent_benefit(self):
        d=data();row(d,'preservation','shorten')['independent_benefit']=False;self.assertIsNone(work(replay(raw(d)),'w4')['hypothetical_minor'])
    def test_noncomparable(self):
        d=data();row(d,'preservation','shorten')['comparable_context']=False;self.assertIsNone(work(replay(raw(d)),'w4')['hypothetical_minor'])
    def test_measurement_rebound(self):
        d=data();row(d,'ingress','shorten')['new_chars']=400
        with self.assertRaisesRegex(ValueError,'preservation rebound'):replay(raw(d))
    def test_wrong_incumbent_blob(self):
        d=data();row(d,'registry','shorten')['incumbent_blob']=h('else');r=replay(raw(d));self.assertIn('incumbent_chain_or_gate_mismatch',work(r,'w4')['evidence']['reasons'])
    def test_wrong_incumbent_length(self):
        d=data();row(d,'registry','shorten')['incumbent']=1200;r=replay(raw(d));self.assertIsNone(work(r,'w4')['hypothetical_minor'])
    def test_exceptional_unpriced(self):
        d=data();row(d,'ingress','shorten')['new_chars']=100;row(d,'preservation','shorten')['new_chars']=100;r=replay(raw(d));self.assertEqual(work(r,'w4')['evidence']['state'],'verified_fixture');self.assertIn('unpriced_exceptional',work(r,'w4')['pricing_reasons']);self.assertIsNone(work(r,'w4')['hypothetical_minor'])
    def test_overlap_unresolved(self):
        d=data();row(d,'registry','shorten')['overlap_resolved']=False;self.assertIsNone(work(replay(raw(d)),'w4')['hypothetical_minor'])
    def test_duplicate_canonical_benefit(self):
        d=data();d['registry'][1]['benefit']=d['registry'][0]['benefit']
        with self.assertRaisesRegex(ValueError,'duplicate canonical'):replay(raw(d))
    def test_independent_legacy(self):
        r=replay(raw());self.assertEqual(len(r['preserved_legacy']),1);self.assertEqual(r['preserved_legacy'][0]['amount'],275);self.assertEqual(work(r,'w3')['hypothetical_minor'],300)
    def test_missing_expected_credit(self):
        d=data();d['pg']=[];r=replay(raw(d));self.assertIn('credit_inventory_mismatch',work(r,'w3')['pricing_reasons']);self.assertIsNone(work(r,'w3')['hypothetical_minor'])
    def test_credit_conflict(self):
        d=data();d['pg'][0]['amount']=999;r=replay(raw(d));self.assertIn('credit_payload_mismatch',work(r,'w3')['pricing_reasons']);self.assertEqual(len(r['retained_credit_observations']),2)
    def test_same_purpose_credit(self):
        d=data();d['pg'][0]['purpose']='same';d['kv'][0]['purpose']='same';self.assertIsNone(work(replay(raw(d)),'w3')['hypothetical_minor'])
    def test_unexpected_credit(self):
        d=data();d['credit_inventory']=[];r=replay(raw(d));self.assertIn('unexpected_credit_obligation',work(r,'w3')['pricing_reasons'])
    def test_policy_injection(self):
        d=data();d['policy'][0]['rate']=10**9
        with self.assertRaisesRegex(ValueError,'invalid rate'):replay(raw(d))
    def test_per_scope_price_override(self):
        d=data();row(d,'registry','partial')['category']='A04';row(d,'policy','partial')['category']='A04'
        with self.assertRaisesRegex(ValueError,'per-scope'):replay(raw(d))
    def test_duplicate_owners(self):
        d=data();row(d,'ownership','transfer')['beneficiaries']=['alice','alice']
        with self.assertRaises(ValueError):replay(raw(d))
    def test_prior_coverage_not_paid_again(self):
        d=data();row(d,'registry','partial').update(opening_covered=True,opening_polarity='effect');r=replay(raw(d));self.assertEqual(work(r,'w2')['hypothetical_minor'],0)
    def test_contradictory_outcome(self):
        d=data();row(d,'registry','partial').update(category='A01',opening_covered=True,opening_polarity='proof');row(d,'ingress','partial')['polarity']='disproof';row(d,'policy','partial')['category']='A01';r=replay(raw(d));self.assertIn('contradictory_outcome',work(r,'w2')['evidence']['reasons']);self.assertIsNone(work(r,'w3')['hypothetical_minor'])
    def test_landing_priority_separate(self):
        d=data();i=row(d,'ingress','shorten');c=row(d,'checker','shorten');p=row(d,'preservation','shorten');o=row(d,'ownership','shorten')
        # Earlier ingress is landed second; actual accepted history 1000->800->600.
        i.update(ordinal=4,admitted_at='2026-12-04T04:00:00Z',old_blob=h('other-work'),old_chars=800,new_chars=600)
        c.update(landing_ordinal=5,verified_at='2026-12-04T05:10:00Z',landed_at='2026-12-04T05:10:30Z',recorded_at='2026-12-04T05:11:00Z')
        p.update(old_blob=h('other-work'),old_chars=800,new_chars=600)
        d['ingress'].append(dict(i,work='w5',origin_work='origin-w5',receipt='receipt-w5',artifact=h('other-work'),ordinal=5,admitted_at='2026-12-04T04:01:00Z',old_blob=h('old'),old_chars=1000,new_chars=800))
        d['checker'].append(dict(c,work='w5',receipt='receipt-w5',artifact=h('other-work'),landing_ordinal=4,verified_at='2026-12-04T04:10:00Z',landed_at='2026-12-04T04:10:30Z',recorded_at='2026-12-04T04:11:00Z'))
        d['preservation'].append(dict(p,work='w5',old_blob=h('old'),new_blob=h('other-work'),old_chars=1000,new_chars=800));d['ownership'].append(dict(o,work='w5',artifact=h('other-work')))
        r=replay(raw(d));self.assertEqual(work(r,'w4')['evidence']['state'],'verified_fixture');self.assertEqual(work(r,'w5')['evidence']['state'],'verified_fixture');self.assertIn('admission_landing_priority_unresolved',work(r,'w4')['pricing_reasons']);self.assertIsNone(r['scope_totals_minor']['shorten'])
    def test_landing_order_conflict(self):
        d=data();d['checker'][1]['landing_ordinal']=1
        with self.assertRaisesRegex(ValueError,'ambiguous landing'):replay(raw(d))
    def test_landing_before_verification(self):
        d=data();d['checker'][0]['landed_at']='2026-12-04T01:09:00Z'
        with self.assertRaisesRegex(ValueError,'landing chronology'):replay(raw(d))
    def test_no_problem_cap(self):
        base=data();d={k:[] for k in ROLES};p='partial'
        for n in range(500):
            s=f's{n:03}';w=f'w{n:03}';a=h(w);ct=h(s)
            d['registry'].append(dict(row(base,'registry',p),scope=s,benefit='benefit-'+s,context=ct))
            d['ingress'].append(dict(row(base,'ingress',p),scope=s,work=w,origin_work='origin-'+w,receipt='receipt-'+w,artifact=a,context=ct,ordinal=n+1))
            d['checker'].append(dict(row(base,'checker',p),scope=s,work=w,receipt='receipt-'+w,artifact=a,context=ct,landing_ordinal=n+1))
            d['preservation'].append(dict(row(base,'preservation',p),scope=s,work=w,new_blob=a,context=ct))
            d['ownership'].append(dict(row(base,'ownership',p),scope=s,work=w,artifact=a))
            d['policy'].append(dict(row(base,'policy',p),scope=s,rate=2000))
        r=replay(raw(d));self.assertEqual(r['complete_hypothetical_total_minor'],1_000_000);self.assertEqual(len(r['works']),500)
    def test_no_actual_awards(self):
        r=replay(raw());self.assertEqual(r['actual_awards'],0);self.assertTrue(all(x['entitlement_minor'] is None and not x['earned'] for x in r['works']))

class CorrectionTests(unittest.TestCase):
    def test_withdrawal(self):
        a,b=successor();original=replay(a);new=replay(b,a);self.assertEqual(original['scope_totals_minor']['transfer'],300);self.assertIsNone(new['scope_totals_minor']['transfer']);self.assertEqual(new['scope_totals_minor']['partial'],1000);self.assertEqual(new['preserved_legacy'],original['preserved_legacy']);self.assertEqual(replay(a),original)
    def test_missing_predecessor(self):
        a,b=successor()
        with self.assertRaisesRegex(ValueError,'missing predecessor'):replay(b)
    def test_wrong_predecessor(self):
        a,b=successor();other=raw(snapshot='other')
        with self.assertRaisesRegex(ValueError,'predecessor/cut'):replay(b,other)
    def test_retroactive_correction(self):
        old=raw();d=data();r=d['checker'][0];d['checker'].append(dict(r,revision=2,supersedes=digest(r),verdict='withdrawn',recorded_at='2026-12-06T00:00:00Z'))
        with self.assertRaisesRegex(ValueError,'retroactive'):replay(amended(d,old),old)
    def test_wrong_predecessor_receipt(self):
        old=raw();d=data();r=d['checker'][0];d['checker'].append(dict(r,revision=2,supersedes=h('wrong'),verdict='withdrawn',recorded_at='2026-12-07T01:00:00Z'))
        with self.assertRaisesRegex(ValueError,'correction chain'):replay(amended(d,old),old)
    def test_mutated_history(self):
        old=raw();d=data();d['checker'][0]['verdict']='withdrawn'
        with self.assertRaisesRegex(ValueError,'immutable predecessor'):replay(amended(d,old),old)
    def test_mutated_ownership(self):
        old=raw();d=data();d['ownership'][0]['beneficiaries']=['bob']
        with self.assertRaisesRegex(ValueError,'immutable predecessor'):replay(amended(d,old),old)
    def test_mutated_credit(self):
        old=raw();d=data();d['pg'][0]['amount']=1;d['kv'][0]['amount']=1
        with self.assertRaisesRegex(ValueError,'immutable predecessor'):replay(amended(d,old),old)
    def test_new_ingress_unsupported(self):
        old=raw();d=data();d['ingress'].append(dict(d['ingress'][0],work='late',receipt='late',ordinal=5))
        with self.assertRaisesRegex(ValueError,'immutable predecessor'):replay(amended(d,old),old)
    def test_invalid_prior_semantics(self):
        d=data();d['checker'][0]['receipt']='wrong';old=raw(d)
        with self.assertRaisesRegex(ValueError,'checker rebound'):replay(amended(d,old),old)
    def test_incomplete_successor(self):
        old=raw();d=data();b=raw(d,sequence=2,previous=admit(old)['digest'],closing='2026-12-08T00:00:00Z',snapshot='test-cut-2',missing=('pg',))
        with self.assertRaisesRegex(ValueError,'successor incomplete'):replay(b,old)
if __name__=='__main__':unittest.main()
