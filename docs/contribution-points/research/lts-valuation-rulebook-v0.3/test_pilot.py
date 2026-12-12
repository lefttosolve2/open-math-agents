import copy
import json
import random
import unittest
from itertools import permutations
from pathlib import Path
import pilot as p
import relation_pilot as r
import verify_comments as v

ROWS=p.load_rows()
SPECS=json.loads((p.ROOT/'source-index.json').read_text())['sources']
BY={s['pr']:s for s in SPECS}

class HistoricalTriage(unittest.TestCase):
    def test_complete_real_cohort(self):
        self.assertEqual(len(p.analyze(ROWS,SPECS)),64)
    def test_source_census(self):
        self.assertEqual(sum(s['merged'] for s in SPECS),24)
        for s in SPECS:
            actual=p.normalized_fingerprint([x for x in ROWS if x['pr']==str(s['pr'])])
            self.assertEqual(actual,s['normalized_rows_fnv64'])
    def test_reported_kernel_count(self):
        self.assertEqual(sum(p.triage(x)['verification_report']=='reported_kernel_acceptance' for x in ROWS),23)
    def test_no_amount_or_issuance(self):
        for x in p.analyze(ROWS,SPECS):
            self.assertIsNone(x['amount_minor']);self.assertFalse(x['earned']);self.assertFalse(x['issuance_enabled'])
            self.assertEqual(x['outcome_eligibility'],'not_established')
    def test_prior_proofs(self):
        self.assertEqual(sum(p.triage(x)['triage']=='existing_target_replacement_failed' for x in ROWS),14)
    def test_priority_not_mathematical_rejection(self):
        for x in ROWS:
            if x['reason']=='priority':self.assertEqual(p.triage(x)['triage'],'pending_competing_work')
    def test_preserve_hold(self):
        self.assertEqual(sum(p.triage(x)['triage']=='preserve_reported_hold' for x in ROWS),5)
    def test_preserve_pending(self):
        self.assertEqual(sum(p.triage(x)['triage']=='preserve_reported_pending' for x in ROWS),5)
    def test_statement_compilation_not_fidelity(self):
        x=next(x for x in ROWS if x['reason']=='statement_review');self.assertEqual(p.triage(x)['triage'],'pending_statement_fidelity')
    def test_route_hints_not_awards(self):
        self.assertEqual(sum(p.triage(x)['route_hint']=='A05' for x in ROWS),52)
    def test_order_independence(self):
        expected=p.analyze(ROWS,SPECS)
        for seed in range(20):
            x=ROWS[:];random.Random(seed).shuffle(x);self.assertEqual(p.analyze(x,SPECS),expected)
    def test_duplicate_record_rejected(self):
        with self.assertRaises(ValueError):p.analyze(ROWS+[ROWS[0]],SPECS)
    def test_missing_record_rejected(self):
        with self.assertRaises(ValueError):p.analyze(ROWS[1:],SPECS)
    def test_changed_path_same_count_rejected(self):
        x=copy.deepcopy(ROWS);x[0]['path']='proofs/other.R1.H1.lean'
        with self.assertRaises(ValueError):p.analyze(x,SPECS)
    def test_extra_score_field_rejected(self):
        with self.assertRaises(ValueError):p.triage(dict(ROWS[0],amount_minor='2000'))
    def test_unregistered_source_rejected(self):
        x=copy.deepcopy(ROWS);x[0]['pr']='123'
        with self.assertRaises(ValueError):p.analyze(x,SPECS)
    def test_malformed_path_rejected(self):
        with self.assertRaises(ValueError):p.triage(dict(ROWS[0],path='proofs/../x.lean'))
    def test_unknown_reason_rejected(self):
        with self.assertRaises(ValueError):p.triage(dict(ROWS[0],reason='new_reason'))
    def test_reported_shortening_gate_conflict(self):
        x=next(x for x in ROWS if x['reason']=='already_proved')
        with self.assertRaises(ValueError):p.triage(dict(x,submitted_chars='100',incumbent_chars='1000'))
    def test_competing_pr_required(self):
        x=next(x for x in ROWS if x['reason']=='priority')
        with self.assertRaises(ValueError):p.triage(dict(x,prior_pr=''))
    def test_competing_pr_cannot_be_self(self):
        x=next(x for x in ROWS if x['reason']=='priority')
        with self.assertRaises(ValueError):p.triage(dict(x,prior_pr=x['pr']))
    def test_hold_time_required(self):
        x=next(x for x in ROWS if x['disposition']=='held')
        with self.assertRaises(ValueError):p.triage(dict(x,hold_until=''))
    def test_step_reason_requires_step(self):
        x=next(x for x in ROWS if x['reason']=='step_not_registered_yet')
        with self.assertRaises(ValueError):p.triage(dict(x,path='proofs/not-a-step.lean'))
    def test_reduction_reason_requires_reduction(self):
        x=next(x for x in ROWS if x['reason']=='too_many_reductions')
        with self.assertRaises(ValueError):p.triage(dict(x,path='proofs/wrong.R1.H1.lean'))

class CommentReplay(unittest.TestCase):
    def setUp(self):
        self.s=BY[177046];self.row=next(x for x in ROWS if x['pr']=='177046')
        self.body=f"**Batch #177046**: 1 files, 1 merged in {self.s['landing']}, 0 not merged.\n\n| File | Verdict | Reason |\n|---|---|---|\n| `{self.row['path']}` | merged | kernel accepted; axioms within propext, Classical.choice, Quot.sound  |\n"
        self.comment={'id':self.s['comment'],'user':{'login':self.s['retrieved_author']},'created_at':self.s['created_at'],'updated_at':self.s['updated_at'],'body':self.body}
    def test_reconstructed_positive_parser_control(self):
        self.assertEqual(v.compare_comment(self.comment,self.s,[self.row]),1)
    def test_wrong_comment_author(self):
        with self.assertRaises(ValueError):v.compare_comment(dict(self.comment,user={'login':'random-user'}),self.s,[self.row])
    def test_changed_comment_revision(self):
        with self.assertRaises(ValueError):v.compare_comment(dict(self.comment,updated_at='different'),self.s,[self.row])
    def test_missing_verdict_row(self):
        with self.assertRaises(ValueError):v.compare_comment(dict(self.comment,body=self.body.split('| `')[0]),self.s,[self.row])
    def test_changed_landing(self):
        with self.assertRaises(ValueError):v.compare_comment(dict(self.comment,body=self.body.replace(self.s['landing'],'f'*40)),self.s,[self.row])
    def test_changed_verdict_reason(self):
        with self.assertRaises(ValueError):v.compare_comment(dict(self.comment,body=self.body.replace('kernel accepted','claimed accepted')),self.s,[self.row])

class SourceAndMathematics(unittest.TestCase):
    def test_four_exact_blobs(self):
        self.assertEqual(len(r.verified_sources()),4)
    def test_three_same_text_candidates(self):
        z=r.compare_reduction_examples(r.verified_sources());self.assertEqual([x['source_text_equal'] for x in z],[True,True,True,False])
    def test_no_semantic_equivalence_from_text(self):
        for x in r.compare_reduction_examples(r.verified_sources()):
            self.assertFalse(x['mathematical_equivalence_certified']);self.assertFalse(x['distinct_value_established'])
    def test_h4_not_certified_distinct(self):
        self.assertEqual(r.compare_reduction_examples(r.verified_sources())[-1]['status'],'different_text_semantic_relationship_unresolved')
    def test_source_extraction_fails_closed(self):
        with self.assertRaises(ValueError):r.hypothesis_bodies('def H1 : Prop :=\n True\n')
    def test_partition_coefficient_identity(self):
        self.assertTrue(r.verify_partition_identity())
    def test_conditional_integer_implication(self):
        self.assertTrue(r.verify_linear_certificate((2,1),(1,1),1))
    def test_invalid_coefficient(self):
        self.assertFalse(r.verify_linear_certificate((3,1),(1,1),1))
    def test_negative_inequality_multiplier(self):
        self.assertFalse(r.verify_linear_certificate((-2,1),(1,1),1))
    def test_missing_premise(self):
        self.assertFalse(r.verify_linear_certificate((2,0),(1,1),1))
    def test_missing_partition_relation(self):
        self.assertFalse(r.verify_linear_certificate((2,1),(0,1),1))
    def test_negative_constant(self):
        self.assertFalse(r.verify_linear_certificate((2,1),(1,1),-1))
    def test_wrong_goal(self):
        self.assertFalse(r.verify_linear_certificate((2,1),(1,1),1,(0,0,0,1,1,-2,-2)))
    def test_float_or_bool_rejected(self):
        self.assertFalse(r.verify_linear_certificate((2,True),(1,1),1))
        self.assertFalse(r.verify_linear_certificate((2,1.0),(1,1),1))
    def test_modular_induction_certificate(self):
        self.assertTrue(r.verify_mod3_certificate(r.CYCLE))
    def test_modular_all_wrong_cycle_combinations(self):
        from itertools import product
        for x in product(range(3),repeat=4):
            candidate={1:x[:2],2:x[2:]}
            self.assertEqual(r.verify_mod3_certificate(candidate),candidate==r.CYCLE)
    def test_missing_modular_residue(self):
        self.assertFalse(r.verify_mod3_certificate({1:(1,1)}))
    def test_known_scope_no_increment(self):
        self.assertEqual(r.coverage_demo(r.H1_TARGET,r.CELLS,r.CELLS)['new_coverage'],[])
    def test_hypothetical_partial_scope_increment(self):
        self.assertEqual(r.coverage_demo(r.H1_TARGET,r.R2,r.R1)['new_coverage'],[[2,0],[2,1]])
    def test_arbitrary_partitions_pending(self):
        self.assertEqual(r.coverage_demo(r.H1_TARGET,frozenset({(2,0)}),r.R1)['status'],'pending_unregistered_scope')
    def test_unsupported_zero_residue(self):
        self.assertEqual(r.coverage_demo(r.H1_TARGET,frozenset({(0,0)}),r.R1)['status'],'pending_unregistered_scope')
    def test_unknown_scope_not_zero(self):
        result=r.coverage_demo(r.H1_TARGET,r.R2,None);self.assertIsNone(result['new_coverage']);self.assertIsNone(result['amount_minor'])
    def test_no_automatic_cross_target_merge(self):
        self.assertEqual(r.coverage_demo('other-target',r.CELLS,r.CELLS)['status'],'pending_unknown_target')
    def test_bad_certificate_pending(self):
        self.assertEqual(r.coverage_demo(r.H1_TARGET,r.R2,r.R1,{1:(1,1),2:(1,1)})['status'],'pending_certificate_failed')
    def test_boolean_cells_rejected(self):
        self.assertEqual(r.coverage_demo(r.H1_TARGET,frozenset({(2,False),(2,True)}),r.R1)['status'],'pending_unregistered_scope')
    def test_scope_union_deduplication(self):
        for order in permutations((r.R1,r.R2,r.CELLS)):
            seen=frozenset();new=[]
            for scope in order:
                result=r.coverage_demo(r.H1_TARGET,scope,seen);new.extend(map(tuple,result['new_coverage']));seen|=scope
                self.assertIsNone(result['amount_minor']);self.assertFalse(result['earned'])
            self.assertEqual(set(new),set(r.CELLS));self.assertEqual(len(new),4)
    def test_all_prior_subsets_and_registered_claims(self):
        from itertools import combinations
        domain=sorted(r.CELLS)
        for size in range(5):
            for baseline in combinations(domain,size):
                prior=frozenset(baseline)
                for claim in r.ALLOWED_SCOPE_MASKS:
                    result=r.coverage_demo(r.H1_TARGET,claim,prior)
                    self.assertEqual(set(map(tuple,result['new_coverage'])),set(claim-prior));self.assertIsNone(result['amount_minor'])

if __name__=='__main__':unittest.main(verbosity=2)
