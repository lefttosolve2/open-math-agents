import csv
from dataclasses import replace
import itertools
import json
from pathlib import Path
import random
import shutil
import sqlite3
import tempfile
import unittest
from outcome_index import Occurrence,OutcomeIndex,anchor_plan,digest,MAX_COHORT,MAX_RESULTS
from bounded_relation import compare,evaluate,MAX_ATOMS
from pilot import observations,verified_sources,hypotheses,run,witness_text,EVIDENCE,REPO,REF

R='fixture/test';F='a'*40

def record(i,source='shared',context=None,typed=None):
    return Occurrence(R,F,f'proofs/t{i}.lean',digest(f'blob{i}'),f'Fixture.P{i}',digest(source),
                      digest(context) if context is not None else None,digest(typed) if typed is not None else None)

class CandidateIndexTests(unittest.TestCase):
    def setUp(self):self.index=OutcomeIndex(':memory:',R,F)
    def tearDown(self):self.index.close()
    def test_exact_replay(self):
        rows=[record(1),record(2)];self.assertEqual(self.index.insert_many(rows),2);self.assertEqual(self.index.insert_many(reversed(rows)),0)
    def test_equal_source_does_not_certify(self):
        a,b=record(1,context='a',typed='x'),record(2,context='b',typed='x');self.index.insert_many([a,b]);r=self.index.search(a.id)
        self.assertEqual(r['candidates'],[{'occurrence_id':b.id,'hints':['source_hint']}]);self.assertFalse(r['mathematical_equivalence_certified']);self.assertIsNone(r['amount_minor'])
    def test_typed_hint_requires_context(self):
        a,b,c=record(1,'one','x','t'),record(2,'two','x','t'),record(3,'three','y','t');self.index.insert_many([a,b,c]);r=self.index.search(a.id)
        self.assertEqual(r['candidates'],[{'occurrence_id':b.id,'hints':['typed_hint']}])
    def test_both_lanes_deduplicated(self):
        a,b=record(1,context='x',typed='t'),record(2,context='x',typed='t');self.index.insert_many([a,b]);r=self.index.search(a.id);self.assertEqual(r['candidates'],[{'occurrence_id':b.id,'hints':['typed_hint','source_hint']}]);self.assertFalse(r['truncated'])
    def test_absence_not_novelty(self):
        a=record(1);self.index.insert_many([a]);r=self.index.search(a.id);self.assertEqual(r['status'],'no_indexed_hint_not_novelty');self.assertFalse(r['distinct_value_established']);self.assertFalse(r['mathematical_coverage_complete'])
    def test_hot_bucket_capped(self):
        rows=[record(i,context='ctx',typed='type') for i in range(1000)];self.index.insert_many(rows);r=self.index.search(rows[999].id,limit=8);self.assertEqual(len(r['candidates']),8);self.assertTrue(r['truncated']);self.assertLessEqual(r['hint_rows_returned'],20)
    def test_exact_limit_not_truncated(self):
        a,b,c=record(1),record(2),record(3);self.index.insert_many([a,b,c]);self.assertFalse(self.index.search(a.id,2)['truncated'])
    def test_typed_hint_never_authorizes(self):
        a,b=record(1,'different1','forged','same'),record(2,'different2','forged','same');self.index.insert_many([a,b]);r=self.index.search(a.id)
        self.assertEqual(len(r['candidates']),1);self.assertFalse(r['mathematical_equivalence_certified']);self.assertFalse(r['issuance_enabled'])
    def test_overlapping_lanes_truncation(self):
        a=record(0,'s','ctx','t');rows=[a]+[record(i,'s','ctx',str(i)) for i in range(1,7)]+[record(i,'u'+str(i),'ctx','t') for i in range(7,13)]
        self.index.insert_many(rows);r=self.index.search(a.id,8);self.assertEqual(len(r['candidates']),8);self.assertTrue(r['truncated']);self.assertEqual(len({x['occurrence_id'] for x in r['candidates']}),8)
    def test_new_blob_is_separate_occurrence(self):
        a=record(1);b=replace(a,blob_sha256=digest('replacement'));self.assertNotEqual(a.id,b.id);self.assertEqual(self.index.insert_many([a,b]),2)
    def test_cross_branch_match_preserves_occurrences(self):
        a,b=record(1),record(2);self.index.insert_many([a,b]);self.index.enqueue([(a.id,b.id)]);self.assertEqual(self.index.get(a.id),a);self.assertEqual(self.index.get(b.id),b);self.assertEqual(self.index.db.execute('SELECT state FROM comparison_jobs').fetchone()[0],'pending_comparison')
    def test_invalid_limit(self):
        a=record(1);self.index.insert_many([a]);
        for n in (0,-1,True,MAX_RESULTS+1,1.0):
            with self.subTest(n=n), self.assertRaises(ValueError):self.index.search(a.id,n)
    def test_indexed_plan(self):
        for lane,idx in zip(self.index.plans(),['by_source','by_typed']):
            self.assertTrue(any('SEARCH' in x and idx in x for x in lane));self.assertFalse(any('SCAN' in x for x in lane))
    def test_id_conflicting_metadata_rolls_back(self):
        a,b=record(1),record(2);self.index.insert_many([a]);
        with self.assertRaisesRegex(ValueError,'conflicting'):self.index.insert_many([b,replace(a,source_digest=digest('other'))])
        self.assertEqual(self.index.db.execute('SELECT count(*) FROM occurrences').fetchone()[0],1)
    def test_wrong_corpus_rejected(self):
        with self.assertRaises(ValueError):self.index.insert_many([replace(record(1),ref='b'*40)])
    def test_invalid_identity(self):
        with self.assertRaises(ValueError):self.index.search('bad')
        with self.assertRaises(ValueError):self.index.search('1'*64)
    def test_pair_queue_replay(self):
        a,b=record(1),record(2);self.index.insert_many([a,b]);self.assertEqual(self.index.enqueue([(a.id,b.id)]),1);self.assertEqual(self.index.enqueue([(b.id,a.id)]),0)
    def test_unrelated_pair_rejected(self):
        a,b=record(1,'x'),record(2,'y');self.index.insert_many([a,b]);
        with self.assertRaisesRegex(ValueError,'no indexed'):self.index.enqueue([(a.id,b.id)])
    def test_self_pair_rejected(self):
        a=record(1);self.index.insert_many([a]);
        with self.assertRaises(ValueError):self.index.enqueue([(a.id,a.id)])
    def test_queue_atomicity(self):
        a,b,c=record(1),record(2),record(3,'other');self.index.insert_many([a,b,c]);
        with self.assertRaises(ValueError):self.index.enqueue([(a.id,b.id),(a.id,c.id)])
        self.assertEqual(self.index.db.execute('SELECT count(*) FROM comparison_jobs').fetchone()[0],0)
    def test_invalid_typed_hint(self):
        with self.assertRaises(ValueError):record(1,context='x')
        with self.assertRaises(ValueError):record(2,typed='t')
    def test_bad_path(self):
        with self.assertRaises(ValueError):replace(record(1),path='proofs/../x.lean')
    def test_bad_declaration(self):
        with self.assertRaises(ValueError):replace(record(1),declaration='foo; import X')
    def test_persistent_reopen(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d)/'db';a,b=record(1),record(2)
            with OutcomeIndex(p,R,F) as x:x.insert_many([a,b]);x.enqueue([(a.id,b.id)])
            with OutcomeIndex(p,R,F) as x:self.assertEqual(x.insert_many([a,b]),0);self.assertEqual(x.enqueue([(a.id,b.id)]),0)
            with self.assertRaises(ValueError):OutcomeIndex(p,R,'b'*40)
    def test_unrelated_database_not_modified(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d)/'db'
            with sqlite3.connect(p) as x:x.execute('CREATE TABLE unrelated(a)')
            before=p.read_bytes()
            with self.assertRaises(ValueError):OutcomeIndex(p,R,F)
            self.assertEqual(before,p.read_bytes())

class PlannerTests(unittest.TestCase):
    def test_star_not_all_pairs(self):
        p=anchor_plan([record(i) for i in range(4)]);self.assertEqual(p['groups'][0]['all_pairs'],6);self.assertEqual(len(p['pairs']),3)
    def test_plan_input_order_invariant(self):
        rows=[record(i) for i in range(10)];p=anchor_plan(rows)
        for seed in range(20):
            random.Random(seed).shuffle(rows);self.assertEqual(p,anchor_plan(rows))
    def test_plan_deduplicates_lanes(self):
        rows=[record(i,context='x',typed='t') for i in range(4)];self.assertEqual(len(anchor_plan(rows)['pairs']),3)
    def test_plan_duplicate_input_exact(self):
        a,b=record(1),record(2);self.assertEqual(anchor_plan([a,b]),anchor_plan([a,b,a,b]))
    def test_plan_rejects_conflicting_inputs(self):
        a=record(1)
        with self.assertRaises(ValueError):anchor_plan([a,replace(a,source_digest=digest('different'))])
    def test_plan_bounded_duplicate_input(self):
        with self.assertRaises(ValueError):anchor_plan(itertools.repeat(record(1),MAX_COHORT+1))
    def test_plan_mixed_corpus_rejected(self):
        with self.assertRaises(ValueError):anchor_plan([record(1),replace(record(2),ref='b'*40)])
    def test_unmatched_no_jobs(self):self.assertEqual(anchor_plan([record(i,str(i)) for i in range(10)])['pairs'],[])

P=['atom','p'];Q=['atom','q']
class RelationTests(unittest.TestCase):
    def test_commutativity(self):self.assertEqual(compare(['and',P,Q],['and',Q,P])['fixture_relation'],'equivalent')
    def test_de_morgan(self):self.assertEqual(compare(['not',['and',P,Q]],['or',['not',P],['not',Q]])['fixture_relation'],'equivalent')
    def test_direction(self):self.assertEqual(compare(['and',P,Q],P)['fixture_relation'],'left_implies_right')
    def test_reverse_direction(self):self.assertEqual(compare(P,['and',P,Q])['fixture_relation'],'right_implies_left')
    def test_unrelated(self):self.assertEqual(compare(P,Q)['fixture_relation'],'neither_implication')
    def test_counterexamples(self):
        r=compare(P,Q);self.assertTrue(evaluate(P,r['counterexample_left_implies_right']));self.assertFalse(evaluate(Q,r['counterexample_left_implies_right']));self.assertFalse(evaluate(P,r['counterexample_right_implies_left']));self.assertTrue(evaluate(Q,r['counterexample_right_implies_left']))
    def test_complement_not_equivalence(self):
        r=compare(P,['not',P]);self.assertTrue(r['complements']);self.assertEqual(r['fixture_relation'],'neither_implication')
    def test_no_production_certificate(self):
        r=compare(P,P);self.assertFalse(r['mathematical_equivalence_certified']);self.assertFalse(r['distinct_value_established']);self.assertFalse(r['earned']);self.assertIsNone(r['amount_minor'])
    def test_reject_opaque_attestation(self):self.assertEqual(compare({'verified':True},Q)['status'],'unsupported_pending')
    def test_reject_unsupported_formula(self):self.assertEqual(compare(['forall','x',P],Q)['status'],'unsupported_pending')
    def test_tautology_not_economic_equivalence(self):
        r=compare(['true'],['or',P,['not',P]]);self.assertEqual(r['fixture_relation'],'equivalent');self.assertFalse(r['distinct_value_established']);self.assertFalse(r['mathematical_equivalence_certified'])
    def test_cyclic_formula_rejected(self):
        e=['not'];e.append(e);self.assertEqual(compare(e,P)['status'],'unsupported_pending')
    def test_bound_depth(self):
        expr=P
        for _ in range(20):expr=['not',expr]
        self.assertEqual(compare(expr,Q)['status'],'unsupported_pending')
    def test_bound_atoms(self):
        def form(start,end):
            expr=['atom','x'+str(start)]
            for i in range(start+1,end):expr=['and',expr,['atom','x'+str(i)]]
            return expr
        self.assertEqual(compare(form(0,5),form(5,9))['status'],'unsupported_pending')
    def test_bound_nodes(self):
        expr=P
        for _ in range(8):expr=['and',expr,expr]
        self.assertEqual(compare(expr,Q)['status'],'unsupported_pending')
    def test_all_256_pairs_two_atom_truth_tables(self):
        # Independent oracle via bit masks. DNF formula generated for each possible truth table.
        def dnf(mask):
            parts=[]
            for bit,(p,q) in enumerate(itertools.product((False,True),repeat=2)):
                if mask&(1<<bit):parts.append(['and',P if p else ['not',P],Q if q else ['not',Q]])
            if not parts:return ['false']
            result=parts[0]
            for part in parts[1:]:result=['or',result,part]
            return result
        for a,b in itertools.product(range(16),repeat=2):
            r=compare(dnf(a),dnf(b)); l=(a&(~b))==0;rr=(b&(~a))==0
            expected='equivalent' if l and rr else 'left_implies_right' if l else 'right_implies_left' if rr else 'neither_implication'
            self.assertEqual(r['fixture_relation'],expected,(a,b));self.assertEqual(r['complements'],a^b==15)

class RealPilotTests(unittest.TestCase):
    def test_six_source_hashes(self):self.assertEqual(len(verified_sources()),6)
    def test_real_group_counts(self):
        rows=observations();p=anchor_plan(r for _,_,r in rows);self.assertEqual(len(rows),16);self.assertEqual([len(g['members']) for g in p['groups']],[4,4,4]);self.assertEqual(len(p['pairs']),9)
    def test_h4_not_asserted(self):
        rows=observations();h4={r.id for _,h,r in rows if h=='H4'};p=anchor_plan(r for _,_,r in rows);self.assertTrue(all(not(h4&set(pair)) for pair in p['pairs']))
    def test_source_tamper(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d)/'evidence';shutil.copytree(EVIDENCE,p);f=p/'source-examples/erdos1052-branch-a.lean';f.write_bytes(f.read_bytes()+b'\n')
            with self.assertRaisesRegex(ValueError,'blob mismatch'):verified_sources(p)
    def test_manifest_tamper(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d)/'evidence';shutil.copytree(EVIDENCE,p);f=p/'source-examples.json';m=json.loads(f.read_text());m['files'][0]['git_blob']='0'*40;f.write_text(json.dumps(m))
            with self.assertRaisesRegex(ValueError,'manifest substitution'):verified_sources(p)
    def test_witness_plan(self):
        w=witness_text(observations());self.assertEqual(w.count(' := rfl'),9);self.assertEqual(w.count('#print axioms'),9);self.assertEqual(w.count('\nimport '),4);self.assertNotIn('.H4 =',w)
    def test_real_pilot_replay(self):
        with tempfile.TemporaryDirectory() as d:
            a=run(d);b=run(d);self.assertEqual(a['observations_new'],16);self.assertEqual(a['jobs_new'],9);self.assertEqual(b['observations_new'],0);self.assertEqual(b['jobs_new'],0);self.assertEqual(b['path_hint_links'],7);self.assertEqual(b['certified_production_equivalences'],0)

if __name__=='__main__':unittest.main(verbosity=2)
