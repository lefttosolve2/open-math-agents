import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from dataclasses import replace
from fractions import Fraction
import calibrate as c
import materiality as m

class Historical(unittest.TestCase):
 def test_counts(self):
  rows,overlap=c.historical(); self.assertEqual(len(rows),3); self.assertEqual(sum(x['before_chars'] is not None for x in rows),2)
 def test_b(self):
  r=c.historical()[0][1];self.assertEqual((r['before_chars'],r['after_chars'],r['saved_chars'],r['conditional_quote_minor']),(1339,1246,93,50))
 def test_c(self):
  r=c.historical()[0][2];self.assertEqual((r['before_chars'],r['after_chars'],r['saved_chars'],r['conditional_quote_minor']),(1339,1246,93,50))
 def test_a_not_inferred(self):
  r=c.historical()[0][0];self.assertIsNone(r['before_chars']);self.assertIsNone(r['conditional_quote_minor'])
 def test_scope_overlap(self):
  _,o=c.historical();self.assertEqual((o['normalized_replacement_body_groups'],o['normalized_H2_statement_groups']),(1,1));self.assertIsNone(o['aggregate_conditional_minor'])
 def test_rejections(self):
  r=c.reported_rejections();self.assertEqual(len(r),14);self.assertTrue(all(not x['gate'] for x in r));self.assertTrue(all(x['entitlement_minor'] is None for x in r))
 def test_blob_tamper(self):
  with TemporaryDirectory() as d:
   p=Path(d)/'tampered';p.write_bytes(b'wrong')
   with self.assertRaises(ValueError):c.verify(p,'aaa18c4106c49ccc6f78b26bc8ee4206e42dc796')
 def test_sha256_tamper(self):
  p=c.E/'B-H2-after.lean'
  with self.assertRaises(ValueError):c.verify(p,c.git_oid(p.read_bytes()),'0'*64)
 def test_all_nonposting(self):
  rows,o=c.historical()
  for x in rows+[o]+c.sensitivity()+c.reported_rejections():
   self.assertIsNone(x['entitlement_minor']);self.assertFalse(x['posting_authorized']);self.assertFalse(x['earned'])
 def test_namespace_only(self):
  t=(c.E/'C-H2-after.lean').read_text();self.assertNotEqual(c.body_for_overlap(t),c.body_for_overlap(t.replace('Nat.pow_add','Nat.pow_mul')))

class Curves(unittest.TestCase):
 def test_parent(self):self.assertEqual(c.scenario(1339,1339,1339,1246,'v05')['conditional_minor'],50)
 def test_1500(self):self.assertEqual(c.scenario(1500,1339,1339,1246,'v05')['conditional_minor'],250)
 def test_2000(self):self.assertEqual(c.scenario(2000,1339,1339,1246,'v05')['conditional_minor'],700)
 def test_old_frontier(self):self.assertEqual(c.scenario(1339,1246,1339,1246,'v05')['conditional_minor'],0)
 def test_separate_incumbent(self):self.assertEqual(c.scenario(2000,1301,1400,1300,'v05')['conditional_minor'],700)
 def test_no_gate(self):self.assertFalse(c.scenario(1000,1000,1000,951,'v05')['gate'])
 def test_abs_gate(self):self.assertFalse(c.scenario(50,50,50,40,'v05')['gate'])
 def test_exact_gate(self):self.assertTrue(c.scenario(400,400,400,380,'v05')['gate'])
 def test_exceptional(self):
  for k in ('v05','fixed_once','linear_sensitivity'):self.assertIsNone(c.scenario(2000,2000,2000,400,k)['conditional_minor'])
 def test_invalid(self):
  for args in [(100,101,'v05'),(100,0,'v05'),(100,80,'other'),(True,1,'v05')]:
   with self.assertRaises(ValueError):c.curve(*args)
 def test_fixed_once(self):self.assertEqual(c.scenario(1500,1339,1339,1246,'fixed_once')['conditional_minor'],0)
 def test_monotonic(self):
  for kind in ('v05','fixed_once','linear_sensitivity'):
   for a in (100,501,1339,2000):
    vs=[c.curve(a,b,kind) for b in range(a,0,-1)];vs=[v for v in vs if v is not None];self.assertEqual(vs,sorted(vs))
 def test_telescoping(self):
  for k in ('v05','fixed_once','linear_sensitivity'):
   seq=[1000,900,800,600,500]; parts=[c.scenario(1000,old,old,new,k)['conditional_minor'] for old,new in zip(seq,seq[1:])];self.assertEqual(sum(parts),c.curve(1000,500,k))
 def test_no_reaward(self):self.assertEqual(c.scenario(1000,800,950,850,'v05')['conditional_minor'],0)

class Materiality(unittest.TestCase):
 def test_all_routes(self):
  for cat in m.ROUTES:
   with self.subTest(cat=cat):self.assertEqual(m.assess(m.valid(cat))['status'],'fixture_materiality_supported_rate_pending')
 def test_missing_every_required_fact(self):
  for cat in m.ROUTES:
   f=m.valid(cat)
   for fact in f.true:
    with self.subTest(cat=cat,fact=fact):self.assertEqual(m.assess(replace(f,true=f.true-{fact}))['status'],'pending_missing_materiality_evidence')
 def test_false_every_required_fact(self):
  for cat in m.ROUTES:
   f=m.valid(cat)
   for fact in f.true:
    with self.subTest(cat=cat,fact=fact):self.assertEqual(m.assess(replace(f,true=f.true-{fact},false=f.false|{fact}))['status'],'fixture_predicate_not_satisfied')
 def test_unknown_exclusions(self):
  for cat in m.ROUTES:
   for fact in m.NEGATIVE:
    f=m.valid(cat);self.assertEqual(m.assess(replace(f,false=f.false-{fact}))['status'],'pending_exclusion_evidence')
 def test_duplicates(self):
  for cat in m.ROUTES:
   for fact in m.NEGATIVE:
    f=m.valid(cat);self.assertEqual(m.assess(replace(f,true=f.true|{fact},false=f.false-{fact}))['status'],'fixture_no_independent_effect')
 def test_no_premature_denial(self):
  f=m.valid('A01'); f=replace(f,true=(f.true-{'complete_prior_effect_census'})|{'same_effect_already_covered'},false=f.false-{'same_effect_already_covered'});self.assertEqual(m.assess(f)['status'],'pending_missing_materiality_evidence')
 def test_conflict(self):
  f=m.valid('A04');self.assertRaises(ValueError,m.assess,replace(f,true=f.true|{'same_effect_already_covered'}))
 def test_extra_fact(self):
  f=m.valid('A01');self.assertRaises(ValueError,m.assess,replace(f,true=f.true|{'operator_score_20'}))
 def test_no_amount(self):
  for cat in m.ROUTES:
   r=m.assess(m.valid(cat));self.assertIsNone(r['valuation_minor']);self.assertIsNone(r['entitlement_minor'])
if __name__=='__main__':unittest.main()
