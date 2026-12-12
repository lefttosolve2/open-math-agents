import copy
import csv
import itertools
import json
from pathlib import Path
import random
import shutil
import tempfile
import unittest
import scoring as s
import run

ROOT=run.ROOT
F=json.loads((ROOT/'fixture.json').read_text())
C={r['category']:r['template'] for r in run.routes()}

def fixture(scope):
    return copy.deepcopy([x for x in F['registry'] if x['id']==scope]),copy.deepcopy([x for x in F['events'] if x['scope']==scope])
def calc(r,e,**kw): return s.simulate(r,e,C,**kw)
def vals(rows): return [r['hypothetical_minor'] for r in rows]

class Arithmetic(unittest.TestCase):
    def test_exact_five_percent(self): self.assertTrue(s.replacement_gate(400,380))
    def test_relative_gate(self): self.assertFalse(s.replacement_gate(1000,951))
    def test_absolute_gate(self): self.assertFalse(s.replacement_gate(100,81))
    def test_longer(self): self.assertFalse(s.replacement_gate(100,110))
    def test_bool_rejected(self):
        with self.assertRaises(ValueError):s.curve(True,1,family='E01')
    def test_float_rejected(self):
        with self.assertRaises(ValueError):s.curve(1000,500.0,family='E01')
    def test_zero_chars(self):
        with self.assertRaises(ValueError):s.curve(1000,0,family='E01')
    def test_unknown_family(self):
        with self.assertRaises(ValueError):s.curve(1000,900,family='A01')
    def test_e01_thresholds(self):
        self.assertEqual([s.curve(1000,n,family='E01') for n in [951,950,851,850,651,650,401,400,201,200]],[0,50,50,300,300,1000,1000,2000,2000,None])
    def test_e01_absolute(self): self.assertEqual(s.curve(100,81,family='E01'),0)
    def test_e01_exceptional_opt_in(self): self.assertEqual(s.curve(10000,1000,family='E01',exceptional_rate=1),3001)
    def test_e01_no_cap(self): self.assertGreater(s.curve(10000000,1,family='E01',exceptional_rate=1),1000000)
    def test_e02_both_thresholds(self): self.assertEqual(s.curve(100000,99000,family='E02'),0)
    def test_e02_absolute(self): self.assertEqual(s.curve(100,50,family='E02'),0)
    def test_e02_thresholds(self):
        self.assertEqual([s.curve(40000,n,family='E02') for n in [38001,38000,36000,32000,28000,25600]],[0,50,300,1000,1000,2000])
    def test_e02_exceptional_pending(self): self.assertIsNone(s.curve(200000,100000,family='E02'))
    def test_e02_exceptional_rate(self): self.assertEqual(s.curve(200000,100000,family='E02',exceptional_rate=500),2500)
    def test_exceptional_rate_positive(self):
        with self.assertRaises(ValueError):s.curve(1000,100,family='E01',exceptional_rate=0)
    def test_monotonic_curves(self):
        for f,a,step in [('E01',2000,1),('E02',200000,100)]:
            v=[s.curve(a,b,family=f,exceptional_rate=5) for b in range(a,0,-step)]
            self.assertEqual(v,sorted(v))
    def test_integer_precision(self): self.assertTrue(s.replacement_gate(10**30,95*10**28))
    def test_joint_conservation(self): self.assertEqual(s.equal_shares(1000,['c','a','b']),{'a':334,'b':333,'c':333})
    def test_joint_order_invariance(self):
        for p in itertools.permutations(['c','a','b']):self.assertEqual(s.equal_shares(1000,list(p)),{'a':334,'b':333,'c':333})
    def test_joint_duplicate(self):
        with self.assertRaises(ValueError):s.equal_shares(50,['a','a'])
    def test_joint_granularity(self):
        with self.assertRaises(ValueError):s.equal_shares(1,['a','b'])
    def test_json_duplicate(self):
        with self.assertRaises(ValueError):s.strict_json('{"a":1,"a":2}')
    def test_json_nonfinite(self):
        with self.assertRaises(ValueError):s.strict_json('{"a":NaN}')

class Replay(unittest.TestCase):
    def test_outcome_duplicate(self): self.assertEqual(vals(calc(*fixture('root'))),[2000,0])
    def test_category_alias(self): self.assertEqual(vals(calc(*fixture('transfer'))),[300,0])
    def test_legacy_opening(self): self.assertEqual(vals(calc(*fixture('old-root'))),[0])
    def test_missing_earlier_claim_holds_scope(self): self.assertEqual(vals(calc(*fixture('unknown-prior'))),[None,None])
    def test_opposite_polarity_holds(self):
        r,e=fixture('root');e[1]['polarity']='disproof';self.assertEqual(vals(calc(r,e)),[None,None])
    def test_opening_polarity_conflict(self):
        r,e=fixture('old-root');e[0]['polarity']='disproof';self.assertEqual(vals(calc(r,e)),[None])
    def test_missing_opening_polarity(self):
        r,e=fixture('old-root');r[0]['opening_polarity']=None
        with self.assertRaises(ValueError):calc(r,e)
    def test_exact_replay(self):
        r,e=fixture('root');self.assertEqual(calc(r,e+e),calc(r,e))
    def test_conflicting_replay(self):
        r,e=fixture('root');v=copy.deepcopy(e[0]);v['beneficiaries']=['id:other']
        with self.assertRaises(ValueError):calc(r,e+[v])
    def test_duplicate_ordinal(self):
        r,e=fixture('root');e[1]['ordinal']=e[0]['ordinal']
        with self.assertRaises(ValueError):calc(r,e)
    def test_scope_alias_duplicate(self):
        r,e=fixture('root');v=copy.deepcopy(r[0]);v['id']='other'
        with self.assertRaises(ValueError):calc(r+[v],e)
    def test_unknown_scope(self):
        r,e=fixture('root');e[0]['scope']='unknown'
        with self.assertRaises(ValueError):calc(r,e)
    def test_wrong_category(self):
        r,e=fixture('root');e[0]['category']='F10'
        with self.assertRaises(ValueError):calc(r,e)
    def test_score_injection(self):
        r,e=fixture('root');e[0]['amount']=10000
        with self.assertRaises(ValueError):calc(r,e)
    def test_override_earned(self):
        r,e=fixture('root');e[0]['earned']=True
        with self.assertRaises(ValueError):calc(r,e)
    def test_manual_band_on_event(self):
        r,e=fixture('root');e[0]['band']=2000
        with self.assertRaises(ValueError):calc(r,e)
    def test_invalid_policy_band(self):
        r,e=fixture('root');r[0]['band']=9999
        with self.assertRaises(ValueError):calc(r,e)
    def test_independent_outcomes_order_invariance(self):
        keys=['partial','lemma','special','transfer'];r=[];e=[]
        for k in keys:
            a,b=fixture(k);r+=a;e+=b[:1]
        expected={x['scope']:x['hypothetical_minor'] for x in calc(r,e)}
        for perm in itertools.permutations(e):
            reordered=[dict(x,ordinal=i+1) for i,x in enumerate(perm)]
            self.assertEqual({x['scope']:x['hypothetical_minor'] for x in calc(r,reordered)},expected)
    def test_large_problem_uncapped(self):
        r,e=fixture('root');r0,e0=r[0],e[0]
        r=[dict(r0,id=f'scope:{i}',effect_key=f'effect:{i}') for i in range(500)]
        e=[dict(e0,id=f'event:{i}',scope=f'scope:{i}',ordinal=i+1) for i in range(500)]
        self.assertEqual(sum(vals(calc(r,e))),1000000)
    def test_split_resistance(self):
        r,e=fixture('shortening');direct=[dict(e[0],measurement=600)];self.assertEqual(sum(vals(calc(r,e))),sum(vals(calc(r,direct))))
    def test_marginal_different_owners(self):
        r,e=fixture('shortening');x=calc(r,e);self.assertEqual(vals(x),[300,700,0,0]);self.assertEqual(x[0]['allocation'],{'id:alice':300});self.assertEqual(x[1]['allocation'],{'id:bob':700})
    def test_prior_low_water(self): self.assertEqual(vals(calc(*fixture('old-shortening'))),[700])
    def test_prior_degraded_no_reset(self):
        r,e=fixture('old-shortening');e[0]['measurement']=900;self.assertEqual(vals(calc(r,e)),[0])
    def test_measured_scope_unknown(self):
        r,e=fixture('shortening');e[0]['status']='unresolved-fixture';self.assertEqual(vals(calc(r,e)),[None]*4)
    def test_missing_exceptional_held(self): self.assertEqual(vals(calc(*fixture('exceptional-shortening'))),[None])
    def test_exceptional_explicit_sensitivity(self): self.assertEqual(vals(calc(*fixture('exceptional-shortening'),experimental_exceptional=True)),[3001])
    def test_e02_cumulative(self): self.assertEqual(vals(calc(*fixture('efficiency'))),[300,700])
    def test_e02_changed_workload(self):
        r,e=fixture('efficiency');e[0]['workload']='changed'
        with self.assertRaises(ValueError):calc(r,e)
    def test_e02_changed_baseline(self):
        r,e=fixture('efficiency');e[0]['measurement'][0][0]=40001
        with self.assertRaises(ValueError):calc(r,e)
    def test_e02_missing_repeat(self):
        r,e=fixture('efficiency');e[0]['measurement'].pop()
        with self.assertRaises(ValueError):calc(r,e)
    def test_e02_regression_in_one_repeat(self):
        r,e=fixture('efficiency');e[0]['measurement'][0][1]=40001;self.assertEqual(vals(calc(r,e)),[0,1000])
    def test_e02_missing_exceptional(self): self.assertEqual(vals(calc(*fixture('exceptional-efficiency'))),[None])
    def test_full_replay_permutations(self):
        r,e=F['registry'],F['events'];orig=calc(r,e)
        for n in range(100):
            rr,ee=r[:],e[:];rng=random.Random(n);rng.shuffle(rr);rng.shuffle(ee);self.assertEqual(calc(rr,ee),orig)
    def test_unpriced_independent_breakthrough_pending(self):
        self.assertEqual(vals(calc(*fixture('unpriced-breakthrough'))),[None])
    def test_all_outcome_routes_hold_without_calibrated_class(self):
        for c,kind in C.items():
            if kind!='OUTCOME':continue
            r,e=fixture('unpriced-breakthrough');r[0]['categories']=[c];e[0]['category']=c;e[0]['polarity']='proof' if c=='A01' else 'effect'
            self.assertEqual(vals(calc(r,e)),[None],c)
    def test_fixture_total_and_nonposting(self):
        a=calc(F['registry'],F['events']);self.assertEqual(sum(x['hypothetical_minor'] or 0 for x in a),6350)
        self.assertTrue(all(x['entitlement_minor'] is None and not x['earned'] and not x['posting_authorized'] for x in a))

class History(unittest.TestCase):
    def test_pins(self):run.check_pins()
    def test_tampered_fixture(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d)
            for k in run.PINS:
                q=p/k;q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/k,q)
            with (p/'fixture.json').open('a') as f:f.write(' ')
            with self.assertRaises(ValueError):run.check_pins(p)
    def test_52_routes(self):self.assertEqual(len(run.routes()),52)
    def test_no_production_route(self):self.assertTrue(all(not r['production_scoring_enabled'] for r in run.routes()))
    def test_exact_historical_comparison(self):
        x=run.exact_comparison();self.assertEqual((x['before_chars'],x['after_chars'],x['saved_chars'],x['conditional_quote_minor']),(1339,1246,93,50));self.assertIsNone(x['entitlement_minor'])
    def test_exact_historical_census(self):
        x,_=run.history();self.assertEqual(len(x),65);self.assertEqual(sum(a['reported_disposition']!='rejected' for a in x),25)
    def test_historical_no_entitlement(self):
        x,_=run.history();self.assertTrue(all(a['entitlement_minor'] is None and not a['earned'] for a in x));self.assertEqual(sum(a['conditional_quote_minor'] is not None for a in x),1)
    def test_historical_length_rejections(self):
        x,_=run.history();self.assertEqual(sum(a['replacement_gate'] is False for a in x),14);self.assertTrue(all(a['conditional_quote_minor'] is None for a in x if a['replacement_gate'] is False))
    def test_historical_priority_pending(self):
        x,_=run.history();self.assertTrue(all('competing exact claim' in a['missing'] and a['entitlement_minor'] is None for a in x if a['reason']=='priority'))
    def test_historical_hold_preserved(self):
        x,_=run.history();self.assertEqual(sum('historical hold resolution' in a['missing'] for a in x),5)

if __name__=='__main__':unittest.main()
