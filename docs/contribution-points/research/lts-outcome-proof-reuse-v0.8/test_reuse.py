import copy, json, os, re, tempfile, unittest, zipfile
from pathlib import Path
from dataclasses import replace
from types import SimpleNamespace
from unittest.mock import patch
from reuse import *
import run_reuse as rr

NONCE='LTS_REUSE_'+'ab'*24

def msg(name,line,data,severity='information',column=0,caption=''):
    return {'fileName':name,'pos':{'line':line,'column':column},'data':data,'severity':severity,'caption':caption}

def encode(rows):return b'\n'.join(wire(r) for r in rows)+b'\n'

def case_named(name):return next(c for c in CASES if c.id==name)

def example(c,axioms=None):
    body,meta=witness(c,NONCE);name='LTSReuseWitness_'+c.id+'.lean'
    if c.expected=='type_mismatch':return meta,name,1,[msg(name,meta['target_line'],'type mismatch\n  OMA.solution\nhas type ...', 'error',12)]
    if axioms is None:axioms=['fabricated'] if c.expected=='forbidden_axiom' else ['propext','Classical.choice','Quot.sound']
    report="'"+meta['theorem']+"'"+(' depends on axioms: ['+', '.join(axioms)+']' if axioms else ' does not depend on any axioms')
    return meta,name,0,[msg(name,meta['marker_line'],meta['nonce']),msg(name,meta['audit_line'],report)]


def classified(c,axioms=None):
    m,n,rc,rows=example(c,axioms);return classify(c,m,n,rc,encode(rows))


class RealInputTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp=tempfile.TemporaryDirectory();cls.p=Path(cls.tmp.name);cls.v07,cls.v051=extract_baselines(cls.p)
        cls.plan,cls.raw=rr.audit_plan(cls.v07,cls.p);cls.audit=strict_json((cls.p/'actual-audit.json').read_bytes())
    @classmethod
    def tearDownClass(cls):cls.tmp.cleanup()
    def test_exact_source(self):self.assertEqual(source_exact(self.raw),self.raw)
    def test_mutated_source(self):
        with self.assertRaises(ValueError):source_exact(self.raw.replace(b'@TnzGit',b'@someone'))
    def test_actual_plan(self):
        self.assertEqual(self.plan['primary_target'],'D.H2');self.assertEqual(set(self.plan['targets']),{'B','C','D'});self.assertEqual(self.plan['source']['original_source_credit'],'@TnzGit');self.assertFalse(self.plan['source']['sole_authorship_established']);self.assertEqual(self.plan['source']['merge_change'],'modified')
    def test_original_credit_not_inferred(self):
        self.assertEqual(self.plan['source']['reported_credit_state'],'pending: trusted_caller_required');self.assertFalse(self.plan['scoring_authorized'])
    def test_missing_direct_edge(self):
        a=copy.deepcopy(self.audit);env=a['view']['active_local_environments'][0];env['direct_edges']=[e for e in env['direct_edges'] if e['case']!='h2_a_d']+[env['direct_edges'][0]]
        with self.assertRaises(ValueError):plan_from_audit(a,self.raw)
    def test_withdrawn_evidence(self):
        a=copy.deepcopy(self.audit);a['view']['audited_local_runs'][0]['withdrawn']=True
        with self.assertRaises(ValueError):plan_from_audit(a,self.raw)
    def test_different_environment(self):
        a=copy.deepcopy(self.audit);a['view']['active_local_environments'][0]['environment_digest']='0'*64
        with self.assertRaises(ValueError):plan_from_audit(a,self.raw)
    def test_wrong_target_declaration(self):
        a=copy.deepcopy(self.audit);next(x for x in a['view']['occurrences'] if x['branch']=='D' and x['hypothesis']=='H2')['declaration']=decl('D','H1')
        with self.assertRaises(ValueError):plan_from_audit(a,self.raw)
    def test_wrong_proof_provenance(self):
        a=copy.deepcopy(self.audit);a['proof_candidates'][0]['pr']=123
        with self.assertRaises(ValueError):plan_from_audit(a,self.raw)
    def test_false_authority_rejected(self):
        a=copy.deepcopy(self.audit);a['authenticated_checker_receipts']=1
        with self.assertRaises(ValueError):plan_from_audit(a,self.raw)
    def test_no_current_state_inference(self):self.assertFalse(self.plan['current_target_state_established']);self.assertFalse(self.plan['submission_authorized'])
    def test_pinned_archive_mutation(self):
        raw=(ROOT/'baselines/v07.zip').read_bytes()
        with self.assertRaises(ValueError):unpack_pinned(raw+b'x',V07_SHA,'lts-outcome-proof-reuse-v0.7',self.p)
    def test_archives_preserved(self):self.assertEqual(sha((self.v06_path()).read_bytes()),V06_SHA);self.assertEqual(sha((self.p/'lts-verified-outcome-registry-v0.6/baselines/v051.zip').read_bytes()),V051_SHA)
    def v06_path(self):return self.v07/'baselines/v06.zip'


class WitnessTests(unittest.TestCase):
    def test_fixed_census(self):self.assertEqual(len(CASES),9);self.assertEqual(len({c.id for c in CASES}),9)
    def test_reuse_not_rewrite(self):
        for b in 'BCD':
            c=case_named('reuse_'+b.lower());body,m=witness(c,NONCE);t=body.decode()
            self.assertIn('import '+SOURCE_MODULE,t);self.assertIn(f'theorem {c.id} : _root_.{decl(b)} := _root_.OMA.solution',t);self.assertNotIn('by\n',t);self.assertNotIn('pow_dvd_prod',t);self.assertIn('@TnzGit',t)
    def test_source_guard_is_exact(self):
        t=witness(case_named('source_guard'),NONCE)[0].decode();self.assertIn(f': _root_.{decl("A")} := _root_.OMA.solution',t);self.assertNotIn(module('D'),t)
    def test_fresh_equality_is_not_proof_search(self):
        t=witness(case_named('equality_a_d'),NONCE)[0].decode();self.assertIn('_root_.Eq.refl _root_.'+decl('A'),t);self.assertNotIn('OMA.solution',t)
    def test_wrong_hypothesis_control(self):self.assertIn(decl('D','H1'),witness(case_named('wrong_h1'),NONCE)[0].decode());self.assertIn(decl('D','H3'),witness(case_named('wrong_h3'),NONCE)[0].decode())
    def test_no_h4_equivalence(self):self.assertTrue(all(c.hyp!='H4' for c in CASES))
    def test_wrong_polarity_control(self):self.assertIn('Not (_root_.'+decl('D')+')',witness(case_named('wrong_polarity'),NONCE)[0].decode())
    def test_unknown_case(self):
        with self.assertRaises(ValueError):witness(replace(CASES[0],hyp='H4'),NONCE)
    def test_invalid_nonce(self):
        with self.assertRaises(ValueError):witness(CASES[0],'bad')
    def test_positions(self):
        for c in CASES:
            body,m=witness(c,NONCE);lines=body.decode().splitlines();self.assertTrue(lines[m['target_line']-1].startswith('theorem '+c.id+' '));self.assertEqual(lines[m['marker_line']-1],f'#print "{NONCE}"');self.assertEqual(lines[m['audit_line']-1],f'#print axioms {c.id}')


class ParserTests(unittest.TestCase):
    def setUp(self):self.c=case_named('reuse_d');self.meta,self.name,self.rc,self.rows=example(self.c)
    def check(self,rows=None,rc=None,meta=None,name=None,timed=False):return classify(self.c,meta if meta is not None else self.meta,name or self.name,self.rc if rc is None else rc,encode(self.rows if rows is None else rows),timed)
    def test_all_positive(self):
        for c in CASES:
            if c.expected=='accepted':self.assertTrue(classified(c)['passed'])
    def test_no_axioms(self):self.assertTrue(classified(self.c,[])['passed'])
    def test_forbidden_short_and_qualified(self):
        for a in ('fabricated',NS+'.fabricated','sorryAx'):
            r=classified(self.c,[a]);self.assertFalse(r['passed']);self.assertEqual(r['status'],'forbidden_axioms')
    def test_forbidden_control_spellings(self):
        for a in ('fabricated',NS+'.fabricated'):self.assertTrue(classified(case_named('forbidden_axiom'),[a])['passed'])
    def test_forbidden_control_extra(self):self.assertFalse(classified(case_named('forbidden_axiom'),['fabricated','sorryAx'])['passed'])
    def test_forbidden_control_no_axiom(self):self.assertFalse(classified(case_named('forbidden_axiom'),[])['passed'])
    def test_wrong_issuer_namespace(self):self.assertFalse(classified(case_named('forbidden_axiom'),['other.fabricated'])['passed'])
    def test_duplicate_axiom(self):self.assertFalse(classified(self.c,['propext','propext'])['passed'])
    def test_missing_nonce(self):self.assertFalse(self.check(self.rows[1:])['passed'])
    def test_duplicate_nonce(self):self.assertFalse(self.check(self.rows+[self.rows[0]])['passed'])
    def test_duplicate_report(self):self.assertFalse(self.check(self.rows+[self.rows[1]])['passed'])
    def test_wrong_theorem(self):
        self.rows[1]['data']=self.rows[1]['data'].replace('reuse_d','source_guard');self.assertFalse(self.check()['passed'])
    def test_wrong_report_line(self):self.rows[1]['pos']['line']+=1;self.assertFalse(self.check()['passed'])
    def test_wrong_file(self):self.rows[0]['fileName']='Other.lean';self.assertFalse(self.check()['passed'])
    def test_wrong_position_type(self):self.rows[0]['pos']['column']=False;self.assertFalse(self.check()['passed'])
    def test_reversed_output(self):self.assertFalse(self.check(self.rows[::-1])['passed'])
    def test_wrong_metadata(self):self.meta['audit_line']+=1;self.assertFalse(self.check()['passed'])
    def test_wrong_nonce(self):self.rows[0]['data']='LTS_REUSE_'+'12'*24;self.assertFalse(self.check()['passed'])
    def test_nonzero(self):self.assertFalse(self.check(rc=1)['passed'])
    def test_boolean_status(self):self.assertFalse(self.check(rc=False)['passed'])
    def test_timeout(self):self.assertFalse(self.check(timed=True)['passed'])
    def test_error_with_zero_exit(self):self.assertFalse(self.check(self.rows+[msg(self.name,self.meta['target_line'],'unexpected error','error')])['passed'])
    def test_malformed_json(self):self.assertFalse(classify(self.c,self.meta,self.name,0,b'{') ['passed'])
    def test_duplicate_json_key(self):self.assertFalse(classify(self.c,self.meta,self.name,0,b'{"data":"one","data":"two"}')['passed'])
    def test_excessive_output(self):self.assertFalse(classify(self.c,self.meta,self.name,0,b' '* (MAX_LOG+1))['passed'])
    def test_real_negative_controls(self):
        for c in CASES:
            if c.expected=='type_mismatch':self.assertTrue(classified(c)['passed'])
    def test_generic_error_not_control_success(self):
        c=case_named('wrong_h1');m,n,rc,rows=example(c);rows[0]['data']='unknown module';self.assertFalse(classify(c,m,n,rc,encode(rows))['passed'])
    def test_negative_extra_error(self):
        c=case_named('wrong_h1');m,n,rc,rows=example(c);self.assertFalse(classify(c,m,n,rc,encode(rows+rows))['passed'])
    def test_negative_wrong_line(self):
        c=case_named('wrong_h1');m,n,rc,rows=example(c);rows[0]['pos']['line']+=1;self.assertFalse(classify(c,m,n,rc,encode(rows))['passed'])
    def test_negative_zero_exit(self):
        c=case_named('wrong_h1');m,n,rc,rows=example(c);self.assertFalse(classify(c,m,n,0,encode(rows))['passed'])
    def test_nonposting(self):
        for c in CASES:
            r=classified(c);self.assertTrue(all(r[k] is v for k,v in FLAGS.items()))


class SummaryTests(unittest.TestCase):
    def setUp(self):self.rows=[{'id':c.id,'expected':c.expected,**classified(c)} for c in CASES]
    def test_complete(self):
        s=summarize(self.rows,True);self.assertTrue(s['all_passed']);self.assertEqual(s['direct_target_rechecks_passed'],3);self.assertTrue(s['primary_target_locally_checked']);self.assertEqual(s['controls_passed'],4);self.assertFalse(s['proof_reuse_authorized'])
    def test_source_compile_gate(self):s=summarize(self.rows,False);self.assertFalse(s['all_passed']);self.assertEqual(s['direct_target_rechecks_passed'],0)
    def test_source_guard_gate(self):
        self.rows[0]['passed']=False;s=summarize(self.rows,True);self.assertFalse(s['all_passed']);self.assertEqual(s['direct_target_rechecks_passed'],0)
    def test_target_gate(self):
        next(r for r in self.rows if r['id']=='reuse_d')['passed']=False;s=summarize(self.rows,True);self.assertFalse(s['all_passed']);self.assertFalse(s['primary_target_locally_checked'])
    def test_equality_gate(self):self.rows[1]['passed']=False;self.assertFalse(summarize(self.rows,True)['primary_target_locally_checked'])
    def test_failed_negative_control(self):self.rows[-1]['passed']=False;self.assertFalse(summarize(self.rows,True)['all_passed'])
    def test_duplicate(self):
        with self.assertRaises(ValueError):summarize(self.rows[:-1]+[self.rows[0]],True)
    def test_incomplete(self):
        with self.assertRaises(ValueError):summarize(self.rows[:-1],True)
    def test_forged_authority(self):
        self.rows[0]['scoring_authorized']=True
        with self.assertRaises(ValueError):summarize(self.rows,True)
    def test_wrong_pass_status(self):
        self.rows[0]['status']='expected_type_mismatch'
        with self.assertRaises(ValueError):summarize(self.rows,True)


class CompilerTests(unittest.TestCase):
    def setUp(self):self.o={SOURCE_MODULE+'.olean':'a'*64}
    def test_clean_compile(self):self.assertTrue(rr.compile_good(0,False,b'',self.o))
    def test_nonzero_compile(self):self.assertFalse(rr.compile_good(1,False,b'',self.o))
    def test_missing_olean(self):self.assertFalse(rr.compile_good(0,False,b'',{}))
    def test_compile_timeout(self):self.assertFalse(rr.compile_good(0,True,b'',self.o))
    def test_compile_error(self):self.assertFalse(rr.compile_good(0,False,encode([msg(SOURCE_FILE,1,'error','error')]),self.o))
    def test_olean_mutation_detectable(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d)/ (SOURCE_MODULE+'.olean');p.write_bytes(b'old');a=rr.module_outputs(Path(d));p.write_bytes(b'new');self.assertNotEqual(a,rr.module_outputs(Path(d)))
    def test_empty_olean(self):
        with tempfile.TemporaryDirectory() as d:
            (Path(d)/(SOURCE_MODULE+'.olean')).touch()
            with self.assertRaises(ValueError):rr.module_outputs(Path(d))
    def test_symlink_olean(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d)/'data';p.write_bytes(b'data');(Path(d)/(SOURCE_MODULE+'.olean')).symlink_to(p)
            with self.assertRaises(ValueError):rr.module_outputs(Path(d))


class MockControllerTests(unittest.TestCase):
    """Only process orchestration with synthetic stdout. No Lean execution."""
    def run_fixture(self,mode):
        with tempfile.TemporaryDirectory() as td:
            scratch=Path(td);v07,_=extract_baselines(scratch);source=source_exact((v07/'evidence/A-H2.lean').read_bytes())
            project=scratch/'project';project.mkdir();out=scratch/'output';out.mkdir()
            (project/'lakefile.toml').write_text('fixture')
            (project/'lake-manifest.json').write_text('{}')
            h=sha((project/'lake-manifest.json').read_bytes());lib=project/'.lake/build/lib/lean';lib.mkdir(parents=True)
            state={'environment':{},'witnesses':[]};calls=[]
            def logged(args,cwd,stdout,stderr,timeout):
                args=list(map(str,args));calls.append(args);stderr.write_bytes(b'');stdout.write_bytes(b'')
                if '-o' in args:
                    self.assertEqual((project/SOURCE_FILE).read_bytes(),source)
                    self.assertEqual(args[-1],SOURCE_FILE)
                    if mode=='source_missing':return 0,False,0.01
                    (project/args[args.index('-o')+1]).write_bytes(b'mock olean')
                    return 0,False,0.01
                if args[-1].startswith('LTSReuseWitness_'):
                    name=args[-1];c=case_named(name.removeprefix('LTSReuseWitness_').removesuffix('.lean'));body=(project/name).read_bytes()
                    nonce=re.search(rb'LTS_REUSE_[a-f0-9]{48}',body)[0].decode();exp,meta=witness(c,nonce);self.assertEqual(body,exp)
                    if c.expected=='type_mismatch':rows=[msg(name,meta['target_line'],'type mismatch','error',10)];rc=1
                    else:
                        ax='fabricated' if c.expected=='forbidden_axiom' else 'propext'
                        if mode=='target_forbidden' and c.id=='reuse_d':ax='sorryAx'
                        rows=[msg(name,meta['marker_line'],nonce),msg(name,meta['audit_line'],"'"+meta['theorem']+"' depends on axioms: ["+ax+"]")];rc=0
                    stdout.write_bytes(encode(rows))
                    if mode=='module_mutation' and c.id=='reuse_d':(lib/(SOURCE_MODULE+'.olean')).write_bytes(b'altered')
                    return rc,False,0.01
                return 0,False,0.01
            eq=SimpleNamespace(configure_libraries=lambda *a:None,make_stage_repo=lambda *a:None,verify_staged=lambda *a:[{'module':'fixture'}],digest_file=lambda p:sha(Path(p).read_bytes()),require=need,verify_packages=lambda *a:None)
            cmd=SimpleNamespace(scratch=scratch,logged=logged)
            kwargs=(eq,cmd,scratch,project,scratch/'source',source,out,state,1200,Path('/fake/lean'),Path('/fake/lake'),b'fixture',h,{}, {})
            if mode in ('source_missing','module_mutation'):
                with self.assertRaises(ValueError):rr.run_live(*kwargs)
                self.assertNotIn('summary',state)
            else:
                passed=rr.run_live(*kwargs);self.assertEqual(passed,mode=='pass');self.assertEqual(len(state['witnesses']),9)
                self.assertEqual(state['summary']['primary_target_locally_checked'],mode=='pass')
                self.assertFalse(state['summary']['scoring_authorized'])
                self.assertEqual(sum('-o' in c for c in calls),1)
    def test_controller_positive_fixture(self):self.run_fixture('pass')
    def test_controller_rejects_missing_olean(self):self.run_fixture('source_missing')
    def test_controller_rejects_forbidden_target(self):self.run_fixture('target_forbidden')
    def test_controller_rejects_module_mutation(self):self.run_fixture('module_mutation')

if __name__=='__main__':unittest.main()
