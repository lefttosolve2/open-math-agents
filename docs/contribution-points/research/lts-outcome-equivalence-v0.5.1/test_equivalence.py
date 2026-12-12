import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from dataclasses import replace

from equivalence import *
import run_equivalence as runner

NONCE='LTS_EQ_'+'a'*48
C=real_cases()[0]
NEG=next(c for c in controls() if c.id=='same_text_other_context')
BAD=next(c for c in controls() if c.id=='forbidden_axiom')
FILE='Witness.lean'


def messages(case=C, axioms=None):
    _,meta=witness(case,NONCE)
    report=f"'{meta['theorem']}' does not depend on any axioms" if axioms is None else (
        f"'{meta['theorem']}' depends on axioms: [{', '.join(axioms)}]")
    return meta,[{'fileName':FILE,'pos':{'line':meta['marker_line'],'column':0},'severity':'information','caption':'','data':meta['nonce']},
                 {'fileName':FILE,'pos':{'line':meta['audit_line'],'column':0},'severity':'information','caption':'','data':report}]


def encode(ms):return b'\n'.join(json.dumps(m).encode() for m in ms)+b'\n'


def good(case=C,axioms=None):
    meta,ms=messages(case,axioms)
    return classify(case,meta,FILE,0,encode(ms))


def negative_error():
    _,meta=witness(NEG,NONCE)
    return meta,{'fileName':FILE,'pos':{'line':meta['target_line'],'column':20},'severity':'error',
                 'caption':'','data':'Type mismatch\n  Eq.refl Left.claim\n has type ...'}


class PlanTests(unittest.TestCase):
    def test_baseline_archive_and_real_census(self):
        with tempfile.TemporaryDirectory() as d:
            root,retained=runner.verify_baseline(Path(d))
            self.assertEqual(len(retained),6)
            self.assertEqual(len(verify_baseline_plan(root)),6)
    def test_baseline_mutated_source_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            root,_=runner.verify_baseline(Path(d))
            p=root/'evidence/source-examples/erdos1052-branch-a.lean';p.write_bytes(p.read_bytes()+b'\n')
            with self.assertRaises(ValueError):verify_baseline_plan(root)
    def test_baseline_mutated_plan_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            root,_=runner.verify_baseline(Path(d))
            p=root/'results/comparison-jobs.csv';p.write_text(p.read_text().replace('pending_comparison','certified'))
            with self.assertRaises(ValueError):verify_baseline_plan(root)
    def test_exact_nine_real_edges(self):
        self.assertEqual(len(real_cases()),9)
        self.assertEqual(len({(c.left,c.right) for c in real_cases()}),9)
        self.assertTrue(all(c.left.endswith(('.H1','.H2','.H3')) and c.left[-2:]==c.right[-2:] for c in real_cases()))
    def test_fixed_plan_has_ten_controls(self):
        self.assertEqual(len(controls()),10)
        self.assertEqual(len({c.id for c in cases()}),19)
    def test_real_witness_uses_exact_eq_refl_and_root_names(self):
        for c in real_cases():
            body,m=witness(c,NONCE)
            self.assertIn(f'(_root_.{c.left} : Prop) = (_root_.{c.right} : Prop) := _root_.Eq.refl _root_.{c.left}',body)
            self.assertEqual(body.splitlines()[m['marker_line']-1],f'#print "{NONCE}"')
            self.assertEqual(body.splitlines()[m['audit_line']-1],f'#print axioms {c.id}')
            self.assertNotIn('sorry',body)
    def test_modified_case_cannot_generate_witness(self):
        with self.assertRaises(ValueError):witness(replace(C,right=decl('b','H4')),NONCE)
    def test_unknown_nonce_rejected(self):
        with self.assertRaises(ValueError):witness(C,'fake')
    def test_git_blob_exact_bytes(self):
        self.assertEqual(git_blob(b'hello\n'),'ce013625030ba8dba906f756967f9e9ca394464a')


class ParserTests(unittest.TestCase):
    def test_positive_no_axioms(self):self.assertEqual(good()['status'],'local_definitional_equality')
    def test_positive_allowed_axioms(self):
        r=good(axioms=['Classical.choice','Quot.sound','propext']);self.assertTrue(r['passed']);self.assertEqual(r['axioms'],['Classical.choice','Quot.sound','propext'])
    def test_nonposting(self):
        r=good();self.assertIs(r['earned'],False);self.assertIsNone(r['amount_minor']);self.assertFalse(r['production_equivalence_certified']);self.assertFalse(r['distinct_value_established'])
    def test_unauthorized_axiom_rejects(self):self.assertEqual(good(axioms=['sorryAx'])['status'],'forbidden_axioms')
    def test_negative_axiom_control(self):self.assertEqual(good(BAD,[NS+'.fabricated'])['status'],'expected_axiom_rejection')
    def test_wrong_negative_axiom_control_rejected(self):self.assertFalse(good(BAD,['sorryAx'])['passed'])
    def test_missing_forbidden_axiom_control_rejected(self):self.assertFalse(good(BAD)['passed'])
    def test_missing_marker(self):
        m,ms=messages();self.assertFalse(classify(C,m,FILE,0,encode(ms[1:]))['passed'])
    def test_duplicate_marker(self):
        m,ms=messages();self.assertFalse(classify(C,m,FILE,0,encode([ms[0]]+ms))['passed'])
    def test_wrong_marker_file(self):
        m,ms=messages();ms[0]['fileName']='Imported.lean';self.assertFalse(classify(C,m,FILE,0,encode(ms))['passed'])
    def test_wrong_marker_position(self):
        m,ms=messages();ms[0]['pos']['line']+=1;self.assertFalse(classify(C,m,FILE,0,encode(ms))['passed'])
    def test_wrong_marker_severity(self):
        m,ms=messages();ms[0]['severity']='warning';self.assertFalse(classify(C,m,FILE,0,encode(ms))['passed'])
    def test_wrong_audit_position(self):
        m,ms=messages();ms[1]['pos']['column']=2;self.assertFalse(classify(C,m,FILE,0,encode(ms))['passed'])
    def test_wrong_audit_caption(self):
        m,ms=messages();ms[1]['caption']='untrusted';self.assertFalse(classify(C,m,FILE,0,encode(ms))['passed'])
    def test_wrong_theorem(self):
        m,ms=messages();ms[1]['data']=ms[1]['data'].replace(m['theorem'],'Other.theorem');self.assertFalse(classify(C,m,FILE,0,encode(ms))['passed'])
    def test_duplicate_audit(self):
        m,ms=messages();self.assertFalse(classify(C,m,FILE,0,encode(ms+[ms[1]]))['passed'])
    def test_reversed_output(self):
        m,ms=messages();self.assertFalse(classify(C,m,FILE,0,encode(ms[::-1]))['passed'])
    def test_unrelated_report_not_authority(self):
        m,ms=messages();ms.insert(0,{'data':"'other' depends on axioms: [sorryAx]",'severity':'information'});self.assertFalse(classify(C,m,FILE,0,encode(ms))['passed'])
    def test_nonzero_exit(self):
        m,ms=messages();self.assertFalse(classify(C,m,FILE,1,encode(ms))['passed'])
    def test_zero_exit_with_error(self):
        m,ms=messages();ms.append({'data':'error','severity':'error'});self.assertFalse(classify(C,m,FILE,0,encode(ms))['passed'])
    def test_timeout_not_success(self):
        m,ms=messages();self.assertEqual(classify(C,m,FILE,0,encode(ms),timed_out=True)['status'],'timeout')
    def test_malformed_json(self):
        m,ms=messages();self.assertFalse(classify(C,m,FILE,0,encode(ms)+b'garbage')['passed'])
    def test_non_utf8(self):
        m,ms=messages();self.assertFalse(classify(C,m,FILE,0,b'\xff')['passed'])
    def test_excessive_output(self):
        m,ms=messages();self.assertFalse(classify(C,m,FILE,0,b' '* (MAX_LOG+1))['passed'])
    def test_duplicate_axiom(self):self.assertFalse(good(axioms=['propext','propext'])['passed'])
    def test_invalid_axiom_name(self):self.assertFalse(good(axioms=['fake name'])['passed'])
    def test_exact_type_mismatch(self):
        m,e=negative_error();self.assertEqual(classify(NEG,m,FILE,1,encode([e]))['status'],'expected_nonconversion')
    def test_missing_module_not_negative_success(self):
        m,e=negative_error();e['data']='unknown module';self.assertFalse(classify(NEG,m,FILE,1,encode([e]))['passed'])
    def test_wrong_line_not_negative_success(self):
        m,e=negative_error();e['pos']['line']-=1;self.assertFalse(classify(NEG,m,FILE,1,encode([e]))['passed'])
    def test_wrong_file_not_negative_success(self):
        m,e=negative_error();e['fileName']='Other.lean';self.assertFalse(classify(NEG,m,FILE,1,encode([e]))['passed'])
    def test_additional_error_not_negative_success(self):
        m,e=negative_error();self.assertFalse(classify(NEG,m,FILE,1,encode([e,e]))['passed'])
    def test_zero_exit_not_negative_success(self):
        m,e=negative_error();self.assertFalse(classify(NEG,m,FILE,0,encode([e]))['passed'])


class AxiomDisplayRegressionTests(unittest.TestCase):
    def test_namespace_relative_negative_control(self):
        # Lean's JSON report can abbreviate the axiom in the current namespace.
        source,meta=witness(BAD,NONCE)
        name='LTSWitness_forbidden_axiom.lean'
        self.assertIn('axiom fabricated : P = Q',source)
        def msg(line,data):
            return {'caption':'','data':data,'endPos':{'column':6,'line':line},
                    'fileName':name,'isSilent':False,'keepFullRange':False,
                    'kind':'[anonymous]','pos':{'column':0,'line':line},'severity':'information'}
        raw=encode([msg(meta['marker_line'],meta['nonce']),
                    msg(meta['audit_line'],f"'{meta['theorem']}' depends on axioms: [fabricated]")])
        out=classify(BAD,meta,name,0,raw)
        self.assertEqual(out['status'],'expected_axiom_rejection')
        self.assertEqual(out['axioms'],['fabricated'])
        self.assertTrue(out['passed']);self.assertFalse(out['production_equivalence_certified'])
        self.assertFalse(out['earned']);self.assertIsNone(out['amount_minor'])
    def test_unqualified_forbidden_in_real_witness(self):
        self.assertEqual(good(C,['fabricated'])['status'],'forbidden_axioms')
        self.assertFalse(good(C,['fabricated'])['passed'])
    def test_qualified_forbidden_in_real_witness(self):
        self.assertEqual(good(C,[NS+'.fabricated'])['status'],'forbidden_axioms')
        self.assertFalse(good(C,[NS+'.fabricated'])['passed'])
    def test_other_namespace_not_the_control(self):
        self.assertFalse(good(BAD,['Other.fabricated'])['passed'])
    def test_extra_forbidden_axiom_not_the_control(self):
        self.assertFalse(good(BAD,['fabricated','sorryAx'])['passed'])
    def test_both_spellings_not_exact_single_axiom(self):
        self.assertFalse(good(BAD,['fabricated',NS+'.fabricated'])['passed'])
    def test_relative_name_wrong_theorem_rejected(self):
        m,ms=messages(BAD,['fabricated']);ms[1]['data']=ms[1]['data'].replace(m['theorem'],'Other.theorem')
        self.assertFalse(classify(BAD,m,FILE,0,encode(ms))['passed'])
    def test_relative_name_wrong_marker_rejected(self):
        m,ms=messages(BAD,['fabricated']);ms[0]['data']='LTS_EQ_'+'b'*48
        self.assertFalse(classify(BAD,m,FILE,0,encode(ms))['passed'])


class SummaryTests(unittest.TestCase):
    def rows(self):
        return [{'id':c.id,'group':c.group,'expected':c.expected,'passed':True,
                 'status':{'equality':'local_definitional_equality','type_mismatch':'expected_nonconversion','forbidden_axiom':'expected_axiom_rejection'}[c.expected]} for c in cases()]
    def test_all_groups_only_on_nine_edges(self):
        r=summarize(self.rows());self.assertEqual(r['complete_local_groups'],3);self.assertTrue(r['all_passed']);self.assertFalse(r['production_equivalence_certified'])
    def test_partial_group_does_not_close(self):
        rows=self.rows();rows[0]['passed']=False;rows[0]['status']='unresolved';r=summarize(rows);self.assertEqual(r['complete_local_groups'],2);self.assertFalse(r['all_passed'])
    def test_failed_control_blocks(self):
        rows=self.rows();rows[-1]['passed']=False;rows[-1]['status']='unresolved';self.assertFalse(summarize(rows)['all_passed'])
    def test_missing_edge_rejected(self):
        with self.assertRaises(ValueError):summarize(self.rows()[:-1])
    def test_duplicate_edge_rejected(self):
        r=self.rows();r[0]=r[1]
        with self.assertRaises(ValueError):summarize(r)
    def test_wrong_passing_status_rejected(self):
        r=self.rows();r[0]['status']='expected_nonconversion'
        with self.assertRaises(ValueError):summarize(r)


class RunnerTests(unittest.TestCase):
    def test_strict_test_count(self):self.assertTrue(runner.strict_unittest_count('Ran 56 tests in 0.1s\n\nOK\n',0,56))
    def test_wrong_count(self):self.assertFalse(runner.strict_unittest_count('Ran 55 tests in 0.1s\n\nOK\n',0,56))
    def test_skip_not_success(self):self.assertFalse(runner.strict_unittest_count('Ran 56 tests in 0.1s\n\nOK (skipped=1)\n',0,56))
    def test_nonzero_count_not_success(self):self.assertFalse(runner.strict_unittest_count('Ran 56 tests in 0.1s\n\nOK\n',1,56))
    def test_duplicate_summary(self):self.assertFalse(runner.strict_unittest_count('Ran 56 tests in 0.1s\nRan 56 tests in 0.1s\nOK\n',0,56))
    def test_pinned_toolchain(self):self.assertEqual(runner.safe_toolchain_name('leanprover/lean4:v4.33.0-rc1'),('leanprover--lean4---v4.33.0-rc1','v4.33.0-rc1'))
    def test_unpinned_toolchain(self):
        with self.assertRaises(runner.Blocked):runner.safe_toolchain_name('leanprover/lean4:stable')
    def test_manifest_git_pins(self):
        self.assertEqual(runner.manifest_packages(wire({'packagesDir':'.lake/packages','packages':[{'type':'git','name':'mathlib','rev':'a'*40}]})),{'mathlib':'a'*40})
    def test_manifest_local_path_unsupported(self):
        with self.assertRaises(runner.Blocked):runner.manifest_packages(wire({'packages':[{'type':'path','name':'mathlib','rev':'a'*40}]}))
    def test_manifest_duplicate_rejected(self):
        item={'type':'git','name':'mathlib','rev':'a'*40}
        with self.assertRaises(runner.Blocked):runner.manifest_packages(wire({'packages':[item,item]}))
    def test_manifest_unpinned_rejected(self):
        with self.assertRaises(runner.Blocked):runner.manifest_packages(wire({'packages':[{'type':'git','name':'mathlib','rev':'main'}]}))
    def test_environment_no_credentials_or_lean_path(self):
        env=runner.env_for(Path('/tmp/example'));self.assertEqual(env['GIT_ALLOW_PROTOCOL'],'file');self.assertNotIn('GH_TOKEN',env);self.assertNotIn('LEAN_PATH',env)
    def test_sandbox_rule_path_and_network(self):
        p=runner.sandbox_text(Path('/tmp/space name'));self.assertIn('(deny network*)',p);self.assertIn('(deny file-write*)',p);self.assertIn('space name',p)
    def test_external_symlink_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d)/'copy';p.mkdir();(p/'escape').symlink_to('/etc/passwd')
            with self.assertRaises(runner.Blocked):runner.verify_symlinks(p)
    def test_internal_symlink(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d);(p/'file').write_text('hi');(p/'alias').symlink_to('file');runner.verify_symlinks(p)
    def test_disposable_git_stage_uses_frozen_objects_without_mutating_original(self):
        with tempfile.TemporaryDirectory(prefix='stage space ') as d:
            base=Path(d);repo=base/'original';repo.mkdir();scratch=base/'scratch';scratch.mkdir();cmd=runner.Commands(scratch)
            cmd.capture(['git','init','--template=',repo]);(repo/'reductions').mkdir();(repo/'reductions/example.lean').write_text('def A : Prop := True\n')
            cmd.git(repo,'add','.');cmd.git(repo,'-c','user.name=Fixture','-c','user.email=fixture@example.invalid','commit','-m','fixture')
            before=runner.git_snapshot(cmd,repo);dest=scratch/'source'
            runner.make_stage_repo(cmd,repo,dest,before['head'])
            self.assertFalse((dest/'reductions/example.lean').exists())
            cmd.git(dest,'--literal-pathspecs','restore','--ignore-skip-worktree-bits','--source=HEAD','--worktree','--','reductions/example.lean')
            self.assertEqual((dest/'reductions/example.lean').read_text(),'def A : Prop := True\n')
            self.assertEqual(runner.git_snapshot(cmd,repo),before)
    def test_libraries_match_frozen_checker_options(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d);(p/'lakefile.toml').write_text('name = "fixture"\n');runner.configure_libraries(p)
            self.assertEqual((p/'lakefile.toml').read_text().count('leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }'),2)
    def test_log_capture_and_timeout(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d);cmd=runner.Commands(p);out=p/'out';err=p/'err'
            rc,timed,_=cmd.logged(['/bin/sh','-c','printf hello; printf error >&2'],p,out,err,1)
            self.assertEqual((rc,timed,out.read_bytes(),err.read_bytes()),(0,False,b'hello',b'error'))
            rc,timed,_=cmd.logged(['/bin/sh','-c','sleep 10'],p,out,err,.1);self.assertTrue(timed);self.assertNotEqual(rc,0)

    def test_manifest_not_object_rejected(self):
        with self.assertRaises(runner.Blocked):runner.manifest_packages(b'[]')
    def test_manifest_invalid_dependency_record_rejected(self):
        with self.assertRaises(runner.Blocked):runner.manifest_packages(b'{"packages":[null]}')
    def test_exact_package_manifest_and_mutation(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d);names=['README.md','equivalence.py','run_equivalence.py','test_equivalence.py','v04-baseline.zip','offline-tests.log']
            for name in names:(p/name).write_text(name)
            (p/'SHA256SUMS.txt').write_text(''.join(f'{runner.digest_file(p/name)}  {name}\n' for name in names))
            runner.verify_package(p)
            (p/'equivalence.py').write_text('changed')
            with self.assertRaises(runner.Blocked):runner.verify_package(p)
    def test_private_project_archive_and_dependency_copy(self):
        # Tiny real local Git project, including one pinned dependency. Does not mock Git.
        with tempfile.TemporaryDirectory(prefix='fc path ') as d:
            base=Path(d);scratch=base/'scratch';scratch.mkdir();cmd=runner.Commands(scratch)
            fc=base/'upstream';fc.mkdir();cmd.capture(['git','init','--template=',fc])
            (fc/'.gitignore').write_text('.lake/\n');(fc/'lakefile.toml').write_text('name = "fixture"\n')
            dep=fc/'.lake/packages/dep';dep.mkdir(parents=True);cmd.capture(['git','init','--template=',dep]);(dep/'dep.lean').write_text('def P : Prop := True\n')
            cmd.git(dep,'add','.');cmd.git(dep,'-c','user.name=Fixture','-c','user.email=fixture@example.invalid','commit','-m','dependency')
            pin=runner.git_snapshot(cmd,dep)['head'];(fc/'lake-manifest.json').write_bytes(wire({'packagesDir':'.lake/packages','packages':[{'type':'git','name':'dep','rev':pin}]}))
            (fc/'lean-toolchain').write_text('leanprover/lean4:v4.33.0\n');cmd.git(fc,'add','.');cmd.git(fc,'-c','user.name=Fixture','-c','user.email=fixture@example.invalid','commit','-m','fixture')
            before=runner.git_snapshot(cmd,fc);project=scratch/'fc'
            pins,_=runner.prepare_fc(cmd,fc,before['head'],project)
            self.assertEqual(pins,{'dep':pin});self.assertEqual((project/'.lake/packages/dep/dep.lean').read_text(),'def P : Prop := True\n')
            self.assertEqual(runner.git_snapshot(cmd,fc),before)
            self.assertEqual(runner.git_snapshot(cmd,dep)['head'],pin)

if __name__=='__main__':unittest.main()
