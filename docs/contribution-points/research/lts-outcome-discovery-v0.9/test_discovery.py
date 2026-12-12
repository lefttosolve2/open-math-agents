"""V0.9 tests. Real retained evidence and disposable Git fixtures, no Lean execution."""
import copy, io, json, os, stat, subprocess, sys, tempfile, unittest, zipfile
from collections import Counter
from pathlib import Path
from unittest.mock import patch
import evidence_audit as ea
import discover as d


class RealEvidenceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp=tempfile.TemporaryDirectory(prefix='v09-test-audit-'); t=Path(cls.tmp.name)
        cls.v8root=ea.extract_pinned_baseline(ea.pinned(ea.ROOT/'baselines/v08.zip',ea.V08),t/'v08')
        cls.v8=ea.load_module(cls.v8root/'reuse.py');v07,_=cls.v8.extract_baselines(t,cls.v8root)
        cls.files=ea.archive_files(ea.pinned(ea.ROOT/'evidence/actual-v08-run.zip',ea.RUN),'proof-reuse-results-nkoondg_')
        cls.source=(v07/'evidence/A-H2.lean').read_bytes()
        p=subprocess.run([sys.executable,'-I','-B',str(v07/'actual_evidence.py')],cwd=v07,env={'PATH':'/usr/bin:/bin'},capture_output=True,check=True,timeout=120)
        cls.fresh=ea.strict_json(p.stdout)
        cls.actual=ea.audit_records(cls.files,cls.v8,cls.fresh,cls.source)
    @classmethod
    def tearDownClass(cls): cls.tmp.cleanup()
    def mutated(self,file,fn):
        f=dict(self.files);v=ea.strict_json(f[file]);fn(v);f[file]=ea.wire(v);return f
    def assert_rejected(self,files):
        with self.assertRaises((ValueError,KeyError,TypeError)):ea.audit_records(files,self.v8,self.fresh,self.source)
    def test_actual_complete_audit(self):
        self.assertEqual(self.actual['status'],'PASS_RETAINED_V08_CONSISTENCY_ONLY');self.assertEqual(self.actual['raw_files_audited'],48)
        self.assertEqual(self.actual['retained_local_checks'],10);self.assertEqual(self.actual['summary']['rechecked_targets'],['B.H2','C.H2','D.H2'])
    def test_actual_no_authority(self):
        for k,v in ea.FLAGS.items():self.assertIs(self.actual[k],v)
        for k,v in ea.COUNTS.items():self.assertEqual(self.actual[k],v)
        self.assertFalse(self.actual['compiled_module_bytes_available'])
    def test_missing_file(self):
        f=dict(self.files);del f['reuse_d.jsonl'];self.assert_rejected(f)
    def test_extra_file(self): self.assert_rejected({**self.files,'extra.py':b'raise Exception()'})
    def test_source_mutation(self): self.assert_rejected({**self.files,self.v8.SOURCE_FILE:self.source+b'\n'})
    def test_plan_reassigned_author(self): self.assert_rejected(self.mutated('plan.json',lambda v:v['source'].update(original_source_credit='@other')))
    def test_reported_registry_view_mutated(self): self.assert_rejected(self.mutated('actual-audit.json',lambda v:v['view']['occurrences'][0].update(id='0'*64)))
    def test_failed_run_not_admitted(self): self.assert_rejected(self.mutated('result.json',lambda v:v.update(status='FAIL_LOCAL_PROOF_REUSE')))
    def test_award_not_admitted(self): self.assert_rejected(self.mutated('result.json',lambda v:v.update(actual_awards=1)))
    def test_authentication_not_admitted(self): self.assert_rejected(self.mutated('result.json',lambda v:v.update(authenticity_established=True)))
    def test_stale_repo(self): self.assert_rejected(self.mutated('result.json',lambda v:v['repo_after'].update(head='0'*40)))
    def test_mismatched_environment(self): self.assert_rejected(self.mutated('result.json',lambda v:v['environment'].update(lean_toolchain='other')))
    def test_staged_source_tamper(self): self.assert_rejected(self.mutated('staged-sources.json',lambda v:v[0].update(sha256='0'*64)))
    def test_compilation_failed(self): self.assert_rejected(self.mutated('result.json',lambda v:v['source_compile'].update(return_code=1)))
    def test_compiled_hash_missing(self): self.assert_rejected(self.mutated('result.json',lambda v:v['source_compile'].update(compiled_outputs={})))
    def test_compile_stdout_tamper(self): self.assert_rejected({**self.files,'source-compile.jsonl':b'{}\n'})
    def test_witness_tamper(self): self.assert_rejected({**self.files,'LTSReuseWitness_reuse_d.lean':self.files['LTSReuseWitness_reuse_d.lean']+b'\n'})
    def test_witness_output_tamper(self): self.assert_rejected({**self.files,'reuse_d.jsonl':self.files['reuse_d.jsonl']+b'\n'})
    def test_resealed_forbidden_axiom(self):
        f=dict(self.files); key='reuse_d.jsonl';raw=f[key].replace(b'propext',b'sorryAx');self.assertNotEqual(raw,f[key]);f[key]=raw
        r=ea.strict_json(f['result.json']);next(w for w in r['witnesses'] if w['id']=='reuse_d')['stdout_sha256']=ea.sha(raw)
        f['result.json']=ea.wire(r);self.assert_rejected(f)
    def test_negative_control_cannot_pass_by_generic_failure(self):
        f=dict(self.files);key='wrong_h1.jsonl';f[key]=b''
        r=ea.strict_json(f['result.json']);next(w for w in r['witnesses'] if w['id']=='wrong_h1')['stdout_sha256']=ea.sha(b'');f['result.json']=ea.wire(r);self.assert_rejected(f)
    def test_summary_not_authority(self): self.assert_rejected(self.mutated('result.json',lambda v:v['summary'].update(rechecked_targets=['D.H4'])))
    def test_intermediate_inconsistent(self): self.assert_rejected(self.mutated('partial-result.json',lambda v:v.update(local_execution_reported=True)))
    def test_skipped_test_log(self): self.assert_rejected({**self.files,'v08-tests.log':self.files['v08-tests.log'].replace(b'\nOK\n',b'\nOK (skipped=1)\n')})


class ArchiveTests(unittest.TestCase):
    @staticmethod
    def archive(rows):
        b=io.BytesIO()
        with zipfile.ZipFile(b,'w') as z:
            for k,v in rows:z.writestr(k,v)
        return b.getvalue()
    def test_valid_bounded_archive(self): self.assertEqual(ea.archive_files(self.archive([('top/a',b'x')]),'top'),{'a':b'x'})
    def test_path_escape(self):
        with self.assertRaises(ValueError):ea.archive_files(self.archive([('top/../a',b'x')]),'top')
    def test_absolute_path(self):
        with self.assertRaises(ValueError):ea.archive_files(self.archive([('/top/a',b'x')]),'top')
    def test_wrong_root(self):
        with self.assertRaises(ValueError):ea.archive_files(self.archive([('other/a',b'x')]),'top')
    def test_symlink(self):
        x=zipfile.ZipInfo('top/link');x.create_system=3;x.external_attr=(stat.S_IFLNK|0o777)<<16
        with self.assertRaises(ValueError):ea.archive_files(self.archive([(x,b'/tmp/a')]),'top')
    def test_expansion_bound(self):
        with self.assertRaises(ValueError):ea.archive_files(self.archive([('top/a',b'abcd')]),'top',max_bytes=3)
    def test_entry_bound(self):
        with self.assertRaises(ValueError):ea.archive_files(self.archive([('top/a',b'a'),('top/b',b'b')]),'top',max_files=1)
    def test_wrong_pin(self):
        with tempfile.TemporaryDirectory() as td:
            p=Path(td)/'bad.zip';p.write_bytes(b'changed')
            with self.assertRaises(ValueError):ea.pinned(p,ea.RUN)
    def test_duplicate_json_fields(self):
        with self.assertRaises(ValueError):ea.strict_json(b'{"a":1,"a":2}')


class DiscoveryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls): cls.actual=ea.audit();cls.cat=d.Catalogue(cls.actual)
    def get(self,label):return self.cat.lookup(label)
    def test_real_census(self):
        rows=self.cat.lookup_many(self.cat.list_targets())
        self.assertEqual(Counter(r['status'] for r in rows),{'RELATIONSHIP_ONLY':8,'UNRESOLVED_RELATIONSHIP':4,'HISTORICAL_TARGET_PROOF_OBSERVED':2,'RETAINED_SOURCE_PROOF':1,'RETAINED_LOCAL_TRANSFER':1})
        self.assertEqual(sum(r['candidate'] is not None for r in rows),4)
    def test_real_target(self):
        r=self.get('D.H2');c=r['candidate'];self.assertEqual(r['status'],'RETAINED_LOCAL_TRANSFER');self.assertEqual(c['source_credit_as_recorded'],'@TnzGit');self.assertEqual(c['pr'],180935);self.assertEqual(c['target_witness']['id'],'reuse_d');self.assertEqual(r['current_target_state'],'unknown');self.assertIsNone(r['historical_target_proof_observation'])
    def test_historical_competitor_not_current_state(self):
        r=self.get('D.H2');o=r['historical_priority_observation'];self.assertIn('competing submission',o['note']);self.assertFalse(o['current_status_established']);self.assertEqual(r['current_target_state'],'unknown')
    def test_b_c_not_unfilled(self):
        for x in ('B.H2','C.H2'):
            r=self.get(x);self.assertEqual(r['status'],'HISTORICAL_TARGET_PROOF_OBSERVED');self.assertIsNotNone(r['historical_target_proof_observation'])
    def test_source_not_new_work(self):
        r=self.get('A.H2');self.assertEqual(r['status'],'RETAINED_SOURCE_PROOF');self.assertIsNone(r['candidate']['target_witness']);self.assertFalse(r['novelty_established'])
    def test_h1_h3_relationship_only(self):
        for x in ('D.H1','D.H3'):
            r=self.get(x);self.assertEqual(r['status'],'RELATIONSHIP_ONLY');self.assertIsNone(r['candidate']);self.assertEqual(len(r['related_propositions']),3)
    def test_h4_unresolved(self):
        r=self.get('D.H4');self.assertEqual(r['status'],'UNRESOLVED_RELATIONSHIP');self.assertEqual(r['related_propositions'],[]);self.assertIsNone(r['candidate'])
    def test_unknown_not_novelty(self):
        r=self.get('NotInPilot.H2');self.assertEqual(r['status'],'OUTSIDE_QUALIFIED_COHORT');self.assertFalse(r['novelty_established']);self.assertIsNone(r['candidate'])
    def test_all_lookup_aliases(self):
        for o in self.cat.by_id.values():
            expected=self.get(d.label(o));p=d.target_path(o)
            for q in (o['id'],o['declaration'],'_root_.'+o['declaration'],p,p[7:-5]):
                actual=self.get(q);self.assertEqual({k:v for k,v in actual.items() if k!='query'},{k:v for k,v in expected.items() if k!='query'})
    def test_reduction_path_ambiguous(self):
        p=self.get('D.H2')['target']['reduction_path'];r=self.get(p);self.assertEqual(r['status'],'AMBIGUOUS_TARGET');self.assertEqual(r['matching_targets'],['D.H1','D.H2','D.H3','D.H4']);self.assertIsNone(r['candidate'])
    def test_case_exact(self):self.assertEqual(self.get('d.h2')['status'],'OUTSIDE_QUALIFIED_COHORT')
    def test_invalid_queries(self):
        for q in ('',' D.H2','D.H2\n','../foo','/tmp/x','*','a'*513,None):
            with self.subTest(q=q),self.assertRaises(ValueError):self.get(q)
    def test_batch_bound(self):
        for q in ([],['D.H2']*65,'D.H2'):
            with self.assertRaises(ValueError):self.cat.lookup_many(q)
    def test_batch_input_order(self):
        q=['D.H2','A.H1','D.H2'];self.assertEqual([r['query'] for r in self.cat.lookup_many(q)],q)
    def test_all_authority_false(self):
        for r in self.cat.lookup_many(self.cat.list_targets()+['Unknown']):
            for k,v in ea.FLAGS.items():self.assertIs(r[k],v)
            for k,v in ea.COUNTS.items():self.assertEqual(r[k],v)
    def test_attribution_not_sole_author(self): self.assertFalse(self.get('D.H2')['candidate']['sole_authorship_established'])
    def test_no_current_availability_claim(self):self.assertEqual(self.get('D.H2')['snapshot_status'],'NOT_CHECKED');self.assertEqual(self.get('D.H2')['target_path_at_checked_commit'],'not_checked')
    def test_direct_and_inferred_not_conflated(self):
        rs={r['label']:r for r in self.get('D.H2')['related_propositions']};self.assertEqual(rs['A.H2']['direct_case'],'h2_a_d');self.assertEqual(rs['B.H2']['relationship_hint'],'inferred_local_group_relationship');self.assertIsNone(rs['B.H2']['direct_case'])
    def test_suppressed_anchor_not_used_for_transitive_relation(self):
        r=self.cat.lookup('D.H2',suppress=frozenset({self.cat.source_id}));self.assertEqual(r['status'],'WITHHELD_LOCAL_SUPPRESSION');self.assertIsNone(r['candidate']);self.assertEqual(r['related_propositions'],[])
    def test_suppressed_prior_run(self):
        r=self.cat.lookup('D.H2',suppress=frozenset({self.actual['prior_evidence_id']}));self.assertIsNone(r['candidate']);self.assertEqual(r['related_propositions'],[])
    def test_suppressed_reuse_bundle(self):
        r=self.cat.lookup('D.H2',suppress=frozenset({ea.RUN}));self.assertIsNone(r['candidate']);self.assertEqual(r['status'],'WITHHELD_LOCAL_SUPPRESSION')
    def test_suppressed_source_digest(self):
        r=self.cat.lookup('D.H2',suppress=frozenset({self.cat.source['sha256']}));self.assertIsNone(r['candidate'])
    def test_suppressed_target(self):
        i=self.get('D.H2')['target']['id'];r=self.cat.lookup('D.H2',suppress=frozenset({i}));self.assertIsNone(r['candidate']);self.assertEqual(r['related_propositions'],[])
    def test_local_restriction_only(self):
        with tempfile.TemporaryDirectory() as td:
            p=Path(td)/'suppress.json';p.write_bytes(ea.wire([ea.RUN]));self.assertEqual(self.cat.suppression_set(p),frozenset({ea.RUN}))
            p.write_bytes(ea.wire([ea.RUN,ea.RUN]));self.assertRaises(ValueError,self.cat.suppression_set,p)
            p.write_bytes(ea.wire(['unknown']));self.assertRaises(ValueError,self.cat.suppression_set,p)
    def test_suppression_file_missing(self):
        with tempfile.TemporaryDirectory() as td:self.assertRaises(ValueError,self.cat.suppression_set,Path(td)/'absent')
    def test_changed_commit_withholds(self):
        r=self.cat.lookup('D.H2',{'status':'DIFFERENT_COMMIT','head':'a'*40,'target_paths':{}});self.assertEqual(r['status'],'WITHHELD_LOCAL_SNAPSHOT');self.assertIsNone(r['candidate'])
    def test_present_target_not_open(self):
        p=self.get('D.H2')['target']['proof_path'];r=self.cat.lookup('D.H2',{'status':'MATCHED_FROZEN_COMMIT','head':ea.REF,'target_paths':{p:'present'}})
        self.assertEqual(r['status'],'TARGET_FILE_PRESENT_AT_FROZEN_COMMIT');self.assertEqual(r['current_target_state'],'unknown')
    def test_absence_at_commit_not_current_absence(self):
        p=self.get('D.H2')['target']['proof_path'];r=self.cat.lookup('D.H2',{'status':'MATCHED_FROZEN_COMMIT','head':ea.REF,'target_paths':{p:'absent'}})
        self.assertEqual(r['status'],'RETAINED_LOCAL_TRANSFER');self.assertEqual(r['current_target_state'],'unknown');self.assertFalse(r['current_target_state_established'])
    def test_unqualified_catalogue(self):
        a=copy.deepcopy(self.actual);a['production_equivalence_certified']=True
        with self.assertRaises(ValueError):d.Catalogue(a)
    def test_contributor_text(self):
        s=d.format_result(self.get('D.H2'));self.assertIn('@TnzGit',s);self.assertIn('reuse_d',s);self.assertIn('current site availability unknown',s);self.assertIn('No scoring, credit denial, or submission authorized',s)


class LocalGitTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp=tempfile.TemporaryDirectory(prefix='v09-git-fixture-');cls.repo=Path(cls.tmp.name)/'repo';cls.repo.mkdir()
        cls.actual=ea.audit();cls.fixture=copy.deepcopy(cls.actual)
        def write(p,b):
            f=cls.repo/p;f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(b);return d.git_blob(b),ea.sha(b)
        for row in cls.fixture['staged_sources']:
            row['git_blob'],row['sha256']=write(row['path'],('synthetic '+row['path']).encode())
        for row in cls.fixture['historical_proof_observations']:
            row['git_blob'],row['sha256']=write(row['path'],('synthetic '+row['path']).encode())
        src=cls.fixture['source'];src['git_blob'],src['sha256']=write(src['path'],('synthetic '+src['path']).encode())
        _,cls.fixture['catalog_sha256']=write('data/catalog.json',b'{}\n')
        cls.fixture['checker_git_blob'],_=write('tools/check.sh',b'# test only\n')
        cls.fixture['stage_git_blob'],_=write('tools/oma_stage.lean',b'-- test only\n')
        cls.dpath=next(d.target_path(o) for o in cls.actual['registry_view']['occurrences'] if d.label(o)=='D.H2')
        def git(*args):return subprocess.check_output(['git','-C',str(cls.repo),*args],stderr=subprocess.DEVNULL).decode().strip()
        cls.git=staticmethod(git);git('init','-q');git('config','user.name','Local fixture');git('config','user.email','fixture@example.invalid');git('add','.');git('-c','commit.gpgsign=false','commit','-qm','Fixture');cls.head=git('rev-parse','HEAD')
    @classmethod
    def tearDownClass(cls):cls.tmp.cleanup()
    def snap(self,a=None,ref=None):return d.inspect_local_snapshot(self.repo,a or self.fixture,ref or self.head)
    def test_real_disposable_git_read(self):
        r=self.snap();self.assertEqual(r['status'],'MATCHED_FROZEN_COMMIT');self.assertEqual(r['target_paths'][self.dpath],'absent');self.assertEqual(r['required_committed_artifacts_checked'],20);self.assertFalse(r['current_target_state_established'])
        self.assertEqual(self.git('status','--porcelain'),'')
    def test_earlier_proofs_present(self):
        r=self.snap();self.assertTrue(all(r['target_paths'][o['path']]=='present' for o in self.fixture['historical_proof_observations']))
    def test_checkout_pin_is_not_fixture_pin(self):self.assertEqual(d.inspect_local_snapshot(self.repo,self.fixture)['status'],'DIFFERENT_COMMIT')
    def test_required_sha_mismatch(self):
        a=copy.deepcopy(self.fixture);a['staged_sources'][0]['sha256']='0'*64;self.assertEqual(self.snap(a)['status'],'UNAVAILABLE_OR_MISMATCH')
    def test_required_blob_mismatch(self):
        a=copy.deepcopy(self.fixture);a['historical_proof_observations'][1]['git_blob']='0'*40;self.assertEqual(self.snap(a)['status'],'UNAVAILABLE_OR_MISMATCH')
    def test_missing_dependency(self):
        a=copy.deepcopy(self.fixture);a['staged_sources'][0]['path']='reductions/not_here.lean';self.assertEqual(self.snap(a)['status'],'UNAVAILABLE_OR_MISMATCH')
    def test_working_file_not_used_or_modified(self):
        p=self.repo/self.fixture['source']['path'];before=p.read_bytes();p.write_bytes(b'uncommitted edit')
        try:
            self.assertEqual(self.snap()['status'],'MATCHED_FROZEN_COMMIT');self.assertEqual(p.read_bytes(),b'uncommitted edit')
        finally:p.write_bytes(before)
    def test_nonrepo_path(self):self.assertEqual(d.inspect_local_snapshot(self.repo/'not-a-repo',self.fixture)['status'],'UNAVAILABLE_OR_MISMATCH')
    def test_nested_directory_not_root(self):self.assertEqual(d.inspect_local_snapshot(self.repo/'proofs',self.fixture,self.head)['status'],'UNAVAILABLE_OR_MISMATCH')
    def test_head_moved_while_reading(self):
        original=d.git_read;calls=0
        def read(repo,args,*a,**kw):
            nonlocal calls
            if args[:2]==['rev-parse','--verify']:
                calls+=1
                if calls==2:return b'0000000000000000000000000000000000000000\n'
            return original(repo,args,*a,**kw)
        with patch.object(d,'git_read',side_effect=read):self.assertEqual(self.snap()['status'],'UNAVAILABLE_OR_MISMATCH')


if __name__=='__main__':unittest.main()
