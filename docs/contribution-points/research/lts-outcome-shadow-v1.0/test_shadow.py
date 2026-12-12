import copy, io, json, stat, tempfile, unittest, warnings, zipfile
from pathlib import Path
import shadow as s

class ShadowTests(unittest.TestCase):
 @classmethod
 def setUpClass(cls):
  with tempfile.TemporaryDirectory() as td: cls.prior=s.previous(s.extract_v09(Path(td)/'baseline'))
  cls.o=s.strict(s.pinned('evidence/github-observations.json'));cls.obs=s.validate_snapshot(cls.o,cls.prior)
  cls.oraw=s.pinned('evidence/ordinary-verdict.zip');cls.braw=s.pinned('evidence/batch-verdicts.zip');cls.proof=s.pinned('evidence/ordinary-submitted-proof.lean')
 def ordinary(self,o=None,raw=None,proof=None):return s.ordinary(self.o['ordinary'] if o is None else o,self.oraw if raw is None else raw,self.proof if proof is None else proof,self.o['main']['ref'])
 def batch(self,o=None,raw=None):return s.batch(self.o['batch'] if o is None else o,self.braw if raw is None else raw,self.o['targets'])
 def reject_ordinary(self,fn):
  o=copy.deepcopy(self.o['ordinary']);fn(o)
  with self.assertRaises((ValueError,TypeError,KeyError)):self.ordinary(o)
 def reject_snapshot(self,fn):
  o=copy.deepcopy(self.o);fn(o)
  with self.assertRaises((ValueError,TypeError,KeyError)):s.validate_snapshot(o,self.prior)
 def rezip(self,files):
  buf=io.BytesIO()
  with zipfile.ZipFile(buf,'w',zipfile.ZIP_DEFLATED) as z:
   for name,b in files:z.writestr(name,b)
  return buf.getvalue()
 def changed_verdict(self,mutator):
  files=s.members(self.oraw);v=s.strict(files['verdict.json']);mutator(v);files['verdict.json']=s.wire(v);b=self.rezip(files.items());o=copy.deepcopy(self.o['ordinary']);o['artifact']['size']=len(b);o['artifact']['digest']=s.sha(b)
  with self.assertRaises(ValueError):self.ordinary(o,b)
 def test_actual_ordinary_archive(self):
  r=self.ordinary();self.assertEqual(r['status'],'MATCHED_GITHUB_ARTIFACT_UNTRUSTED_STAGE');self.assertEqual(r['observed_verdict'],'accepted');self.assertFalse(r['authenticity_established']);self.assertEqual(r['actual_authenticated_checker_receipts'],0)
 def test_actual_batch_archive(self):
  r=self.batch();self.assertEqual(r['target_pr_verdict_rows'],0);self.assertEqual(r['excluded_other_pr_numbers'],[205592]);self.assertTrue(r['done_head_matched']);self.assertFalse(r['receipt_authorized'])
 def test_pins(self):
  for n,d in s.PIN.items():self.assertEqual(s.sha(s.pinned(n)),d)
 def test_altered_archive_rejected(self):
  with self.assertRaises(ValueError):self.ordinary(raw=self.oraw+b'x')
 def test_altered_proof_rejected(self):
  with self.assertRaises(ValueError):self.ordinary(proof=self.proof+b'x')
 def test_wrong_artifact_run(self):self.reject_ordinary(lambda o:o['artifact'].update(run_id=123))
 def test_wrong_repo(self):self.reject_ordinary(lambda o:o['run'].update(repository='other/repo'))
 def test_wrong_head_repo(self):self.reject_ordinary(lambda o:o['run'].update(head_repository='other/repo'))
 def test_expired_artifact(self):self.reject_ordinary(lambda o:o['artifact'].update(expired=True))
 def test_failed_run(self):self.reject_ordinary(lambda o:o['run'].update(conclusion='failure'))
 def test_wrong_pr_head(self):self.reject_ordinary(lambda o:o['pr'].update(head='a'*40))
 def test_wrong_job_head(self):self.reject_ordinary(lambda o:o['job'].update(head_sha='a'*40))
 def test_wrong_job_step(self):self.reject_ordinary(lambda o:o['job']['steps'].update({'Compile and audit axioms':'skipped'}))
 def test_wrong_merge(self):self.reject_ordinary(lambda o:o['landing'].update(sha='b'*40))
 def test_wrong_merge_parent(self):self.reject_ordinary(lambda o:o['landing']['parents'].reverse())
 def test_wrong_landing_blob(self):self.reject_ordinary(lambda o:o['landing'].update(blob='b'*40))
 def test_wrong_current_blob(self):self.reject_ordinary(lambda o:o['current_proof'].update(blob='b'*40))
 def test_wrong_context(self):self.reject_ordinary(lambda o:o['statements']['landing'].update(blob='c'*40))
 def test_trust_upgrade(self):self.reject_ordinary(lambda o:o['workflow_trust'].update(stage='trusted'))
 def test_wrong_proof_verdict(self):self.changed_verdict(lambda v:v.update(verdict='rejected'))
 def test_wrong_file(self):self.changed_verdict(lambda v:v.update(file='proofs/other.lean'))
 def test_wrong_polarity(self):self.changed_verdict(lambda v:v.update(polarity='disproof'))
 def test_wrong_decl(self):self.changed_verdict(lambda v:v.update(decl='OMA.other'))
 def test_wrong_axioms(self):self.changed_verdict(lambda v:v.update(log="'OMA.solution' depends on axioms: [sorryAx]"))
 def test_duplicate_axiom(self):self.changed_verdict(lambda v:v.update(log="'OMA.solution' depends on axioms: [propext, propext]"))
 def test_duplicate_report(self):self.changed_verdict(lambda v:v.update(log=v['log']+'\n'+v['log']))
 def test_missing_audit(self):self.changed_verdict(lambda v:v.update(log=''))
 def test_duplicate_json(self):
  with self.assertRaises(ValueError):s.strict(b'{"a":1,"a":2}')
 def test_nonfinite_json(self):
  with self.assertRaises(ValueError):s.strict(b'{"a":NaN}')
 def test_archive_path_traversal(self):
  with self.assertRaises(ValueError):s.members(self.rezip([('../escape',b'x')]))
 def test_archive_duplicate(self):
  with warnings.catch_warnings():
   warnings.simplefilter('ignore');b=self.rezip([('a',b'x'),('a',b'y')])
  with self.assertRaises(ValueError):s.members(b)
 def test_archive_extra(self):
  with self.assertRaises(ValueError):s.members(self.rezip([('a',b'x'),('b',b'x')]),{'a'})
 def test_archive_symlink(self):
  b=io.BytesIO();i=zipfile.ZipInfo('x');i.create_system=3;i.external_attr=(stat.S_IFLNK|0o777)<<16
  with zipfile.ZipFile(b,'w') as z:z.writestr(i,b'target')
  with self.assertRaises(ValueError):s.members(b.getvalue())
 def test_archive_bound(self):
  with self.assertRaises(ValueError):s.members(self.rezip([('a',b'x'*100)]),max_bytes=99)
 def test_batch_wrong_shard(self):
  o=copy.deepcopy(self.o['batch']);o['artifact']['name']='bv-8'
  with self.assertRaises(ValueError):self.batch(o)
 def test_batch_wrong_head(self):
  o=copy.deepcopy(self.o['batch']);o['pr']['head']='c'*40
  with self.assertRaises(ValueError):self.batch(o)
 def test_batch_comment_not_receipt(self):self.assertFalse(self.batch()['authenticity_established'])
 def test_batch_resealed_unexpected_target_row(self):
  files=s.members(self.braw);files['verdicts.jsonl']+=b'\n{"pr":180935,"verdict":"accepted"}\n';b=self.rezip(files.items());o=copy.deepcopy(self.o['batch']);o['artifact']['size']=len(b);o['artifact']['digest']=s.sha(b)
  with self.assertRaises(ValueError):self.batch(o,b)
 def test_target_census(self):self.assertEqual(set(self.obs),set(s.H2))
 def test_wrong_occurrence(self):self.reject_snapshot(lambda o:o['targets'][0].update(id='a'*64))
 def test_wrong_target_path(self):self.reject_snapshot(lambda o:o['targets'][1].update(proof_path='proofs/other.lean'))
 def test_changed_reduction(self):self.reject_snapshot(lambda o:o['targets'][2].update(reduction_blob='f'*40))
 def test_changed_source(self):self.reject_snapshot(lambda o:o['targets'][0].update(proof_blob='f'*40))
 def test_wrong_snapshot_ref(self):self.reject_snapshot(lambda o:o['targets'][0].update(ref='f'*40))
 def test_bad_snapshot_time(self):self.reject_snapshot(lambda o:o['after'].update(commit_time='2026-12-01T00:00:00Z'))
 def test_missing_target(self):self.reject_snapshot(lambda o:o['targets'].pop())
 def test_duplicate_target(self):self.reject_snapshot(lambda o:o['targets'].__setitem__(1,o['targets'][0]))
 def test_changed_second_D(self):self.reject_snapshot(lambda o:o['after'].update(d_proof_blob='f'*40))
 def test_wrong_competing_pr_path(self):self.reject_snapshot(lambda o:o['priority'].update(changed_paths=['proofs/other.lean']))
 def test_wrong_competing_pr(self):self.reject_snapshot(lambda o:o['priority'].update(pr=157801))
 def test_D_suppressed_as_task(self):
  r=s.lookup('D.H2',self.prior,self.o,self.obs);self.assertEqual(r['status'],'PROOF_FILE_PRESENT_AT_OBSERVED_COMMIT');self.assertFalse(r['recommend_new_task']);self.assertIsNone(r['candidate']);self.assertEqual(r['research_lead']['source_credit_as_recorded'],'@TnzGit');self.assertEqual(r['competing_pr_observation']['pr'],163801)
 def test_all_H2_present(self):
  for l in s.H2:self.assertEqual(s.lookup(l,self.prior,self.o,self.obs)['proof_file_at_observed_commit'],'present')
 def test_outside_scope(self):
  for l in set(s.LABELS)-set(s.H2):self.assertEqual(s.lookup(l,self.prior,self.o,self.obs)['status'],'OUTSIDE_FRESH_READ_SCOPE')
 def test_no_live_authority(self):
  for l in s.LABELS:
   r=s.lookup(l,self.prior,self.o,self.obs);self.assertTrue(all(r[k] is v for k,v in s.FLAGS.items() if isinstance(v,bool)));self.assertFalse(r['recommend_new_task'])
 def test_suppressed_target(self):
  r=s.lookup('D.H2',self.prior,self.o,self.obs,True);self.assertIsNone(r['research_lead']);self.assertEqual(r['status'],'WITHHELD_LOCAL_RESTRICTION')
 def test_suppressed_source(self):
  for l in s.H2:
   r=s.lookup(l,self.prior,self.o,self.obs,False,True);self.assertIsNone(r['research_lead']);self.assertFalse(r['recommend_new_task'])
 def test_unknown_target(self):
  with self.assertRaises(ValueError):s.lookup('unknown',self.prior,self.o,self.obs)
 def test_real_archives_and_cohort_replay(self):
  r=s.run(list(s.LABELS));self.assertEqual(r['status'],'PASS_BOUNDED_READ_ONLY_SHADOW_OBSERVATION');self.assertEqual(len(r['targets']),16);self.assertEqual(r['actual_downloaded_checker_archives'],2);self.assertEqual(r['actual_authenticated_checker_receipts'],0)

if __name__=='__main__':unittest.main()
