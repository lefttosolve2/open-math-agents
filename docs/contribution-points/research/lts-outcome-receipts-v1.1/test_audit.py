import copy, io, json, unittest, zipfile
import audit as a
class ReceiptAudit(unittest.TestCase):
 @classmethod
 def setUpClass(cls): cls.files=a.load();cls.o=a.strict(cls.files['evidence/observations.json'])
 def mutate(self,fn):
  f=self.files.copy();o=copy.deepcopy(self.o);fn(o);f['evidence/observations.json']=json.dumps(o).encode();return f
 def replace(self,path,old,new):
  f=self.files.copy();self.assertIn(old,f[path]);f[path]=f[path].replace(old,new,1);return f
 def rejects(self,files):
  with self.assertRaises((ValueError,KeyError,zipfile.BadZipFile)):a.evaluate(files)
 def test_actual_evidence(self):
  r=a.run();self.assertEqual(r['status'],'PASS_BOUNDED_TRUSTED_LOG_ACQUISITION');self.assertEqual(r['historical_batch_file_acceptances_joined'],3);self.assertEqual(r['ordinary_acceptance_joined'],1);self.assertEqual(r['full_production_receipts_admitted'],0)
 def test_authority_always_disabled(self):
  r=a.run()
  for x in [r,r['ordinary_record'],r['priority_control'],*r['batch_records']]:
   for k,v in a.FLAGS.items():self.assertIs(x[k],v) if isinstance(v,bool) or v is None else self.assertEqual(x[k],v)
 def test_early_rejection_not_math(self):
  r=a.run()['archive_findings'];self.assertEqual([x['matching_pr_rows'] for x in r],[0,1,0]);self.assertEqual([x['completion_marker'] for x in r],[False,True,True]);self.assertFalse(any(x['mathematical_rejection_established'] for x in r))
 def test_priority_not_math(self):self.assertEqual(a.run()['priority_control']['status'],'HISTORICAL_PRIORITY_REJECTION_NOT_MATHEMATICAL_VERDICT')
 def test_credit_not_settled(self):
  rows=a.run()['batch_records'];self.assertEqual(rows[0]['credit_report_at_landing'],'pending_trusted_caller_required');self.assertEqual(rows[1]['credit_report_at_landing'],'not_explicitly_held_not_settlement_evidence')
 def test_archive_byte_change(self):
  f=self.files.copy();key='evidence/bv7-15589015846.zip';f[key]=f[key]+b'x';self.rejects(f)
 def test_wrong_archive_digest(self):self.rejects(self.mutate(lambda o:o['archives'][1].update(digest='0'*64)))
 def test_wrong_done_head(self):self.rejects(self.mutate(lambda o:o['batch']['pr'].update(head='0'*40)))
 def test_wrong_job(self):self.rejects(self.mutate(lambda o:o['batch']['job'].update(id=146239593073)))
 def test_wrong_workflow(self):self.rejects(self.mutate(lambda o:o['batch']['run'].update(path='.github/workflows/check-proof.yml')))
 def test_failed_shard(self):self.rejects(self.mutate(lambda o:o['batch']['job'].update(conclusion='failure')))
 def test_aggregate_failure_not_promoted(self):
  # The observed overall failure is kept; only the successful shard is used.
  self.rejects(self.mutate(lambda o:o['batch']['run'].update(conclusion='success')))
 def test_wrong_checked_base(self):self.rejects(self.mutate(lambda o:o['batch'].update(checked_base='0'*40)))
 def test_wrong_landing_parent(self):self.rejects(self.mutate(lambda o:o['batch']['landing_parents'].__setitem__(1,'0'*40)))
 def test_wrong_file_identity(self):self.rejects(self.mutate(lambda o:o['batch']['files'][1].update(occurrence=o['batch']['files'][0]['occurrence'])))
 def test_wrong_proof_blob(self):self.rejects(self.mutate(lambda o:o['batch']['files'][0]['submitted'].update(blob='0'*40)))
 def test_source_bytes_changed(self):self.rejects(self.replace('evidence/sources/A-H2.lean',b'theorem OMA.solution',b'theorem OMA.other'))
 def test_statement_bytes_changed(self):
  f=self.files.copy();f['evidence/sources/erdos1052-branch-b.lean']+=b'\n';self.rejects(f)
 def test_forbidden_axiom(self):self.rejects(self.replace('evidence/batch-job-extract.txt',a.AX.encode(),b'kernel accepted; axioms within sorryAx'))
 def test_wrong_result_line(self):self.rejects(self.mutate(lambda o:o['batch']['files'][0].update(accept_line=557)))
 def test_wrong_checked_merge(self):self.rejects(self.mutate(lambda o:o['ordinary'].update(checked_merge='0'*40)))
 def test_wrong_ordinary_statement(self):self.rejects(self.mutate(lambda o:o['ordinary']['checked_statement'].update(blob='0'*40)))
 def test_wrong_trusted_run_link(self):self.rejects(self.replace('evidence/backlog-job-extract.txt',b'47680443223.1',b'47680443223.2'))
 def test_env_not_claimed_complete(self):self.rejects(self.mutate(lambda o:o['environment'].update(runtime_binary_digests_retained=True)))
 def test_duplicate_json(self):
  f=self.files.copy();f['evidence/observations.json']=f['evidence/observations.json'].replace(b'"repo":',b'"repo":"false", "repo":',1);self.rejects(f)
 def test_unsafe_zip_member(self):
  b=io.BytesIO()
  with zipfile.ZipFile(b,'w') as z:z.writestr('../outside','x')
  with self.assertRaises(ValueError):a.archive(b.getvalue())
if __name__=='__main__':unittest.main()
