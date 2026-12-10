import json, tempfile, sqlite3, unittest
from contextlib import closing
from pathlib import Path
from audit_public_history import audit, digest, CATEGORY_IDS, PINNED_REVISION

SCHEMA='''
create table metadata(value text);
create table receipt(seq integer,hash text,received text,submitter text,path text,blob text,kind text);
create table submission(member_count integer);
create table checked_manifest(id text);
create table git_commit(members integer);
create table git_member(path text,blob text);
create table frontier(checkpoint text,path text,blob text);
create table solved(handle text,target text,receipt_url text,pr_url text);
create table comparison(category text);
create table legacy_report(pr integer,handle text,path text);
create table pr_record(merged text);
create table branch_member(relation text);
'''
class TestAudit(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory();self.addCleanup(self.tmp.cleanup)
        self.path=Path(self.tmp.name)/'synthetic.sqlite';self.ts='2026-12-10T20:21:07.067Z';self.h='a'*64
        with closing(sqlite3.connect(self.path)) as db, db:
            db.executescript(SCHEMA)
            db.execute("insert into metadata values ('{}')")
            db.execute('insert into receipt values (?,?,?,?,?,?,?)',(1,self.h,self.ts,'fictional','proofs/p.lean','b'*40,'proof'))
            db.execute('insert into submission values (1)')
            db.execute('insert into git_commit values (1)')
            db.execute('insert into git_member values (?,?)',('proofs/p.lean','b'*40))
            db.execute('insert into frontier values (?,?,?)',('cutoff','proofs/p.lean','b'*40))
            db.execute('insert into solved values (?,?,?,?)',('FICTIONAL','p','https://lefttosolve.com/r/1',None))
            db.execute("insert into comparison values ('E01')")
        self.snap={'revision':PINNED_REVISION,'gitCut':{'observedAt':'2026-12-10T20:22:04Z'},'receiptCut':{'sequence':1,'hash':self.h,'lastReceivedAt':self.ts},'counts':{'receipts':1,'submissions':1,'multiMemberSubmissions':0,'signedManifestEvidence':0,'commits':1,'gitMembers':1,'multiMemberCommits':0,'openingPaths':0,'currentPaths':1,'matchingReceipts':1,'matchingLandingVersions':1,'matchingCurrentReceipts':1,'reportedOutcomes':1,'rateFreeComparisons':1,'reportedCreditLookups':0,'reportedPrTimelines':0,'branchMembers':0,'branchOutsidePairedMainDelta':0,'laterReportedPrMerges':0,'provisionallyPriced':0}}
        self.snap['sourceDigests']={'synthetic.jsonl':'d'*64}
        metadata={key:self.snap[key] for key in ('revision','receiptCut','gitCut','sourceDigests')}
        metadata.update(profile='lts-public-reconstruction/1',nonposting=True)
        with closing(sqlite3.connect(self.path)) as db, db:
            db.execute('update metadata set value=?',(json.dumps(metadata),))
        self.pin=digest(self.path)
        self.rows={k:{'V5 definition':k,'sealed base outcome':'supported','sealed final fictional value':'1/1','current primary comparator':'toy'} for k in CATEGORY_IDS}
    def run_audit(self): return audit(self.path,self.pin,self.snap,self.rows)
    def test_baseline(self):
        x=self.run_audit();self.assertEqual(x['status'],'PASS_PUBLIC_CENSUS_ONLY');self.assertEqual(len(x['categories']),52);self.assertEqual(digest(self.path),self.pin)
    def test_no_prices(self):
        self.assertTrue(all(c['genuine_price'] is None for c in self.run_audit()['categories']))
    def test_exact_reference(self): self.assertEqual(self.run_audit()['reference_reconciliation']['receipt_handle_target_agree'],1)
    def test_count_mismatch(self):
        self.snap['counts']['receipts']=2;self.assertEqual(self.run_audit()['status'],'HOLD_SNAPSHOT_MISMATCH')
    def test_cut_mismatch(self):
        self.snap['receiptCut']['hash']='f'*64;self.assertEqual(self.run_audit()['status'],'HOLD_SNAPSHOT_MISMATCH')
    def test_digest_mismatch(self):
        self.pin='c'*64
        with self.assertRaisesRegex(ValueError,'digest mismatch'):self.run_audit()
    def test_wrong_revision(self):
        self.snap['revision']='f'*64
        with self.assertRaisesRegex(ValueError,'pinned preview'):self.run_audit()
    def test_missing_category(self):
        self.rows.pop('A01')
        with self.assertRaisesRegex(ValueError,'missing category'):self.run_audit()
    def test_sidecar(self):
        Path(str(self.path)+'-wal').touch()
        with self.assertRaisesRegex(ValueError,'frozen detached'):self.run_audit()
    def test_wrong_handle(self):
        with closing(sqlite3.connect(self.path)) as db, db: db.execute("update solved set handle='other'")
        self.pin=digest(self.path);self.assertEqual(self.run_audit()['reference_reconciliation']['receipt_handle_target_disagree'],1)
    def test_forged_external_url(self):
        with closing(sqlite3.connect(self.path)) as db, db: db.execute("update solved set receipt_url='https://example.test/r/1'")
        self.pin=digest(self.path);self.assertEqual(self.run_audit()['reference_reconciliation']['receipt_reference_parsed'],0)
    def test_rate_free_not_price(self):
        e=next(x for x in self.run_audit()['categories'] if x['id']=='E01');self.assertEqual(e['retained_rate_free_comparisons_exact_label'],1);self.assertIsNone(e['genuine_price'])
    def test_metadata_mismatch_with_matching_counts_and_new_digest(self):
        with closing(sqlite3.connect(self.path)) as db, db:
            metadata=json.loads(db.execute('select value from metadata').fetchone()[0])
            metadata.update(revision='c'*64,gitCut={'observedAt':'2026-12-10T20:00:00Z'},nonposting=False)
            db.execute('update metadata set value=?',(json.dumps(metadata),))
        self.pin=digest(self.path)
        result=self.run_audit()
        self.assertEqual(result['status'],'HOLD_SNAPSHOT_MISMATCH')
        self.assertEqual({row['metric'] for row in result['discrepancies']},{'metadata.revision','metadata.gitCut','metadata.nonposting'})
    def test_fork_pr_number_and_missing_attribution_remain_distinct(self):
        with closing(sqlite3.connect(self.path)) as db, db:
            db.execute('insert into legacy_report values (?,?,?)',(12,'fictional','proofs/p.lean'))
            db.executemany('insert into solved values (?,?,?,?)',[
                ('fictional','p',None,'https://github.com/someone/open-math-agents/pull/12'),
                (None,'p',None,'https://github.com/lefttosolve2/open-math-agents/pull/12'),
                ('fictional','p',None,'https://github.com/lefttosolve2/open-math-agents/pull/13'),
            ])
        self.snap['counts'].update(reportedOutcomes=4,reportedCreditLookups=1)
        self.pin=digest(self.path)
        stats=self.run_audit()['reference_reconciliation']
        self.assertEqual((stats['pr_reference_other_repository'],stats['pr_reference_without_detail'],
                          stats['pr_handle_target_unresolved'],stats['pr_handle_target_disagree']),(1,1,1,0))
if __name__=='__main__':unittest.main()
