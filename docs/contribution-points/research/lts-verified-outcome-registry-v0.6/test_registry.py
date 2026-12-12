"""Actual SQLite/CLI tests; all generated Lean logs are explicitly synthetic."""
from copy import deepcopy
import hashlib, json, sqlite3, tempfile, unittest, subprocess, sys
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from frozen import catalogue, old, new, sha, wire, ROOT, REPO, REF
from bundle_audit import (audit,capture,parse_report,NONPOSTING,FIXED_NONPOSTING,BRANCH_HASHES,
                          PASS,FAIL,required_files,MAX_BUNDLE)
from registry import Registry, evidence_id

REPORT=ROOT/'examples/reported-audit.json'

def jsonfile(value):return json.dumps(value,sort_keys=True,indent=2).encode()+b'\n'
def save_state(files,s):
    files['result.json']=jsonfile(s)
    partial={k:v for k,v in s.items() if k not in ('summary','repo_after','fc_after')};partial['overall']='BLOCKED'
    files['partial-result.json']=jsonfile(partial)

def synthetic(version='v051',seed=0,short=True):
    # Deliberately fabricated logs for adapter testing; never a real kernel run.
    parser=old if version=='v05' else new;count=69 if version=='v05' else 77
    protocol='lts.local-definitional-conversion.v0.5' if version=='v05' else 'lts.local-definitional-conversion.v0.5.1'
    staged=[{'module':'OMAReductions.'+new.module(b),'path':'reductions/'+stem+'.lean','git_blob':oid,'sha256':BRANCH_HASHES[b]} for b,(stem,oid) in new.BRANCHES.items()]
    env={'frozen_ref':REF,'formal_conjectures_ref':'a'*40,'lean_toolchain':'leanprover/lean4:v4.33.0-rc1',
         'lean_version':'Lean (version 4.33.0-rc1, synthetic)','lean_binary_sha256':'a'*64,'lake_binary_sha256':'b'*64,
         'manifest_sha256':'c'*64,'dependency_revisions':{'mathlib':'b'*40},'staged_sources_sha256':sha(wire(staged)),
         'configured_lakefile_sha256':'d'*64,'stage_git_blob':new.STAGE_OID,'checker_git_blob':new.CHECK_OID,
         'local_trusted_dependency_cache_assumed':True,'protocol':protocol}
    d=sha(wire(env));rows=[];files={'staged-sources.json':jsonfile(staged)}
    for i,c in enumerate(parser.cases()):
        text,meta=parser.witness(c,'LTS_EQ_'+format(seed*100+i,'048x'));name='LTSWitness_'+c.id+'.lean';source=text.encode()
        files[name]=source
        def msg(data,line,severity='information'):
            return {'fileName':name,'pos':{'line':line,'column':0},'severity':severity,'data':data}
        if c.expected=='type_mismatch':messages=[msg('type mismatch',meta['target_line'],'error')];rc=1
        else:
            report=f"'{meta['theorem']}' does not depend on any axioms"
            if c.expected=='forbidden_axiom':report=f"'{meta['theorem']}' depends on axioms: [{('' if short else new.NS+'.')}fabricated]"
            messages=[msg(meta['nonce'],meta['marker_line']),msg(report,meta['audit_line'])];rc=0
        raw=b'\n'.join(wire(x) for x in messages)+b'\n';err=b''
        files[c.id+'.jsonl']=raw;files[c.id+'.stderr']=err
        rows.append({'id':c.id,'group':c.group,'left':c.left,'right':c.right,'expected':c.expected,
                     'return_code':rc,'elapsed_seconds':.01,'witness_sha256':sha(source),'stdout_sha256':sha(raw),
                     'stderr_sha256':sha(err),'environment_digest':d,**parser.classify(c,meta,name,rc,raw)})
    for label,n in [('v04',56),(version,count)]:files[label+'-tests.log']=f'SYNTHETIC TEST FIXTURE\nRan {n} tests in 0.1s\n\nOK\n'.encode()
    files['sandbox-write-probe.txt']=b'unchanged\n'
    for name in ('build.log','build.stderr',*[f'stage-{b}.{ext}' for b in new.BRANCHES for ext in ('log','stderr')]):files[name]=b'SYNTHETIC TEST FIXTURE\n'
    snap={'head':REF,'tracked_status':''};fc={'head':'a'*40,'tracked_status':''};summary=parser.summarize(rows)
    s={'repository':REPO,'frozen_ref':REF,'overall':PASS if summary['all_passed'] else FAIL,'reason':None,**NONPOSTING,
       'offline_tests':{'v04':56,version:count},'sandbox_external_write_probe':'denied','source_blobs_verified':6,
       'catalog_sha256':'e'*64,'stage_git_blob':new.STAGE_OID,'checker_git_blob':new.CHECK_OID,
       'repo_before':snap,'repo_after':snap,'fc_before':fc,'fc_after':fc,'environment':env,'environment_digest':d,
       'formal_conjectures_required':'a'*40,'build':{'exit_code':0,'timed_out':False,'seconds':1},'comparisons':rows,'summary':summary}
    save_state(files,s);return files,s

def write_bundle(path,files):
    path.mkdir(exist_ok=True)
    for k,v in files.items():(path/k).write_bytes(v)
    return path

def report_for(files):
    a=audit(files)
    return jsonfile({k:a[k] for k in ('status','changed','environment_digest','result_sha256','reported_status','original_summary',
      'reclassified_summary','local_consistency_passed','authenticity_established','independent_kernel_execution',*NONPOSTING)})

class Base(unittest.TestCase):
    def setUp(self):self.tmp=tempfile.TemporaryDirectory();self.p=Path(self.tmp.name)
    def tearDown(self):self.tmp.cleanup()
    def db(self):return Registry(self.p/'registry.db')
    def bundle(self,version='v051',seed=0):
        files,_=synthetic(version,seed);return write_bundle(self.p/f'bundle-{version}-{seed}',files)

class EvidenceTests(Base):
    def setUp(self):super().setUp();self.files,self.s=synthetic()
    def save(self):save_state(self.files,self.s)
    def reject(self):
        with self.assertRaises((ValueError,TypeError,KeyError,AttributeError,OSError)):audit(self.files)
    def mutate(self,key,value,i=0):self.s['comparisons'][i][key]=value;self.save()
    def test_corrected_run(self):
        r=audit(self.files);self.assertEqual(r['status'],'PASS_LOCAL_EVIDENCE_CONSISTENCY_ONLY');self.assertEqual(len(r['edges']),9)
        self.assertTrue(r['local_consistency_passed']);self.assertTrue(all(r[k] is v for k,v in FIXED_NONPOSTING.items()))
    def test_original_failure_reclassified(self):
        f,s=synthetic('v05');a=audit(f);self.assertEqual(s['overall'],FAIL);self.assertEqual(a['changed'],['forbidden_axiom']);self.assertEqual(a['original_summary']['controls_passed'],9);self.assertEqual(a['reclassified_summary']['controls_passed'],10)
    def test_original_full_qualified_name_pass(self):
        f,s=synthetic('v05',short=False);a=audit(f);self.assertEqual(s['overall'],PASS);self.assertEqual(a['changed'],[])
    def test_blocked(self):self.s['overall']='BLOCKED';self.save();self.reject()
    def test_missing_file(self):self.files.pop('h1_a_b.jsonl');self.reject()
    def test_wrong_ref(self):self.s['frozen_ref']='0'*40;self.save();self.reject()
    def test_wrong_repo(self):self.s['repository']='wrong/repo';self.save();self.reject()
    def test_forged_earned(self):self.s['earned']=True;self.save();self.reject()
    def test_false_integer(self):self.s['earned']=0;self.save();self.reject()
    def test_invalid_reported_summary(self):self.s['summary']['complete_local_groups']=4;self.save();self.reject()
    def test_missing_case(self):self.s['comparisons'].pop();self.save();self.reject()
    def test_wrong_endpoint(self):self.mutate('right','Other.H4');self.reject()
    def test_wrong_classification(self):self.mutate('status','expected_axiom_rejection');self.reject()
    def test_wrong_witness_resealed(self):
        n='LTSWitness_h1_a_b.lean';self.files[n]=self.files[n].replace(b'Eq.refl',b'False.elim');self.mutate('witness_sha256',sha(self.files[n]));self.reject()
    def test_bad_axiom_resealed(self):
        n='h1_a_b.jsonl';self.files[n]=self.files[n].replace(b'does not depend on any axioms',b'depends on axioms: [fabricated]');self.mutate('stdout_sha256',sha(self.files[n]));self.reject()
    def test_duplicate_json_resealed(self):
        n='h1_a_b.jsonl';self.files[n]=self.files[n].replace(b'{',b'{"severity":"error",',1);self.mutate('stdout_sha256',sha(self.files[n]));self.reject()
    def test_stderr_changed(self):self.files['h1_a_b.stderr']=b'changed';self.reject()
    def test_stale_partial(self):
        q=json.loads(self.files['partial-result.json']);q['build']['seconds']=2;self.files['partial-result.json']=jsonfile(q);self.reject()
    def test_wrong_environment_digest(self):self.s['environment']['lean_binary_sha256']='f'*64;self.save();self.reject()
    def test_wrong_protocol(self):self.s['environment']['protocol']='arbitrary';self.save();self.reject()
    def test_wrong_count(self):self.files['v051-tests.log']=b'Ran 69 tests in 0.1s\nOK\n';self.reject()
    def test_skipped_test(self):self.files['v051-tests.log']=b'Ran 77 tests in 0.1s\nOK (skipped=1)\n';self.reject()
    def test_changed_checkout(self):self.s['repo_after']={'head':'f'*40,'tracked_status':''};self.save();self.reject()
    def test_build_timeout(self):self.s['build']['timed_out']=True;self.save();self.reject()
    def test_invalid_control_error(self):
        i=next(i for i,c in enumerate(new.cases()) if c.expected=='type_mismatch');n=new.cases()[i].id+'.jsonl';self.files[n]=self.files[n].replace(b'type mismatch',b'unknown module');self.mutate('stdout_sha256',sha(self.files[n]),i);self.reject()
    def test_symlink_capture(self):
        p=write_bundle(self.p/'raw',self.files);q=p/'h1_a_b.stderr';q.rename(p/'other');q.symlink_to(p/'other')
        with self.assertRaises(OSError):capture(p)
    def test_fifo_capture(self):
        import os
        p=write_bundle(self.p/'raw',self.files);q=p/'h1_a_b.stderr';q.unlink();os.mkfifo(q)
        with self.assertRaises(ValueError):capture(p)
    def test_excessive_size(self):self.files['build.log']=b'x'*(MAX_BUNDLE+1);self.reject()
    def test_report_only_is_not_a_bundle(self):
        with self.assertRaises((ValueError,KeyError)):audit({'result.json':REPORT.read_bytes()})
    def test_actual_summary_parsed(self):
        x=parse_report(REPORT.read_bytes());self.assertEqual(x['original_summary']['controls_passed'],9);self.assertEqual(x['reclassified_summary']['controls_passed'],10)
    def test_summary_cannot_elevate(self):
        x=json.loads(REPORT.read_bytes());x['authenticity_established']=True
        with self.assertRaises(ValueError):parse_report(wire(x))
    def test_summary_wrong_count(self):
        x=json.loads(REPORT.read_bytes());x['reclassified_summary']['real_passed']=8
        with self.assertRaises(ValueError):parse_report(wire(x))

class RegistryTests(Base):
    def test_pinned_occurrences(self):
        rows=catalogue();self.assertEqual(len(rows),16);self.assertEqual(len({x['id'] for x in rows}),16)
    def test_empty_registry(self):
        with self.db() as r:
            s=r.snapshot();self.assertEqual(len(s['candidate_groups']),3);self.assertEqual(s['active_local_environments'],[])
    def test_real_summary_produces_zero_edges(self):
        with self.db() as r:
            receipt=r.ingest_summary(REPORT);s=r.snapshot();self.assertEqual(receipt['local_relationship_edges'],0);self.assertEqual(len(s['reported_summaries']),1);self.assertEqual(s['active_local_environments'],[]);self.assertEqual(s['reported_summaries'][0]['raw_bundle_link_status'],'raw_bundle_missing')
    def test_summary_replay(self):
        with self.db() as r:
            a=r.ingest_summary(REPORT);b=r.ingest_summary(REPORT);self.assertEqual(a['evidence_id'],b['evidence_id']);self.assertEqual(b['status'],'EXACT_REPLAY');self.assertEqual(len(r.snapshot()['reported_summaries']),1)
    def test_candidate_lookup(self):
        with self.db() as r:
            o=r.lookup('A.H2');self.assertEqual(o['state'],'candidate_only');self.assertEqual(len(o['candidate_hints']),3);self.assertEqual(o['local_groups'],[]);self.assertFalse(o['novelty_established'])
    def test_unknown_h4_not_novelty(self):
        with self.db() as r:
            o=r.lookup('D.H4');self.assertEqual(o['state'],'unresolved_no_candidate');self.assertFalse(o['novelty_established'])
    def test_unknown_occurrence(self):
        with self.db() as r:
            with self.assertRaises(ValueError):r.lookup('H5')
    def test_real_sqlite_persistence(self):
        path=self.bundle()
        with self.db() as r:r.ingest_bundle(path)
        with self.db() as r:
            s=r.snapshot();self.assertEqual(len(s['active_local_environments']),1);g=s['active_local_environments'][0];self.assertEqual(len(g['direct_edges']),9);self.assertEqual([len(x['member_ids']) for x in g['groups']],[4,4,4]);self.assertEqual(len(s['occurrences']),16)
    def test_bundle_replay(self):
        p=self.bundle()
        with self.db() as r:
            a=r.ingest_bundle(p);b=r.ingest_bundle(p);self.assertEqual(a['evidence_id'],b['evidence_id']);self.assertEqual(b['status'],'EXACT_REPLAY');self.assertEqual(len(r.snapshot()['audited_local_runs']),1)
    def test_reclassification_original_retained(self):
        with self.db() as r:
            r.ingest_bundle(self.bundle('v05'));s=r.snapshot()['audited_local_runs'][0];self.assertEqual(s['reported_status'],FAIL);self.assertEqual(s['changed'],['forbidden_axiom'])
    def test_scope_isolation(self):
        with self.db() as r:
            r.ingest_bundle(self.bundle('v05'));r.ingest_bundle(self.bundle());s=r.snapshot();self.assertEqual(len(s['active_local_environments']),2);self.assertEqual(len({g['id'] for e in s['active_local_environments'] for g in e['groups']}),6)
    def test_same_environment_separate_witnesses(self):
        with self.db() as r:
            r.ingest_bundle(self.bundle(seed=1));r.ingest_bundle(self.bundle(seed=2));e=r.snapshot()['active_local_environments'][0];self.assertEqual(len(e['direct_edges']),9);self.assertTrue(all(len(x['witnesses'])==2 for x in e['direct_edges']))
    def test_withdraw_last_bundle(self):
        with self.db() as r:
            a=r.ingest_bundle(self.bundle());r.withdraw(a['evidence_id'],'superseded');s=r.snapshot();self.assertTrue(s['audited_local_runs'][0]['withdrawn']);self.assertEqual(s['active_local_environments'],[]);self.assertEqual(len(s['occurrences']),16)
    def test_withdraw_does_not_destroy_other_witness(self):
        with self.db() as r:
            a=r.ingest_bundle(self.bundle(seed=1));r.ingest_bundle(self.bundle(seed=2));r.withdraw(a['evidence_id'],'bad receipt');e=r.snapshot()['active_local_environments'][0];self.assertTrue(all(len(x['witnesses'])==1 for x in e['direct_edges']))
    def test_replay_does_not_resurrect(self):
        p=self.bundle()
        with self.db() as r:
            a=r.ingest_bundle(p);r.withdraw(a['evidence_id'],'revoked');b=r.ingest_bundle(p);self.assertEqual(b['status'],'EXACT_REPLAY_WITHDRAWN');self.assertEqual(r.snapshot()['active_local_environments'],[])
    def test_withdrawal_idempotency(self):
        with self.db() as r:
            a=r.ingest_summary(REPORT);r.withdraw(a['evidence_id'],'wrong report');self.assertEqual(r.withdraw(a['evidence_id'],'wrong report')['status'],'EXACT_WITHDRAWAL_REPLAY')
            with self.assertRaises(ValueError):r.withdraw(a['evidence_id'],'different reason')
    def test_missing_withdrawal(self):
        with self.db() as r:
            with self.assertRaises(ValueError):r.withdraw('a'*64,'not found')
    def test_failed_import_no_partial_state(self):
        p=self.bundle();(p/'h1_a_b.stderr').write_bytes(b'changed')
        with self.db() as r:
            with self.assertRaises(ValueError):r.ingest_bundle(p)
            self.assertEqual(r.db.execute('select count(*) from evidence').fetchone()[0],0);self.assertEqual(r.db.execute('select count(*) from files').fetchone()[0],0)
    def test_sql_transaction_rollback_after_metadata(self):
        p=self.bundle()
        with self.db() as r:
            # Inject failure from the actual SQLite connection after evidence insertion.
            r.db.set_authorizer(lambda action,t,*args:sqlite3.SQLITE_DENY if action==sqlite3.SQLITE_INSERT and t=='files' else sqlite3.SQLITE_OK)
            with self.assertRaises(sqlite3.DatabaseError):r.ingest_bundle(p)
            r.db.set_authorizer(None);self.assertEqual(r.db.execute('SELECT count(*) FROM evidence').fetchone()[0],0)
            self.assertEqual(r.db.execute('SELECT count(*) FROM files').fetchone()[0],0)
            r.ingest_bundle(p);self.assertEqual(len(r.snapshot()['audited_local_runs']),1)
    def test_same_result_changed_log_rejected(self):
        p=self.bundle()
        with self.db() as r:
            r.ingest_bundle(p);(p/'build.log').write_bytes(b'OTHER SYNTHETIC BUILD LOG')
            with self.assertRaises(ValueError):r.ingest_bundle(p)
            self.assertEqual(len(r.snapshot()['audited_local_runs']),1)
    def test_summary_links_matching_original(self):
        files,_=synthetic('v05');p=write_bundle(self.p/'b',files);rp=self.p/'report.json';rp.write_bytes(report_for(files))
        with self.db() as r:
            r.ingest_summary(rp);self.assertEqual(r.snapshot()['reported_summaries'][0]['raw_bundle_link_status'],'raw_bundle_missing');a=r.ingest_bundle(p);s=r.snapshot()['reported_summaries'][0];self.assertEqual(s['raw_bundle_link_status'],'matches_retained_bundle');self.assertEqual(s['matching_raw_evidence_ids'],[a['evidence_id']]);self.assertEqual(s['edges'],[])
    def test_summary_conflict_never_changes_edges(self):
        files,_=synthetic('v05');p=write_bundle(self.p/'b',files);q=json.loads(report_for(files));q['environment_digest']='c'*64;rp=self.p/'r.json';rp.write_bytes(jsonfile(q))
        with self.db() as r:
            r.ingest_summary(rp);r.ingest_bundle(p);s=r.snapshot();self.assertEqual(s['reported_summaries'][0]['raw_bundle_link_status'],'conflicting_retained_bundle');self.assertEqual(len(s['active_local_environments'][0]['direct_edges']),9)
    def test_immutable_database_rows(self):
        with self.db() as r:
            a=r.ingest_summary(REPORT)
            for sql in ('UPDATE evidence SET kind=kind','DELETE FROM evidence','UPDATE files SET body=body','DELETE FROM files','UPDATE metadata SET schema_id=schema_id'):
                with self.assertRaises(sqlite3.IntegrityError):r.db.execute(sql)
            self.assertEqual(len(r.snapshot()['reported_summaries']),1)
    def test_extra_file_detected_on_read(self):
        with self.db() as r:
            a=r.ingest_summary(REPORT);r.db.execute('INSERT INTO files VALUES(?,?,?)',(a['evidence_id'],'extra',b'extra'))
            with self.assertRaises(ValueError):r.snapshot()
    def test_unrelated_db_unchanged(self):
        p=self.p/'registry.db'
        with sqlite3.connect(p) as c:c.execute('CREATE TABLE unrelated(a)');c.execute('INSERT INTO unrelated VALUES(42)')
        before=p.read_bytes()
        with self.assertRaises(ValueError):Registry(p)
        self.assertEqual(before,p.read_bytes())
    def test_schema_mutation_detected(self):
        with self.db() as r:r.db.execute('DROP TRIGGER immutable_files_update')
        with self.assertRaises(ValueError):self.db()
    def test_raced_exact_import(self):
        p=self.bundle()
        def task(_):
            with self.db() as r:return r.ingest_bundle(p)['status']
        with ThreadPoolExecutor(max_workers=4) as pool:statuses=list(pool.map(task,range(4)))
        self.assertEqual(statuses.count('RETAINED'),1);self.assertEqual(statuses.count('EXACT_REPLAY'),3)
    def test_no_proof_or_credit_authority(self):
        with self.db() as r:
            r.ingest_bundle(self.bundle());o=r.lookup('A.H1');self.assertEqual(o['state'],'local_consistency_only');self.assertEqual(len(o['local_groups']),1);self.assertFalse(o['proof_reuse_authorized']);self.assertTrue(all(o[k] is v for k,v in FIXED_NONPOSTING.items()))
    def test_cli_real_summary(self):
        p=self.p/'cli.db';cmd=[sys.executable,'-B',str(ROOT/'run_registry.py'),'--db',str(p)]
        a=subprocess.run(cmd+['import-summary',str(REPORT)],capture_output=True,check=True);self.assertEqual(json.loads(a.stdout)['local_relationship_edges'],0)
        b=subprocess.run(cmd+['lookup','C.H4'],capture_output=True,check=True);self.assertEqual(json.loads(b.stdout)['state'],'unresolved_no_candidate')

if __name__=='__main__':unittest.main()
