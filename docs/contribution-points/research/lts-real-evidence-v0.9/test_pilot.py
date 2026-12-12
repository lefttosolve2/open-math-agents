import unittest,tempfile,shutil,json,copy
from pathlib import Path
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.hazmat.primitives.serialization import Encoding,PublicFormat
import public_adapter as p
import owner_preflight as o

def write(path,value):path.write_text(json.dumps(value,indent=2,sort_keys=True)+'\n')

class PublicTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):cls.result=p.run()
    def test_batch_census(self):self.assertEqual(self.result['fresh_report_dispositions'],{'merged':9,'pending':1,'rejected':31})
    def test_reason_census(self):self.assertEqual(self.result['fresh_report_reasons'],{'already_proved':8,'kernel':9,'priority':23,'trusted_caller_required':1})
    def test_h2_census(self):self.assertEqual(self.result['h2_report_dispositions'],{'merged':6,'pending':1,'rejected':9})
    def test_real_lengths(self):self.assertEqual([(x['before_chars'],x['after_chars']) for x in self.result['measurements']],[(7341,1246),(1339,1246),(1339,1246)])
    def test_diff_is_not_landing(self):self.assertTrue(all(x['pr_diff_status']=='added' and x['first_parent_change']=='replacement' for x in self.result['measurements']))
    def test_no_settlement(self):self.assertTrue(all(x['entitlement_minor'] is None and not x['earned'] for x in self.result['h2_rows']+self.result['measurements']))
    def test_no_overlap_inference(self):self.assertEqual(sum(x['canonical_overlap_status']=='unknown_not_inferred_from_diff_shape' for x in self.result['h2_rows']),13)
    def test_inflight(self):self.assertTrue(self.result['pr_created_before_opening'] and self.result['opening_inflight_history_required'])
    def test_removed_helpers(self):self.assertEqual([x['removed_theorem_name_occurrences'] for x in self.result['measurements']],[19,4,4])
    def test_65_remain_pending(self):self.assertEqual(self.result['retained_cohort_observations'],65);self.assertEqual(self.result['actual_entitlements'],0)
    def test_no_owner_export(self):self.assertEqual(self.result['actual_authoritative_partitions'],0)
    def test_native_pending(self):self.assertEqual(p.parse_reason('merged, credit pending (trusted_caller_required)','kernel accepted; axioms within propext, Classical.choice, Quot.sound')[0],'pending')
    def test_native_priority(self):self.assertEqual(p.parse_reason('rejected','an earlier open batch from another author (#177270) has this file: it goes first. Send this file again if that one does not merge it')[-1],'177270')
    def test_unknown_status(self):
        with self.assertRaises(ValueError):p.parse_reason('credited','kernel accepted; axioms within propext')
    def test_unknown_reason(self):
        with self.assertRaises(ValueError):p.parse_reason('merged','trust me')
    def test_path_escape(self):
        with self.assertRaises(ValueError):p.path_for('../R2.H1')
    def mutate(self,file,fn):
        with tempfile.TemporaryDirectory() as d:
            e=Path(d)/'e';shutil.copytree(p.E,e);fn(e/file)
            with self.assertRaises(ValueError):p.run(e)
    def test_changed_blob(self):self.mutate('A-H2-before.lean',lambda f:f.write_bytes(f.read_bytes()+b'\n'))
    def test_rebound_blob(self):self.mutate('fresh-pr-h2.tsv',lambda f:f.write_text(f.read_text().replace('2fbc86eaa268bc8c9910f023da2b151a347cd8e2','0'*40)))
    def test_missing_row(self):self.mutate('fresh-report.tsv',lambda f:f.write_text('\n'.join(f.read_text().splitlines()[:-1])+'\n'))
    def test_duplicate_row(self):self.mutate('fresh-report.tsv',lambda f:f.write_text(f.read_text()+f.read_text().splitlines()[1]+'\n'))
    def test_credit_pending_to_merged(self):self.mutate('fresh-report.tsv',lambda f:f.write_text(f.read_text().replace('pending\ttrusted_caller_required','merged\tkernel')))
    def test_lost_priority(self):self.mutate('fresh-report.tsv',lambda f:f.write_text(f.read_text().replace('121992','121993')))
    def test_wrong_parent(self):
        def m(f):x=p.read_json(f);x['landing_commit_parents'][0]='0'*40;write(f,x)
        self.mutate('fresh-metadata.json',m)
    def test_wrong_report_author(self):
        def m(f):x=p.read_json(f);x['comment_author_observed']='user';write(f,x)
        self.mutate('fresh-metadata.json',m)
    def test_edited_report(self):
        def m(f):x=p.read_json(f);x['comment_updated_at']='2026-12-07T17:43:20Z';write(f,x)
        self.mutate('fresh-metadata.json',m)
    def test_missing_preservation(self):
        def m(f):x=p.read_json(f);x[0]['removed_declarations'].pop();write(f,x)
        self.mutate('historical-functional-preservation.json',m)
    def test_inconsistent_opening(self):
        def m(f):x=p.read_json(f);x['prior_pr_metadata']['created_at']='2026-12-05T00:00:00Z';write(f,x)
        self.mutate('fresh-metadata.json',m)
    def test_shuffled_ingestion(self):
        with tempfile.TemporaryDirectory() as d:
            e=Path(d)/'e';shutil.copytree(p.E,e)
            for n in ('fresh-report.tsv','fresh-pr-h2.tsv'):
                f=e/n;s=f.read_text().splitlines();f.write_text(s[0]+'\n'+'\n'.join(reversed(s[1:]))+'\n')
            self.assertEqual(p.run(e),self.result)

class CommentTests(unittest.TestCase):
    # Grammar tests reconstruct a small report from the actual retained log's
    # four table lines. This is not a new unmodified GitHub response.
    @classmethod
    def setUpClass(cls):
        cls.land=p.read_json(p.E/'fresh-metadata.json')['landing']
        log=(p.E/'batch-job-extract.txt').read_text();rows=[line[line.index('| `proofs/'):].rstrip() for line in log.splitlines() if ' | `proofs/' in line]
        cls.body=f'**Batch #180935**: 4 files, 3 merged in {cls.land}, 1 not merged.\n\n| File | Verdict | Reason |\n|---|---|---|\n'+'\n'.join(rows)+'\n'
    def test_parse_native_subset(self):self.assertEqual(len(p.parse_comment(self.body,180935,self.land)),4)
    def test_rebound_pr(self):
        with self.assertRaises(ValueError):p.parse_comment(self.body,180936,self.land)
    def test_rebound_landing(self):
        with self.assertRaises(ValueError):p.parse_comment(self.body,180935,'0'*40)
    def test_wrong_header_census(self):
        with self.assertRaises(ValueError):p.parse_comment(self.body.replace('4 files','5 files'),180935,self.land)
    def test_wrong_merged_census(self):
        with self.assertRaises(ValueError):p.parse_comment(self.body.replace('3 merged','4 merged'),180935,self.land)
    def test_missing_row(self):
        with self.assertRaises(ValueError):p.parse_comment('\n'.join(self.body.splitlines()[:-1]),180935,self.land)

class TransportTests(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory();self.addCleanup(self.tmp.cleanup);self.base=Path(self.tmp.name);self.pkg=self.base/'export';self.pkg.mkdir();(self.pkg/'partitions').mkdir();(self.pkg/'objects').mkdir();self.trust=self.base/'trust.json'
        self.private={r:Ed25519PrivateKey.generate() for r in ('owner',)+o.ROLES}
        public=lambda r:self.private[r].public_key().public_bytes(Encoding.Raw,PublicFormat.Raw).hex()
        self.common=dict(protocol=o.PROTOCOL,repository=o.REPO,pilot=o.PILOT,approval='SYNTHETIC-NOT-OWNER-APPROVAL',snapshot='test-snapshot',opening=o.OPEN,closing=o.CLOSE,primary_paths=o.PRIMARY.copy())
        self.config=dict(self.common,manifest_sha256='',owner_public_key=public('owner'),roles={r:dict(public_key=public(r),source='fixture-'+r,schema='fixture-v1') for r in o.ROLES})
        self.manifest=dict(self.common,extracted='2026-12-08T00:00:00Z',purpose='historical-read-only-nonposting',commitments={})
        self.roles={}
        for r in o.ROLES:
            items=[]
            for k in o.KINDS[r]:
                b=('synthetic opaque object '+r+' '+k).encode();h=o.dig(b);(self.pkg/'objects'/h).write_bytes(b);items.append(dict(kind=k,sha256=h,bytes=len(b)))
            self.roles[r]=dict(self.common,extracted=self.manifest['extracted'],role=r,source='fixture-'+r,schema='fixture-v1',coverage='complete_claimed',omissions=[],objects=items)
        self.seal()
    def sign(self,payload,role,signer=None):
        sig=self.private[signer or role].sign(('LTS-V09-TRANSPORT:'+role+':').encode()+o.canon(payload));return o.canon(dict(payload=payload,signature=sig.hex()))
    def seal(self,wrong_role=None):
        for r,x in self.roles.items():
            b=self.sign(x,r,'owner' if r==wrong_role else None);(self.pkg/'partitions'/f'{r}.json').write_bytes(b);self.manifest['commitments'][r]=o.dig(b)
        self.seal_manifest()
    def seal_manifest(self):
        b=self.sign(self.manifest,'owner');(self.pkg/'manifest.json').write_bytes(b);self.config['manifest_sha256']=o.dig(b);self.seal_trust()
    def seal_trust(self):self.trust.write_bytes(o.canon(self.config));self.pin=o.dig(self.trust.read_bytes())
    def run_preflight(self):return o.preflight(self.pkg,self.trust,self.pin)
    def reject(self):
        with self.assertRaises((ValueError,FileNotFoundError)):self.run_preflight()
    def test_complete_transport_is_not_admission(self):
        r=self.run_preflight();self.assertEqual(r['status'],'TRANSPORT_COMPLETE_SEMANTIC_VALIDATION_REQUIRED');self.assertEqual(r['unique_object_count'],sum(map(len,o.KINDS.values())));self.assertFalse(r['semantic_admission_qualified']);self.assertFalse(r['owner_authorization_verified']);self.assertIsNone(r['hypothetical_minor']);self.assertFalse(r['posting_authorized'])
    def test_missing_export(self):self.assertEqual(o.preflight()['reason'],'owner_export_not_received')
    def test_missing_trust(self):self.assertEqual(o.preflight(self.pkg)['reason'],'independently_enrolled_trust_and_pin_required')
    def test_wrong_pin(self):self.pin='0'*64;self.reject()
    def test_trust_inside_export(self):self.trust=self.pkg/'trust.json';self.seal_trust();self.reject()
    def test_pinned_manifest_mismatch(self):self.config['manifest_sha256']='0'*64;self.seal_trust();self.reject()
    def test_manifest_signature(self):
        f=self.pkg/'manifest.json';x=o.parse(f.read_bytes());x['signature']='0'*128;f.write_bytes(o.canon(x));self.config['manifest_sha256']=o.dig(f.read_bytes());self.seal_trust();self.reject()
    def test_wrong_role_signer(self):self.seal(wrong_role='checker');self.reject()
    def test_fixture_key_refused(self):self.config['roles']['pg']['public_key']=sorted(o.FORBIDDEN_FIXTURE_KEYS)[0];self.seal_trust();self.reject()
    def test_duplicate_key_refused(self):self.config['roles']['pg']['public_key']=self.config['roles']['kv']['public_key'];self.seal_trust();self.reject()
    def test_scope_expansion(self):self.manifest['primary_paths']+=['proofs/another.lean'];self.seal_manifest();self.reject()
    def test_purpose_rebound(self):self.manifest['purpose']='post-points';self.seal_manifest();self.reject()
    def test_wrong_repository(self):self.manifest['repository']='other/repo';self.seal_manifest();self.reject()
    def test_mixed_cut(self):self.roles['pg']['closing']='2026-12-08T00:00:00Z';self.seal();self.reject()
    def test_wrong_source(self):self.roles['pg']['source']='different';self.seal();self.reject()
    def test_wrong_schema(self):self.roles['checker']['schema']='unqualified';self.seal();self.reject()
    def test_role_rebound(self):self.roles['kv']['role']='pg';self.seal();self.reject()
    def test_partial_missing_role(self):self.manifest['commitments']['kv']=None;self.seal_manifest();r=self.run_preflight();self.assertEqual(r['status'],'TRANSPORT_PARTIAL_HOLD');self.assertEqual(r['missing_or_partial_roles'],['kv'])
    def test_explicit_unavailable(self):self.roles['kv'].update(coverage='unavailable',omissions=['retention gap'],objects=[]);self.seal();self.assertEqual(self.run_preflight()['status'],'TRANSPORT_PARTIAL_HOLD')
    def test_false_complete_missing_inflight(self):self.roles['ingress']['objects']=[x for x in self.roles['ingress']['objects'] if x['kind']!='opening_inflight'];self.seal();self.reject()
    def test_partial_missing_inflight(self):self.roles['ingress']['objects']=[x for x in self.roles['ingress']['objects'] if x['kind']!='opening_inflight'];self.roles['ingress'].update(coverage='partial',omissions=['opening queue unavailable']);self.seal();r=self.run_preflight();self.assertIn('opening_inflight',r['roles']['ingress']['missing_kinds']);self.assertEqual(r['status'],'TRANSPORT_PARTIAL_HOLD')
    def test_complete_claim_with_omission(self):self.roles['pg']['omissions']=['missing rows'];self.seal();self.reject()
    def test_partial_without_omission(self):self.roles['pg']['coverage']='partial';self.seal();self.reject()
    def test_extra_evidence_kind(self):self.roles['pg']['objects'][0]['kind']='unrelated';self.seal();self.reject()
    def test_duplicate_evidence_kind(self):self.roles['pg']['objects'][1]['kind']=self.roles['pg']['objects'][0]['kind'];self.seal();self.reject()
    def test_object_tampered(self):f=self.pkg/'objects'/self.roles['registry']['objects'][0]['sha256'];f.write_bytes(f.read_bytes()+b'x');self.reject()
    def test_missing_object(self):(self.pkg/'objects'/self.roles['registry']['objects'][0]['sha256']).unlink();self.reject()
    def test_wrong_size(self):self.roles['registry']['objects'][0]['bytes']+=1;self.seal();self.reject()
    def test_boolean_size(self):self.roles['registry']['objects'][0]['bytes']=True;self.seal();self.reject()
    def test_path_in_digest(self):self.roles['registry']['objects'][0]['sha256']='../../secret';self.seal();self.reject()
    def test_symlink_object(self):f=self.pkg/'objects'/self.roles['registry']['objects'][0]['sha256'];other=self.base/'outside';other.write_bytes(f.read_bytes());f.unlink();f.symlink_to(other);self.reject()
    def test_symlink_partitions(self):dest=self.base/'outsidepartitions';(self.pkg/'partitions').rename(dest);(self.pkg/'partitions').symlink_to(dest,target_is_directory=True);self.reject()
    def test_duplicate_json_keys(self):
        with self.assertRaises(ValueError):o.parse(b'{"a":1,"a":2}')
    def test_nonfinite_json(self):
        with self.assertRaises(ValueError):o.parse(b'{"a":NaN}')
    def test_invalid_extraction_cut(self):self.manifest['extracted']='2026-12-06T00:00:00Z';self.seal_manifest();self.reject()
    def test_no_arbitrary_rates(self):self.roles['policy']['rate']=1000;self.seal();self.reject()
    def test_manifest_fork_pin(self):old=self.pin;self.manifest['extracted']='2026-12-09T00:00:00Z';self.seal_manifest();self.pin=old;self.reject()
    def test_object_budget(self):self.roles['registry']['objects'][0]['bytes']=o.MAX_OBJECT+1;self.seal();self.reject()
    def test_signed_opaque_data_stays_pending(self):
        r=self.run_preflight();self.assertEqual(r['actual_authoritative_partitions'],0);self.assertEqual(r['actual_authenticated_receipts'],0);self.assertEqual(r['actual_entitlements'],0)

if __name__=='__main__':unittest.main()
