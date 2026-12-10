#!/usr/bin/env python3
"""Read-only evidence census for the pinned LTS public-history SQLite schema.
Not a scorer, an admission decision, a posting engine, or a full ledger reconciliation.
"""
import argparse
import csv
from contextlib import closing
import hashlib
import json
from pathlib import Path
import re
import sqlite3
import sys

PINNED_PREVIEW = '3f01a805b09a38079fdb17c78f6087cadaa5cb8f'
PINNED_REVISION = '8af49e78ed13053b389e81b994f61f6fc8e11d091022ca419561339bed7aecd0'
PINNED_SNAPSHOT_SHA256 = 'ad252130ad1c2d97b828a8e56bd2c39a67b326bb464b3a65b6012247bd53f188'
PINNED_REGISTER_SHA256 = '1dc9734f8a9dd466f07b863fa88a545ff185a63411044229ca6ac0819bcc0499'
CATEGORY_IDS = {f'{family}{n:02d}' for family, count in [('A',11),('B',7),('C',8),('D',10),('E',6),('F',10)] for n in range(1,count+1)}
# Candidate discovery lanes only, NOT sufficient eligibility tests.
LANES = {
 'A01':'checked exact target, receipt/PR and closure', 'A02':'faithful known theorem and executed consumer',
 'A03':'checked partial frontier and distinct useful effect', 'A04':'checked intermediate obligation and downstream use',
 'A05':'registered reduction lineage and exact checked step', 'A06':'exact special case, prior frontier and usefulness',
 'A07':'matched assumptions, prior bound and checked improvement', 'A08':'exact invalid obligation and checked counterexample',
 'A09':'checked transport and independently useful consumer', 'A10':'independent method and distinct verified benefit',
 'A11':'matched domain and checked new coverage', 'B01':'source statement fidelity and newly enabled verification',
 'B02':'checked implication and reduction obligations', 'B03':'dated plan and verified adoption',
 'B04':'verified actionable missing obligation and alternatives', 'B05':'matched strategy task and budget',
 'B06':'standalone effects, independent coalition counterfactual and joint residual', 'B07':'reusable interface and verified consumer',
 'C01':'exact external result and documented target identity', 'C02':'published theorem, matched assumptions and verified applicability',
 'C03':'pinned Mathlib lemma and checked consumer', 'C04':'existing proof and checked transfer',
 'C05':'source technique and checked transfer', 'C06':'verified negative finding and excluded route',
 'C07':'dated research handoff and checked unblocked task', 'C08':'checked related result and distinct consequence',
 'D01':'independent fidelity review and exact scoped obligation', 'D02':'independent novelty screen and reference population',
 'D03':'independent confirmation and exact obligation', 'D04':'upheld objection and verified repair',
 'D05':'exact statement discrepancy and verified comparison', 'D06':'verified loophole or invalid claim and exact evidence',
 'D07':'prior and corrected formalization with fidelity check', 'D08':'same exact failed attempt reproduced',
 'D09':'matched checker discrepancy and verified resolution', 'D10':'reproduced systemic integrity issue and scope',
 'E01':'matched statement, proof bytes, baseline and verified normalized length', 'E02':'matched successful checker runs and controlled timing',
 'E03':'matched checker runs and controlled memory measurement', 'E04':'matched target, dependencies and successful verification',
 'E05':'matched toolchain matrix and failures', 'E06':'reusable technique and actual independently verified adoption',
 'F01':'accepted novel valuable problem and source evidence', 'F02':'exact catalogue duplicate or error and checked repair',
 'F03':'prior metadata, source and verified resolution', 'F04':'exposition and independently verified useful workflow',
 'F05':'exact exposition defect and verified correction', 'F06':'tool or dataset and actual verified use',
 'F07':'matched infrastructure benchmark and verified improvement', 'F08':'reproduced material defect and verified scope',
 'F09':'prior behavior and checked documentation, reproducibility or accessibility improvement',
 'F10':'explicit applicable route and independently verified useful effect',
}
COUNTS = {
 'receipts':'select count(*) from receipt',
 'submissions':'select count(*) from submission',
 'multiMemberSubmissions':'select count(*) from submission where member_count>1',
 'signedManifestEvidence':'select count(*) from checked_manifest',
 'commits':'select count(*) from git_commit',
 'gitMembers':'select count(*) from git_member',
 'multiMemberCommits':'select count(*) from git_commit where members>1',
 'openingPaths':"select count(*) from frontier where checkpoint='opening'",
 'currentPaths':"select count(*) from frontier where checkpoint='cutoff'",
 'matchingReceipts':'select count(*) from receipt r where exists(select 1 from git_member g where g.path=r.path and g.blob=r.blob)',
 'matchingLandingVersions':'select count(*) from git_member g where exists(select 1 from receipt r where g.path=r.path and g.blob=r.blob)',
 'matchingCurrentReceipts':"select count(*) from receipt r where exists(select 1 from frontier f where f.checkpoint='cutoff' and f.path=r.path and f.blob=r.blob)",
 'reportedOutcomes':'select count(*) from solved',
 'rateFreeComparisons':'select count(*) from comparison',
 'reportedCreditLookups':'select count(*) from legacy_report',
 'reportedPrTimelines':'select count(*) from pr_record',
 'branchMembers':'select count(*) from branch_member',
 'branchOutsidePairedMainDelta':"select count(*) from branch_member where relation='outside-this-main-delta'",
}
RECEIPT_URL=re.compile(r'^https://lefttosolve\.com/r/([1-9][0-9]*)(?:#[^\s]*)?$')
PR_URL=re.compile(r'^https://github\.com/lefttosolve2/open-math-agents/pull/([1-9][0-9]*)(?:#[^\s]*)?$')
OTHER_PR_URL = re.compile(r'https://github\.com/[A-Za-z0-9][A-Za-z0-9-]{0,38}/[A-Za-z0-9_.-]+/pull/[1-9][0-9]*(?:#[^\s]*)?')

def require(ok, message):
    if not ok: raise ValueError(message)

def digest(path):
    with path.open('rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()

def register_rows(path):
    with path.open(encoding='utf-8',newline='') as f:
        rows=list(csv.DictReader(f,delimiter='\t'))
    ids=[r['category'] for r in rows]
    require(len(ids)==52 and set(ids)==CATEGORY_IDS,'category IDs do not cover the expected 52 exactly once')
    return {r['category']:r for r in rows}

def scalar(db, sql, args=()): return db.execute(sql,args).fetchone()[0]

def links(db):
    # These are source references and label comparisons, not checker or booking decisions.
    receipts = {seq:(handle,path) for seq,handle,path in db.execute('select seq,submitter,path from receipt')}
    prs = {number:(handle,path) for number,handle,path in db.execute('select pr,handle,path from legacy_report')}
    stats = dict.fromkeys(('outcomes', 'neither_reference_present', 'pr_reference_other_repository',
                          'receipt_reference_in_index', 'pr_detail_in_index'), 0)
    for label in ('receipt', 'pr'):
        for suffix in ('reference_present', 'reference_parsed', 'reference_noncanonical', 'reference_without_detail',
                       'handle_target_agree', 'handle_target_disagree', 'handle_target_unresolved'):
            stats[f'{label}_{suffix}'] = 0

    def compare(record, handle, target):
        person, path = record
        expected = path.split('/', 1)[-1].removesuffix('.lean') if path else None
        if not all((person, handle, expected, target)):
            return 'unresolved'
        return 'agree' if person.casefold() == handle.casefold() and expected == target else 'disagree'

    for handle,target,receipt_url,pr_url in db.execute('select handle,target,receipt_url,pr_url from solved'):
        stats['outcomes'] += 1
        if not receipt_url and not pr_url:
            stats['neither_reference_present'] += 1
        for label,url,pattern,index,found in (
            ('receipt', receipt_url, RECEIPT_URL, receipts, 'receipt_reference_in_index'),
            ('pr', pr_url, PR_URL, prs, 'pr_detail_in_index'),
        ):
            if not url:
                continue
            stats[label + '_reference_present'] += 1
            match = pattern.fullmatch(url)
            if not match:
                outside = label == 'pr' and OTHER_PR_URL.fullmatch(url)
                stats['pr_reference_other_repository' if outside else label + '_reference_noncanonical'] += 1
                continue
            stats[label + '_reference_parsed'] += 1
            record = index.get(int(match.group(1)))
            if record is None:
                stats[label + '_reference_without_detail'] += 1
                continue
            stats[found] += 1
            stats[label + '_handle_target_' + compare(record,handle,target)] += 1
    return stats

def audit(db_path, expected_sha, snapshot, category_rows, *, enforce_pin=True):
    require(db_path.is_file(),'database unavailable')
    require(bool(re.fullmatch(r'[0-9a-f]{64}',expected_sha)),'an externally checked database SHA-256 is required')
    require(not any(Path(str(db_path)+suffix).exists() for suffix in ('-wal','-shm','-journal')),'database must be a frozen detached copy, no SQLite sidecars')
    require(digest(db_path)==expected_sha,'database digest mismatch')
    if enforce_pin: require(snapshot.get('revision')==PINNED_REVISION,'snapshot is not the pinned preview revision')
    require(set(category_rows)==CATEGORY_IDS,'missing category IDs')
    with closing(sqlite3.connect(db_path.resolve().as_uri()+'?mode=ro&immutable=1',uri=True)) as db:
        db.execute('pragma query_only=ON')
        require(db.execute('pragma quick_check').fetchall()==[('ok',)],'SQLite integrity check failed')
        require(scalar(db,'select count(*) from metadata')==1,'metadata row missing or ambiguous')
        metadata = json.loads(scalar(db, 'select value from metadata'))
        require(isinstance(metadata, dict), 'invalid index metadata')
        metadata_expected = {key:snapshot[key] for key in ('revision','receiptCut','gitCut','sourceDigests')}
        require(isinstance(metadata_expected['sourceDigests'], dict) and metadata_expected['sourceDigests'],
                'snapshot has no source commitments')
        metadata_expected.update(profile='lts-public-reconstruction/1', nonposting=True)
        mismatched_metadata = [key for key, value in metadata_expected.items()
                               if type(metadata.get(key)) is not type(value) or metadata[key] != value]
        actual={k:scalar(db,q) for k,q in COUNTS.items()}
        actual['laterReportedPrMerges']=scalar(db,'select count(*) from pr_record where merged > ?',(snapshot['gitCut']['observedAt'],))
        expected=snapshot['counts']
        discrepancies=[{'metric':k,'observed':v,'expected':expected.get(k)} for k,v in actual.items() if expected.get(k)!=v]
        discrepancies.extend({'metric':'metadata.' + key} for key in mismatched_metadata)
        last=db.execute('select seq,hash,received from receipt order by seq desc limit 1').fetchone()
        cut=snapshot['receiptCut']
        if last!=(cut['sequence'],cut['hash'],cut['lastReceivedAt']): discrepancies.append({'metric':'receiptCut','observed':last,'expected':[cut['sequence'],cut['hash'],cut['lastReceivedAt']]})
        first=scalar(db,'select min(seq) from receipt')
        if first!=1 or actual['receipts']!=cut['sequence']: discrepancies.append({'metric':'receipt sequence bounds/count','first':first,'count':actual['receipts'],'expected_head':cut['sequence']})
        # The builder verified the hash chain; this census checks logical coverage and pin, not the original canonical chain again.
        comparison_counts={k:v for k,v in db.execute('select category,count(*) from comparison group by category')}
        kinds={k:v for k,v in db.execute('select kind,count(*) from receipt group by kind')}
        join_stats=links(db)
        categories=[]
        for k,r in sorted(category_rows.items()):
            categories.append({'id':k,'name':r['V5 definition'],'fictional_qualification':r['sealed base outcome'],
              'fictional_value':r['sealed final fictional value'] or None,'comparator':r['current primary comparator'],
              'retained_rate_free_comparisons_exact_label':comparison_counts.get(k,0),
              'candidate_evidence_needed':LANES[k], 'genuine_admission':'not established by census',
              'genuine_price':None,'genuine_reconciliation':'unresolved'})
    require(digest(db_path)==expected_sha,'database bytes changed during audit')
    result={'status':'HOLD_SNAPSHOT_MISMATCH' if discrepancies else 'PASS_PUBLIC_CENSUS_ONLY',
      'snapshot_revision':snapshot['revision'],'db_sha256':expected_sha,'logical_counts':actual,
      'discrepancies':discrepancies,'receipt_kinds':kinds,'rate_free_comparisons_by_recorded_label':comparison_counts,
      'reference_reconciliation':join_stats,'categories':categories,
      'manifest_reported_provisionally_priced':expected.get('provisionallyPriced'),
      'extension':snapshot.get('receiptExtension'),
      'limits':['The extension is separate from the indexed base; the extension was not independently replayed here.',
        'A path/blob match or reference agreement is not an eligibility, priority, checker or ownership determination.',
        'No official or provisional price is computed. No authoritative financial or point balance reconciliation is performed.',
        'The index retains only a bounded Git window, limited PR detail and public reported outcomes.',
        'No production connection, write, private originals, or secret is used.']}
    return result

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--db',type=Path,required=True);p.add_argument('--db-sha256',required=True)
    p.add_argument('--snapshot',type=Path,required=True);p.add_argument('--register',type=Path,required=True)
    a=p.parse_args()
    try:
        snapshot = a.snapshot.read_bytes()
        require(hashlib.sha256(snapshot).hexdigest() == PINNED_SNAPSHOT_SHA256, 'snapshot manifest differs from pinned preview')
        require(digest(a.register) == PINNED_REGISTER_SHA256, 'category register differs from pinned preview')
        rows = register_rows(a.register)
        require(digest(a.register) == PINNED_REGISTER_SHA256, 'category register changed during read')
        result = audit(a.db, a.db_sha256, json.loads(snapshot), rows)
        result['snapshot_source_commit'] = PINNED_PREVIEW
        print(json.dumps(result,indent=2,sort_keys=True));return 0 if result['status']=='PASS_PUBLIC_CENSUS_ONLY' else 2
    except (ValueError,KeyError,OSError,sqlite3.Error) as e:
        print(json.dumps({'status':'HOLD','reason':str(e)}),file=sys.stderr);return 2
if __name__=='__main__': sys.exit(main())
