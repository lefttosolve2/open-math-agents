"""Bounded real-public evidence replay. No source is upgraded to authority.
Inputs are retained byte-verified artifacts and field projections of GitHub
responses. No database, network, signing or issuance code in this adapter.
"""
from pathlib import Path
from collections import Counter
from hashlib import sha1,sha256
from datetime import datetime
import csv,json,re,sys
ROOT=Path(__file__).resolve().parent
E=ROOT/'evidence'
sys.path.insert(0,str(E))
import prooflen
PREFIX='proofs/Erdos1052.erdos_1052.'
OPEN='2026-12-04T00:00:00Z'; CLOSE='2026-12-07T00:00:00Z'
ROLES=('registry','ingress','checker','preservation','ownership','credit_inventory','pg','kv','policy')
FLAGS={'hypothetical_minor':None,'entitlement_minor':None,'earned':False,'posting_authorized':False,'issuance_enabled':False,'actual_awards':0}
def require(ok,msg):
    if not ok: raise ValueError(msg)
def read_json(p):
    def pairs(xs):
        d={}
        for k,v in xs:
            require(k not in d,'duplicate JSON key');d[k]=v
        return d
    return json.loads(p.read_bytes(),object_pairs_hook=pairs,parse_constant=lambda x:(_ for _ in ()).throw(ValueError('nonfinite JSON')))
def tsv(p):
    with p.open(encoding='utf-8',newline='') as f:
        out=list(csv.DictReader(f,delimiter='\t'))
    # retained old TSV has trailing omitted optional columns
    return [{k:(v or '') for k,v in x.items()} for x in out]
def indexed(rows,key):
    d={}
    for r in rows:
        k=key(r);require(k not in d,'duplicate source row '+str(k));d[k]=r
    return d
def blob(data):return sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
def verified_file(p,expected):
    b=p.read_bytes();require(blob(b)==expected,'Git blob mismatch '+p.name);return b.decode('utf-8',errors='strict')
def path_for(s):
    require(isinstance(s,str) and re.fullmatch(r'R\d+(?:\.[RH]\d+)*\.H\d+',s),'invalid target suffix');return PREFIX+s+'.lean'
def ts(s):
    require(isinstance(s,str) and re.fullmatch(r'\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ',s),'UTC timestamp required');return datetime.fromisoformat(s.replace('Z','+00:00'))
def parse_reason(verdict,reason):
    """Strict adapter for the observed batch report grammar; unknowns hold."""
    reason=reason.strip();verdict=verdict.strip()
    if verdict=='merged' and reason.startswith('kernel accepted; axioms within '):
        return ('merged','kernel','','','')
    if verdict=='merged, credit pending (trusted_caller_required)' and reason.startswith('kernel accepted; axioms within '):
        return ('pending','trusted_caller_required','','','')
    if verdict=='rejected':
        m=re.fullmatch(r'an earlier open (?:pull request|batch) from another author \(#([1-9]\d*)\) (?:is waiting with this problem|has this file): it goes first\. Send this file again if that one (?:is not merged|does not merge it)',reason)
        if m:return ('rejected','priority','','',m[1])
        m=re.fullmatch(r'already proved: (proofs/[^ ]+\.lean) is on main\. A new proof replaces it only if it is at least 5% and 20 characters shorter, comments and spaces not counted \(yours: (\d+), current: (\d+)\); otherwise take another problem',reason)
        if m:return ('rejected','already_proved',m[2],m[3],'')
    raise ValueError('unsupported verdict/reason; do not normalize as settled credit')
def parse_comment(body,pr,landing):
    """Parse native GitHub Actions batch-comment text for this bounded format."""
    require(type(body) is str and len(body)<=300_000,'invalid report size')
    lines=body.splitlines();require(len(lines)>4,'truncated report')
    m=re.fullmatch(r'\*\*Batch #(\d+)\*\*: (\d+) files, (\d+) merged in ([a-f0-9]{40}), (\d+) not merged\.',lines[0]);require(m is not None,'missing report header')
    require(int(m[1])==pr and m[4]==landing,'report rebound')
    require(lines[2]=='| File | Verdict | Reason |' and lines[3]=='|---|---|---|','unexpected report columns')
    out=[]
    for line in lines[4:]:
        if not line.startswith('|'):break
        a=line.split('|');require(len(a)==5 and a[0]==a[4]=='','malformed verdict row')
        p=a[1].strip();require(p.startswith('`'+PREFIX) and p.endswith('.lean`'),'unexpected proof path')
        p=p[1:-1];suffix=p[len(PREFIX):-5];require(path_for(suffix)==p,'invalid proof path')
        d,r,sub,inc,prior=parse_reason(a[2],a[3]);out.append(dict(suffix=suffix,disposition=d,reason=r,submitted_chars=sub,incumbent_chars=inc,prior_pr=prior))
        if r=='already_proved':require(a[3].strip().startswith('already proved: '+p+' is on main.'),'incumbent path rebound')
    indexed(out,lambda x:x['suffix']);require(len(out)==int(m[2]),'incomplete batch report');accepted=sum(x['disposition'] in ('merged','pending') for x in out)
    require(accepted==int(m[3]) and len(out)-accepted==int(m[5]),'batch disposition count mismatch');return out

def run(e=E):
    m=read_json(e/'fresh-metadata.json');require(m['repository']=='lefttosolve2/open-math-agents' and m['pr']==180935,'wrong pilot source')
    require(m['comment_author_observed']=='github-actions[bot]' and m['comment_id']==7461850074,'wrong report identity')
    require(m['comment_created_at']==m['comment_updated_at'],'edited report requires separate history')
    a=read_json(e/'acquisition.json');r=read_json(e/'receipt-acquisition.json');h=read_json(e/'historical-measurements.json');pres=read_json(e/'historical-functional-preservation.json')
    require(m['landing']==a['landing'] and m['landing_commit_parents']==[a['parent'],m['prior_pr_metadata']['head_sha']],'landing parent/head mismatch')
    cohort=tsv(e/'cohort.tsv');retained=indexed([x for x in cohort if x['pr']=='180935'],lambda x:x['path']);fresh=tsv(e/'fresh-report.tsv');f=indexed(fresh,lambda x:path_for(x['suffix']))
    require(len(f)==m['comment_report_rows']==m['pr_files_returned']==41,'incomplete report census');require(set(f)==set(retained),'fresh/retained paths differ')
    for p,x in f.items():require(all(x[k]==retained[p][k] for k in ('disposition','reason','submitted_chars','incumbent_chars','prior_pr')),'fresh/retained report mismatch '+p)
    # Native report grammar is checked against the selected retained merger log
    # lines; full fresh report is preserved as a manually transcribed projection.
    log=(e/'batch-job-extract.txt').read_text();report_log={}
    for line in log.splitlines():
        if ' | `proofs/' in line:
            fields=line[line.index('| `proofs/'):].split('|');require(len(fields)==5,'bad retained log table')
            p=fields[1].strip().strip('`');report_log[p]=parse_reason(fields[2],fields[3]);require(report_log[p]==tuple(f[p][k] for k in ('disposition','reason','submitted_chars','incumbent_chars','prior_pr')),'report/log mismatch')
    accepted=sum(x['disposition'] in ('merged','pending') for x in fresh);require(accepted==m['comment_report_merged_including_pending']==10 and len(f)-accepted==m['comment_report_not_merged']==31,'fresh census mismatch')
    files=indexed(tsv(e/'fresh-pr-h2.tsv'),lambda x:path_for(x['suffix']));require(len(files)==m['file_projection_rows']==16 and set(files)=={p for p in f if p.endswith('.H2.lean')},'incomplete H2 diff projection')
    for p,x in files.items():require(re.fullmatch('[a-f0-9]{40}',x['sha']) and x['status']=='added' and x['additions']=='47' and x['deletions']=='0','unexpected H2 diff evidence')
    receipts=indexed(r['batch_records'],lambda x:x['proof_path']);acq=indexed(a['observations'],lambda x:x['label']);pres=indexed(pres,lambda x:x['path']);measure=[]
    require(len(h)==3,'primary artifact census mismatch')
    for item in h:
        p=item['path'];label=item['label'];require(label in ('A.H2','B.H2','C.H2') and p in files and p in receipts and p in report_log,'missing primary linkage')
        rec=receipts[p];oldmeta=acq[label];require(rec['landing']==m['landing'] and rec['submitted_head']==m['prior_pr_metadata']['head_sha'] and rec['checked_phase_base']==a['checker_phase_base'],'wrong receipt observation context')
        require(oldmeta['parent_blob']==oldmeta['checker_base_blob']==item['before_blob'],'different parent/phase-base artifact')
        require(item['after_blob']==files[p]['sha']==rec['proof_blob'],'submitted/landed blob mismatch')
        before=e/(label[0]+'-H2-before.lean');after=e/(label[0]+'-H2-after.lean');o=verified_file(before,item['before_blob']);n=verified_file(after,item['after_blob']);require(sha256(after.read_bytes()).hexdigest()==rec['proof_sha256'],'replacement SHA256 mismatch')
        if label=='A.H2':
            am=read_json(e/'A-H2-acquisition.json');require(am['blob']==item['before_blob'] and sha256(before.read_bytes()).hexdigest()==am['sha256'],'A predecessor SHA256 mismatch')
        old,new=len(prooflen.strip(o)),len(prooflen.strip(n));require((old,new)==(item['before_chars'],item['after_chars']) and prooflen.shorter(old,new),'measurement mismatch')
        removed=sorted(set(re.findall(r'(?m)^theorem\s+([A-Za-z0-9_.]+)\b',o))-set(re.findall(r'(?m)^theorem\s+([A-Za-z0-9_.]+)\b',n)));require(removed==sorted(x['name'] for x in pres[p]['removed_declarations']),'declaration inventory mismatch')
        require(any(p+': accepted kernel accepted;' in ln for ln in log.splitlines()),'missing retained checker log observation')
        measure.append(dict(label=label,path=p,pr_diff_status=files[p]['status'],first_parent_change='replacement',submitted_blob=files[p]['sha'],retained_landing_blob=item['after_blob'],retained_first_parent_blob=item['before_blob'],retained_checker_phase_base_blob=oldmeta['checker_base_blob'],before_chars=old,after_chars=new,saved_chars=old-new,removed_theorem_name_occurrences=len(removed),removed_theorem_names=removed,reported_credit_disposition=f[p]['disposition'],public_evidence_state='artifact_bytes_and_report_joined_not_authoritative',required_roles=list(ROLES),**FLAGS))
    require(len({x['path'] for x in measure})==3 and sum(x['removed_theorem_name_occurrences'] for x in measure)==27,'primary census mismatch')
    overlap=read_json(e/'historical-overlap.json');require(overlap['normalized_replacement_body_groups']==1 and set(overlap['candidate_group_members'])=={x['label'] for x in measure},'overlap candidate mismatch')
    # Do NOT infer 16 equal proofs from 47-line diffs; byte equivalence only for the three retained files.
    primary={x['path'] for x in measure};h2rows=[]
    for p,x in sorted(files.items()):
        h2rows.append(dict(path=p,reported_disposition=f[p]['disposition'],reported_reason=f[p]['reason'],submitted_blob=x['sha'],pr_diff_status=x['status'],pr_diff_additions=int(x['additions']),prior_pr=int(f[p]['prior_pr']) if f[p]['prior_pr'] else None,exact_comparison=p in primary,canonical_overlap_status='retained_three_path_candidate' if p in primary else 'unknown_not_inferred_from_diff_shape',**FLAGS))
    prior=read_json(e/'historical-reconciliation.json');require(len(prior)==65,'prior cohort mismatch');indexed(prior,lambda x:(x['pr'],x['path']));require(all(x['entitlement_minor'] is None for x in prior),'unexpected historical entitlement')
    c=Counter(x['disposition'] for x in f.values());h2c=Counter(x['reported_disposition'] for x in h2rows);why=Counter(x['reason'] for x in f.values())
    pr_created=m['prior_pr_metadata']['created_at'];require(ts(pr_created)<ts(OPEN)<ts(m['landing_commit_timestamp'])<ts(CLOSE),'unexpected opening boundary chronology')
    require(ts(m['landing_commit_timestamp'])<=ts(m['comment_created_at'])<=ts(m['prior_pr_metadata']['merged_at']),'inconsistent observed event chronology')
    return dict(status='PUBLIC_EVIDENCE_REPLAY_PASS_OWNER_PILOT_BLOCKED',report_rows_reconciled=len(f),fresh_report_dispositions=dict(c),fresh_report_reasons=dict(why),retained_cohort_observations=len(prior),h2_diff_rows=len(h2rows),h2_report_dispositions=dict(h2c),exact_primary_comparisons=len(measure),primary_pr_diff_added_but_replacements=len(measure),retained_log_table_rows_joined=len(report_log),known_candidate_overlap_groups=1,other_h2_overlap_unknown=len(h2rows)-len(measure),removed_theorem_name_occurrences=27,pr_created_before_opening=True,opening_inflight_history_required=True,opening_cut_proposed=OPEN,closing_cut_proposed=CLOSE,landing_commit_timestamp_not_authoritative_landing_time=m['landing_commit_timestamp'],actual_authoritative_partitions=0,actual_authenticated_receipts=0,actual_entitlements=0,aggregate_hypothetical_minor=None,production_writes=0,additional_lean_runs=0,rate_adoption_authorized=False,owner_authorization_verified=False,source_schema_discovery=m['source_schema_discovery'],measurements=sorted(measure,key=lambda x:x['label']),h2_rows=h2rows,**FLAGS)
if __name__=='__main__':print(json.dumps(run(),indent=2,sort_keys=True))
