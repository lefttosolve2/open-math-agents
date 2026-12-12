#!/usr/bin/env python3
"""Read-only research lookup for the exact V0.8 cohort. Never submits or awards."""
import argparse, json, os, re, shutil, subprocess, sys, zipfile
from pathlib import Path
from evidence_audit import ROOT, REF, REPO, ENV, FLAGS, COUNTS, RUN, audit, sha, wire, strict_json, require, hexpin

RELEASE_FILES={'README.md','evidence_audit.py','discover.py','test_discovery.py','run_qualification.py',
               'baselines/v08.zip','evidence/actual-v08-run.zip'}
MAX_BATCH=64
MAX_QUERY=512


def verify_package(root=ROOT):
    seen=set()
    for line in (root/'SHA256SUMS.txt').read_text(encoding='utf-8').splitlines():
        digest,name=line.split('  ',1)
        require(name in RELEASE_FILES and name not in seen and hexpin(digest),'invalid release manifest')
        p=root/name; require(p.is_file() and not p.is_symlink() and p.stat().st_size<=8_000_000 and sha(p.read_bytes())==digest,'release file changed: '+name);seen.add(name)
    require(seen==RELEASE_FILES,'incomplete release manifest')


def target_path(o): return 'proofs/'+o['path'].split('/')[-1][:-5]+'.'+o['hypothesis']+'.lean'
def label(o): return o['branch']+'.'+o['hypothesis']
def source_url(p): return 'https://github.com/'+REPO+'/blob/'+REF+'/'+p


class Catalogue:
    """Immutable archive projection; no cache is accepted as evidence on a new CLI invocation."""
    def __init__(self,a):
        # Only the independently rederived catalogue is passed by the CLI.
        require(a['status']=='PASS_RETAINED_V08_CONSISTENCY_ONLY' and a['run_archive_sha256']==RUN and
                a['environment_digest']==ENV and a['summary']['all_passed'] is True and
                all(a.get(k,True) is v for k,v in FLAGS.items()) and
                all(type(a.get(k)) is int and a[k]==v for k,v in COUNTS.items()),'unqualified catalogue')
        self.a=a
        self.by_id={o['id']:o for o in a['registry_view']['occurrences']}
        require(len(self.by_id)==16 and len(a['registry_view']['occurrences'])==16 and
                {label(o) for o in self.by_id.values()}=={b+'.H'+str(h) for b in 'ABCD' for h in range(1,5)},'unexpected cohort')
        self.aliases={}
        for o in self.by_id.values():
            require(o['repository']==REPO and o['frozen_ref']==REF,'cohort version differs')
            pp=target_path(o)
            for k in (label(o),o['id'],o['declaration'],'_root_.'+o['declaration'],pp,pp[7:-5],o['path']):
                self.aliases.setdefault(k,set()).add(o['id'])
        self.groups={}
        self.edges={}
        env=a['registry_view']['active_local_environments'][0]
        for g in env['groups']:
            require(g['state']=='local_consistency_only' and len(g['member_ids'])==4 and set(g['member_ids'])<=self.by_id.keys(),'invalid local group')
            for i in g['member_ids']:
                require(i not in self.groups,'overlapping local groups');self.groups[i]=g
        require(len(self.groups)==12,'unexpected group census')
        for edge in env['direct_edges']:
            l,r=edge['left_id'],edge['right_id'];key=frozenset((l,r))
            require(len(key)==2 and l in self.groups and r in self.groups and self.groups[l]['id']==self.groups[r]['id'] and key not in self.edges,'invalid direct relationship')
            self.edges[key]=edge['case']
        require(len(self.edges)==9,'unexpected relationship census')
        self.observed={o['occurrence_id']:o for o in a['historical_proof_observations']}
        require(len(self.observed)==3 and {label(self.by_id[i]) for i in self.observed}=={'A.H2','B.H2','C.H2'},'unexpected historical proof observations')
        self.source=a['source'];self.source_id=self.source['occurrence_id']
        require(label(self.by_id[self.source_id])=='A.H2','unexpected source')
        self.transfers={}
        bycase={w['id']:w for w in a['witnesses']}
        for b,t in a['plan']['targets'].items():
            w=bycase['reuse_'+b.lower()];o=self.by_id[t['id']]
            require(label(o)==b+'.H2' and w['target']==o['declaration'] and w['passed'] is True and w['status']=='local_proof_accepted' and w['environment_digest']==ENV and
                self.groups[o['id']]['id']==self.groups[self.source_id]['id'],'unqualified direct transfer')
            self.transfers[o['id']]=w
        require(len(self.transfers)==3,'unexpected transfer census')
        self.suppressible={a['prior_evidence_id'],a['run_archive_sha256'],self.source['sha256'],*self.by_id}

    def list_targets(self): return sorted(label(o) for o in self.by_id.values())

    def suppression_set(self,path=None):
        if path is None:return frozenset()
        p=Path(path);require(p.is_file() and not p.is_symlink() and p.stat().st_size<=8192,'invalid local suppression file')
        data=strict_json(p.read_bytes());require(isinstance(data,list) and len(data)<=len(self.suppressible) and all(isinstance(s,str) and s in self.suppressible for s in data) and len(set(data))==len(data),'suppression file must contain unique known evidence or occurrence IDs')
        return frozenset(data)

    def lookup(self,q,snapshot=None,suppress=frozenset()):
        # Snapshot is always explicitly described as a local committed tree, not live service state.
        require(isinstance(q,str) and 1<=len(q)<=MAX_QUERY and re.fullmatch(r'[A-Za-z0-9_./:-]+',q) and '..' not in q and not q.startswith('/'),'invalid exact target query')
        require(isinstance(suppress,frozenset) and suppress<=self.suppressible,'invalid local suppression set')
        snap=snapshot or {'status':'NOT_CHECKED','head':None,'target_paths':{}}
        result={'query':q,'repository':REPO,'frozen_ref':REF,'snapshot_status':snap['status'],
                'checked_local_head':snap.get('head'),'current_target_state':'unknown',
                'evidence_level':'retained_local_consistency_only','local_evidence_not_live':True,
                'candidate':None,'related_propositions':[],**FLAGS,**COUNTS}
        matches=self.aliases.get(q,set())
        if len(matches)!=1:
            result.update(status='AMBIGUOUS_TARGET' if matches else 'OUTSIDE_QUALIFIED_COHORT',
                          matching_targets=sorted(label(self.by_id[i]) for i in matches),
                          explanation='Select an exact obligation.' if matches else 'No qualified record in this limited index. Absence does not establish novelty.')
            return result
        o=self.by_id[next(iter(matches))]; i=o['id'];p=target_path(o)
        result['target']={'id':i,'label':label(o),'declaration':o['declaration'],'reduction_path':o['path'],'reduction_git_blob':o['git_blob'],'proof_path':p}
        result['target_path_at_checked_commit']=snap['target_paths'].get(p,'not_checked')
        observation=self.observed.get(i)
        result['historical_target_proof_observation']=None if observation is None else {
            'path':observation['path'],'git_blob':observation['git_blob'],'source_sha256':observation['sha256'],
            'historical_pr':observation['pr'],'authenticated_checker_receipt':False}
        if label(o)=='D.H2':result['historical_priority_observation']=self.a['historical_d_h2_note']
        if snap['status'] not in ('NOT_CHECKED','MATCHED_FROZEN_COMMIT'):
            result.update(status='WITHHELD_LOCAL_SNAPSHOT',explanation='The requested local checkout could not be matched to the qualified frozen commit. Rebuild evidence before making a current reuse recommendation.')
            return result
        if i in suppress or self.a['prior_evidence_id'] in suppress:
            result.update(status='WITHHELD_LOCAL_SUPPRESSION',explanation='Local restriction suppresses this retained evidence or occurrence. No relationship or proof recommendation is returned.')
            return result
        if i in self.groups:
            g=self.groups[i]
            # Preserve direct vs transitive evidence. Suppressed nodes are not
            # used as bridges for an inferred relationship.
            allowed=set(g['member_ids'])-suppress; reached={i}; todo=[i]
            while todo:
                x=todo.pop()
                for y in allowed-reached:
                    if frozenset((x,y)) in self.edges:reached.add(y);todo.append(y)
            result['related_propositions']=[{'label':label(self.by_id[j]),'id':j,
                'relationship_hint':'direct_local_consistency' if frozenset((i,j)) in self.edges else 'inferred_local_group_relationship',
                'direct_case':self.edges.get(frozenset((i,j)))} for j in sorted(reached-{i},key=lambda j:label(self.by_id[j]))]
            result['relationship_evidence_id']=self.a['prior_evidence_id']
        if i in self.transfers or i==self.source_id:
            if {self.source_id,self.source['sha256'],self.a['run_archive_sha256']}&suppress:
                result.update(status='WITHHELD_LOCAL_SUPPRESSION',explanation='Local restriction suppresses the retained proof or transfer evidence.')
                return result
            w=self.transfers.get(i)
            result['candidate']={'kind':'recorded_direct_transfer' if w else 'recorded_source_proof',
                'source_occurrence_id':self.source_id,'source_label':'A.H2','source_path':self.source['path'],
                'source_git_blob':self.source['git_blob'],'source_sha256':self.source['sha256'],
                'source_url':source_url(self.source['path']),'source_credit_as_recorded':self.source['original_source_credit'],
                'pr':self.source['pr'],'historical_batch_url':'https://github.com/'+REPO+'/pull/'+str(self.source['pr']),
                'historical_credit_state':self.source['reported_credit_state'],'sole_authorship_established':False,
                'source_merge_change':self.source['merge_change'],'historical_checker_receipt_authenticated':False,
                'proof_reuse_run_digest':RUN,'result_sha256':self.a['result_sha256'],'environment_digest':ENV,
                'compiled_module_bytes_available':False,'target_witness':None if w is None else {'id':w['id'],'sha256':w['witness_sha256'],'reported_status':w['status'],'axioms':w['axioms']}}
            if i==self.source_id:
                result.update(status='RETAINED_SOURCE_PROOF',explanation='Original proof compilation and exact source guard were reported successful in the retained run. This is not a new contribution.')
            elif result['target_path_at_checked_commit']=='present':
                result.update(status='TARGET_FILE_PRESENT_AT_FROZEN_COMMIT',explanation='A proof file already exists at the checked commit. The historical transfer is retained for research; do not treat this as an unfilled obligation.')
            elif observation is not None:
                result.update(status='HISTORICAL_TARGET_PROOF_OBSERVED',explanation='The frozen evidence already includes a proof observation for this target. The successful local transfer is retained for research, not a recommendation to solve an unfilled obligation.')
            else:
                result.update(status='RETAINED_LOCAL_TRANSFER',explanation='The retained local run reports a successful direct reuse of A.H2 for this exact target. Fresh authenticated target verification and live availability are not established.')
            return result
        if i in self.groups:
            result.update(status='RELATIONSHIP_ONLY',explanation='Retained local equality relationships exist, but no proof-transfer qualification exists for this obligation in this package.')
        else:
            result.update(status='UNRESOLVED_RELATIONSHIP',explanation='No qualified relationship in this limited cohort. This does not establish that the mathematics is new or different.')
        return result

    def lookup_many(self,queries,snapshot=None,suppress=frozenset()):
        require(isinstance(queries,(list,tuple)) and 1<=len(queries)<=MAX_BATCH,'batch must contain 1–64 exact targets')
        return [self.lookup(q,snapshot,suppress) for q in queries]


def git_read(repo,args,max_bytes=8_000_000):
    # Fixed read commands only. Prevent credential inheritance, replace refs,
    # optional locks and lazy fetch from partial clones. No checkout or config write.
    exe=shutil.which('git');require(exe is not None,'Git unavailable')
    env={'PATH':os.defpath,'LANG':'C','LC_ALL':'C','GIT_CONFIG_NOSYSTEM':'1','GIT_CONFIG_GLOBAL':os.devnull,
         'GIT_TERMINAL_PROMPT':'0','GIT_NO_LAZY_FETCH':'1','GIT_ALLOW_PROTOCOL':'','GIT_OPTIONAL_LOCKS':'0','GIT_NO_REPLACE_OBJECTS':'1'}
    p=subprocess.run([exe,'--no-replace-objects','--no-optional-locks','--literal-pathspecs','-c','protocol.allow=never','-c','core.fsmonitor=false','-C',str(repo),*args],
                     env=env,stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=20)
    require(p.returncode==0 and len(p.stdout)<=max_bytes,'local Git read unavailable')
    return p.stdout


def git_blob(raw): return __import__('hashlib').sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def inspect_local_snapshot(repo,a,expected_ref=REF):
    """Verify committed bytes, not working files or production state.

    expected_ref is injectable only for disposable test repositories; CLI uses REF.
    """
    head=None
    try:
        repo=Path(repo).expanduser().resolve(strict=True);require(repo.is_dir(),'local repository missing')
        top=git_read(repo,['rev-parse','--show-toplevel']).decode().strip();require(Path(top).resolve()==repo,'select repository root')
        head=git_read(repo,['rev-parse','--verify','HEAD^{commit}']).decode().strip();require(hexpin(head,40),'invalid local commit')
        if head!=expected_ref:return {'status':'DIFFERENT_COMMIT','head':head,'target_paths':{},'current_target_state_established':False}
        required={r['path']:(r['git_blob'],r['sha256']) for r in a['staged_sources']}
        src=a['source'];required[src['path']]=(src['git_blob'],src['sha256'])
        for obs in a['historical_proof_observations']:required[obs['path']]=(obs['git_blob'],obs['sha256'])
        required['data/catalog.json']=(None,a['catalog_sha256'])
        required['tools/check.sh']=(a['checker_git_blob'],None)
        required['tools/oma_stage.lean']=(a['stage_git_blob'],None)
        targets={target_path(o) for o in a['registry_view']['occurrences']}
        paths=sorted(required.keys()|targets)
        raw=git_read(repo,['ls-tree','-r','-z',head,'--',*paths],1_000_000)
        tree={}
        for line in raw.split(b'\0'):
            if not line:continue
            left,name=line.split(b'\t',1);mode,kind,oid=left.decode('ascii').split();p=name.decode('utf-8')
            require(p in paths and p not in tree and kind=='blob' and mode in ('100644','100755') and hexpin(oid,40),'unexpected or nonregular committed path')
            tree[p]=oid
        for p,(oid,digest) in required.items():
            found=tree.get(p);require(found is not None and (oid is None or found==oid),'required committed artifact differs: '+p)
            # Object IDs are not enough for the additional recorded SHA-256 binding.
            b=git_read(repo,['cat-file','blob',found]);require(git_blob(b)==found and (digest is None or sha(b)==digest),'required bytes differ: '+p)
        # A concurrent HEAD movement never promotes the result. It remains a commit snapshot only.
        require(git_read(repo,['rev-parse','--verify','HEAD^{commit}']).decode().strip()==head,'local HEAD changed while reading')
        return {'status':'MATCHED_FROZEN_COMMIT','head':head,'target_paths':{p:'present' if p in tree else 'absent' for p in targets},
                'required_committed_artifacts_checked':len(required),'current_target_state_established':False}
    except (ValueError,OSError,UnicodeError,TypeError,KeyError,subprocess.SubprocessError):
        return {'status':'UNAVAILABLE_OR_MISMATCH','head':head,'target_paths':{},'current_target_state_established':False}


def format_result(r):
    lines=[r['query']+': '+r['status'],r['explanation']]
    if r['candidate']:
        c=r['candidate'];lines+=['Original source credit (recorded): '+c['source_credit_as_recorded'],'Source: '+c['source_url'],'Historical PR: '+c['historical_batch_url']]
        if c['target_witness']:lines.append('Retained target check: '+c['target_witness']['id']+' — '+c['target_witness']['reported_status'])
    if r['related_propositions']:lines.append('Related local propositions: '+', '.join(o['label'] for o in r['related_propositions']))
    if r.get('historical_priority_observation'):lines.append('Historical note: '+r['historical_priority_observation']['note'])
    if r.get('matching_targets'):lines.append('Choose: '+', '.join(r['matching_targets']))
    lines.append('Local snapshot: '+r['snapshot_status']+'; current site availability unknown.')
    lines.append('Research lead only. No scoring, credit denial, or submission authorized.')
    return '\n'.join(lines)


def main(argv=None):
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('targets',nargs='*');p.add_argument('--all',action='store_true');p.add_argument('--json',action='store_true');p.add_argument('--repo',type=Path,help='optional local root; committed frozen tree only');p.add_argument('--suppress-file',type=Path,help='optional local list of known evidence/occurrence digests to suppress')
    args=p.parse_args(argv)
    try:
        verify_package();a=audit();cat=Catalogue(a)
        require(not(args.all and args.targets),'use either explicit targets or --all')
        q=cat.list_targets() if args.all else args.targets
        require(1<=len(q)<=MAX_BATCH,'supply target(s) or --all')
        suppress=cat.suppression_set(args.suppress_file)
        snap=inspect_local_snapshot(args.repo,a) if args.repo is not None else None
        rows=cat.lookup_many(q,snap,suppress)
        if args.json:print(json.dumps(rows if args.all or len(rows)!=1 else rows[0],indent=2,sort_keys=True,allow_nan=False))
        else:print('\n\n'.join(format_result(x) for x in rows))
        return 0
    except (ValueError,OSError,KeyError,TypeError,subprocess.SubprocessError,zipfile.BadZipFile) as e:
        print(json.dumps({'status':'BLOCKED','reason':str(e),**FLAGS,**COUNTS},indent=2),file=sys.stderr);return 2


if __name__=='__main__':sys.exit(main())
