"""Fixed-scope, nonposting proof transfer. This is not a production receipt."""
from dataclasses import dataclass
import hashlib, io, json, re, secrets, stat, zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
REF = '7b89561ebeec8b0fd1d224c8a0363128371f9de8'
REPO = 'lefttosolve2/open-math-agents'
UPSTREAM = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
V07_SHA = '9bbaa8ab77295fbea7d9ab8de28e04570d395a461b9e396b778f52f284c809d7'
V06_SHA = '90f07fb20fa2dec9abda7f13d998c445f53abf86e1e40644f380579f21ef731c'
V051_SHA = '32f4f143ef4b56800ce3444af4665b62e65f1a721607fee54543d3c787d80d53'
DB_SHA = '27f7ddbfa6f644d1d4926b480e1fa07800a1c236108b8e4d1a385b7c74539ffb'
SOURCE_SHA = '6f3504505adb2814afe84ed65031fbe163dd0324eebd057afe8f331225916bf5'
SOURCE_BLOB = '2fbc86eaa268bc8c9910f023da2b151a347cd8e2'
SOURCE_MODULE = 'LTSReuseOriginalAH2_6f3504505adb'
SOURCE_FILE = SOURCE_MODULE + '.lean'
EVIDENCE_ID = '7415bcea17d07b6a23e949b0ec3162e055c97dbfb0b34a99dcd5b130f6af6b53'
ENV_DIGEST = 'e25bcc2088418a69faf97e89417b2b3d5abbf096440715f2cddf865cc42f5321'
STEMS = {
    'A':'Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R1.H1.R3',
    'B':'Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H2.R2.H3.R3',
    'C':'Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R2.H3.R3',
    'D':'Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R1.H3.R3',
}
OCC = {
 'A': ('4eede0c72e6a51e2a8713c79bfe61963d610d34fb79f1814d4ba98539bbc37c0','77c58b6f0a02fa27b2bf9a232f115c8e0813ceda','7e2520e1adb11c7e1a635ecf84247b20d9c8b5c74740bc46b8a6aafc63dac5ed'),
 'B': ('71fe798100a365346c21f0583e2d54b37b17a72a72f719301663c9ab55802fcb','cf59c9a014ae5b4792084766c2fbbcc64406ad49','a1ac44498a4a427bf2da98a3f03cfaada15657df685ab9a95e18644fd3b1ace8'),
 'C': ('e0c731025773ddd2ab6711e5fa3afd652db785eac1c25f111e205ca92b0c84c3','0f2670234574965c506ce29b5109d523e13c945c','0518a766a199f4a9f55fe031a125b812f18f74d9ec3a398d9e63b23cfb52b1a0'),
 'D': ('e3fe054eb2124481b5a67802a0891a72f1327cdd8fbadc09a09ea742c1426ca3','e5e9567991d0918828b7aa565388f06b121d04bc','fa2283e456b980ae947c4fcd2ea77c78c3705402a5b22be8f846f783acfe1bba'),
}
SOURCE_PATH = 'proofs/'+STEMS['A']+'.H2.lean'
ALLOWED = frozenset({'propext','Classical.choice','Quot.sound'})
NS = 'LTSReuseQualification'
MAX_LOG=2_000_000
FLAGS={k:False for k in ('authenticity_established','production_equivalence_certified','proof_reuse_authorized','scoring_authorized','credit_denial_authorized','submission_authorized','issuance_enabled','earned','novelty_established','distinct_value_established')}
FLAGS['amount_minor']=None


def need(ok,reason):
    if not ok: raise ValueError(reason)


def sha(raw): return hashlib.sha256(raw).hexdigest()
def blob(raw): return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
def wire(value): return json.dumps(value,sort_keys=True,separators=(',',':'),ensure_ascii=True,allow_nan=False).encode()

def strict_json(raw):
    def pairs(xs):
        d={}
        for k,v in xs:
            need(k not in d,'duplicate JSON field');d[k]=v
        return d
    def reject(s): raise ValueError('nonfinite JSON value')
    return json.loads(raw,object_pairs_hook=pairs,parse_constant=reject)

def unpack_pinned(raw,expected,top,destination):
    need(sha(raw)==expected,'pinned archive differs: '+top)
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        names=z.namelist();need(len(names)==len(set(names)) and len(names)<=128,'invalid archive census')
        need(sum(i.file_size for i in z.infolist())<=8_000_000,'archive expansion exceeds bound')
        for i in z.infolist():
            p=Path(i.filename)
            need(not p.is_absolute() and p.parts and p.parts[0]==top and '..' not in p.parts and not stat.S_ISLNK(i.external_attr>>16),'unsafe archive member')
        z.extractall(destination)
    return destination/top

def extract_baselines(scratch,root=ROOT):
    v07=unpack_pinned((root/'baselines/v07.zip').read_bytes(),V07_SHA,'lts-outcome-proof-reuse-v0.7',scratch)
    v06=unpack_pinned((v07/'baselines/v06.zip').read_bytes(),V06_SHA,'lts-verified-outcome-registry-v0.6',scratch)
    v051=unpack_pinned((v06/'baselines/v051.zip').read_bytes(),V051_SHA,'lts-outcome-equivalence-v0.5.1',scratch)
    return v07,v051

def module(branch): return 'OMAReductions.R_'+STEMS[branch].replace('.','_')
def decl(branch,hyp='H2'): return 'OMA.R_'+STEMS[branch].replace('.','_')+'.'+hyp

def source_exact(raw):
    need(isinstance(raw,bytes) and sha(raw)==SOURCE_SHA and blob(raw)==SOURCE_BLOB,'original proof bytes differ')
    need(b'-- Credit: @TnzGit' in raw,'source attribution missing')
    return raw

def plan_from_audit(audit,raw):
    """Only called on a fresh re-audit of the pinned V0.7 inputs, not an external summary."""
    source_exact(raw)
    need(audit['status']=='PASS_ACTUAL_RETAINED_REGISTRY_REAUDIT' and audit['database_sha256']==DB_SHA
         and audit['file_count']==73 and all(audit[k] is True for k in ('exact_replay','database_unchanged','view_reproduced')),
         'actual registry audit missing')
    need(all(type(audit[k]) is int and audit[k]==0 for k in ('actual_awards','authenticated_checker_receipts','production_verified_relationships')),'unexpected authority in input audit')
    view=audit['view']; need(len(view['occurrences'])==16 and len(view['active_local_environments'])==1 and len(view['audited_local_runs'])==1,'registry census differs')
    env=view['active_local_environments'][0];run=view['audited_local_runs'][0]
    need(env['environment_digest']==ENV_DIGEST and run['environment_digest']==ENV_DIGEST and run['evidence_id']==EVIDENCE_ID and run['withdrawn'] is False and run['local_consistency_passed'] is True,'local evidence missing or withdrawn')
    need(len(env['direct_edges'])==9 and len(env['groups'])==3,'relationship census differs')
    h2={r['branch']:r for r in view['occurrences'] if r['hypothesis']=='H2'}
    need(len(h2)==4 and set(h2)==set(STEMS),'H2 occurrence census differs')
    for branch,r in h2.items():
        need((r['id'],r['git_blob'],r['blob_sha256'])==OCC[branch] and r['path']=='reductions/'+STEMS[branch]+'.lean' and r['declaration']==decl(branch) and r['repository']==REPO and r['frozen_ref']==REF,'proposition identity differs')
    for b in ('B','C','D'):
        rows=[e for e in env['direct_edges'] if e['case']==f'h2_a_{b.lower()}']
        need(len(rows)==1 and (rows[0]['left_id'],rows[0]['right_id'])==(OCC['A'][0],OCC[b][0]),'missing exact direct H2 relationship')
        w=rows[0]['witnesses'];need(len(w)==1 and w[0]['evidence_id']==EVIDENCE_ID and w[0]['left']==decl('A') and w[0]['right']==decl(b) and set(w[0]['axioms'])<=ALLOWED,'wrong retained witness')
    candidates=[c for c in audit['proof_candidates'] if c['branch']=='A']
    need(len(candidates)==1,'source candidate missing')
    c=candidates[0]
    expected={'file':'A-H2.lean','git_blob':SOURCE_BLOB,'sha256':SOURCE_SHA,'path':SOURCE_PATH,'occurrence_id':OCC['A'][0],
      'target_declaration':decl('A'),'proposition_blob':OCC['A'][1],'pr':180935,'head':'99ac05129b155505877d42458ff4dec30a61a4cb','landing':'58ae90d5e50aa29a58dc8b365e9bff6d1c022175','pr_author_github_id':24201878,'merge_change':'modified','authenticated_checker_receipt':False}
    need(all(c.get(k)==v and type(c.get(k)) is type(v) for k,v in expected.items()),'source provenance differs')
    return {'protocol':'lts.local-proof-reuse.v0.8','repository':REPO,'frozen_ref':REF,'prior_local_evidence_id':EVIDENCE_ID,
        'prior_environment_digest':ENV_DIGEST,'source':{**expected,'original_source_credit':'@TnzGit','sole_authorship_established':False,
        'reported_credit_state':c['reported_credit_state'],'reported_verdict':c['reported_verdict']},
        'targets':{b:{'id':OCC[b][0],'declaration':decl(b),'git_blob':OCC[b][1]} for b in ('B','C','D')},
        'primary_target':'D.H2','current_target_state_established':False,'target_new_value_established':False,**FLAGS}

@dataclass(frozen=True)
class Case:
    id: str
    branch: str
    hyp: str
    kind: str
    expected: str

CASES=(Case('source_guard','A','H2','proof','accepted'),Case('equality_a_d','D','H2','equality','accepted'),
       Case('reuse_b','B','H2','proof','accepted'),Case('reuse_c','C','H2','proof','accepted'),Case('reuse_d','D','H2','proof','accepted'),
       Case('wrong_h1','D','H1','proof','type_mismatch'),Case('wrong_h3','D','H3','proof','type_mismatch'),
       Case('wrong_polarity','D','H2','negation','type_mismatch'),Case('forbidden_axiom','D','H2','forbidden','forbidden_axiom'))


def witness(case,nonce=None):
    need(case in CASES,'unknown or modified case')
    nonce=nonce or 'LTS_REUSE_'+secrets.token_hex(24)
    need(isinstance(nonce,str) and re.fullmatch(r'LTS_REUSE_[a-f0-9]{48}',nonce),'invalid nonce')
    a='_root_.'+decl('A');t='_root_.'+decl(case.branch,case.hyp)
    # The source guard imports only the compiled original source, not a rewritten proof.
    imports=[SOURCE_MODULE] if case.kind!='equality' else [module('A')]
    if case.branch!='A':imports.append(module(case.branch))
    lines=['import '+m for m in imports]+['','-- Original proof source: '+SOURCE_PATH,
      '-- Source credit as recorded: @TnzGit; PR #180935 (not sole-authorship or award evidence).',
      'set_option autoImplicit false','set_option relaxedAutoImplicit false','namespace '+NS,'']
    typ=t;term='_root_.OMA.solution'
    if case.kind=='equality':typ=f'({a} : Prop) = ({t} : Prop)';term='_root_.Eq.refl '+a
    elif case.kind=='negation':typ=f'Not ({t})'
    elif case.kind=='forbidden':lines+=['axiom fabricated : '+t,''];term='fabricated'
    line=len(lines)+1
    lines.append(f'theorem {case.id} : {typ} := {term}')
    marker=len(lines)+1; lines.append(f'#print "{nonce}"')
    audit=len(lines)+1; lines.extend([f'#print axioms {case.id}','end '+NS,''])
    return '\n'.join(lines).encode(),{'nonce':nonce,'target_line':line,'marker_line':marker,'audit_line':audit,'theorem':NS+'.'+case.id}


def messages(raw):
    need(isinstance(raw,bytes) and len(raw)<=MAX_LOG,'invalid or excessive Lean output')
    result=[]
    for s in raw.decode('utf-8',errors='strict').splitlines():
        if not s.strip():continue
        m=strict_json(s);need(isinstance(m,dict) and isinstance(m.get('data'),str) and m.get('severity') in ('information','warning','error'),'malformed Lean message')
        result.append(m)
    return result

def at(m,name,line,column=None):
    p=m.get('pos');return m.get('fileName')==name and isinstance(p,dict) and type(p.get('line')) is int and p['line']==line and (column is None or type(p.get('column')) is int and p['column']==column) and not m.get('caption')

def classify(case,meta,name,rc,raw,timed_out=False):
    def out(status,passed=False,axioms=None,reason=''):
        return {'status':status,'passed':passed,'axioms':axioms,'reason':reason,**FLAGS}
    try:
        need(case in CASES and name=='LTSReuseWitness_'+case.id+'.lean','wrong case or witness file')
        _,expected=witness(case,meta['nonce']);need(meta==expected,'witness metadata differs')
        need(type(rc) is int and type(timed_out) is bool,'invalid execution result')
        if timed_out:return out('timeout',reason='local check timed out')
        msgs=messages(raw);errors=[m for m in msgs if m['severity']=='error']
        if case.expected=='type_mismatch':
            if rc==1 and len(errors)==1 and at(errors[0],name,meta['target_line']) and re.search(r'\btype mismatch\b',errors[0]['data'],re.I):return out('expected_type_mismatch',True)
            return out('control_failed',reason='expected exact type mismatch at transfer, not generic failure')
        if rc!=0 or errors:return out('unresolved',reason='Lean did not accept witness')
        marks=[i for i,m in enumerate(msgs) if m['data']==meta['nonce']]
        need(len(marks)==1,'missing or duplicate nonce');i=marks[0]
        need(msgs[i]['severity']=='information' and at(msgs[i],name,meta['marker_line'],0),'unbound marker')
        reports=[(j,m) for j,m in enumerate(msgs) if re.search(r'depends? on (any )?axioms',m['data'])]
        need(len(reports)==1,'missing or duplicate axiom report');j,m=reports[0]
        need(j>i and m['severity']=='information' and at(m,name,meta['audit_line'],0),'unbound audit')
        report=m['data'].rstrip();thm=re.escape("'"+meta['theorem']+"'")
        if re.fullmatch(thm+r' does not depend on any axioms',report):ax=[]
        else:
            mt=re.fullmatch(thm+r' depends on axioms: \[([^\]]*)\]',report);need(mt is not None,'wrong theorem or malformed audit')
            ax=[v.strip() for v in mt[1].replace('\n',' ').split(',') if v.strip()]
            need(len(ax)==len(set(ax)) and all(re.fullmatch(r'[A-Za-z_][A-Za-z0-9_.]*',v) for v in ax),'malformed axiom names')
        bad=set(ax)-ALLOWED
        if case.expected=='forbidden_axiom':
            need(bad in ({'fabricated'},{NS+'.fabricated'}),'exact negative control axiom missing or additional forbidden axiom present')
            return out('expected_axiom_rejection',True,sorted(ax))
        if bad:return out('forbidden_axioms',False,sorted(ax))
        return out('local_equality_accepted' if case.kind=='equality' else 'local_proof_accepted',True,sorted(ax))
    except (ValueError,TypeError,KeyError,AttributeError,UnicodeError) as e:return out('unresolved',reason=str(e))


def summarize(rows,source_compiled):
    need(type(source_compiled) is bool,'invalid source compile state')
    by={r['id']:r for r in rows};need(len(by)==len(rows)==len(CASES) and set(by)=={c.id for c in CASES},'incomplete or duplicated witness census')
    expected={'type_mismatch':'expected_type_mismatch','forbidden_axiom':'expected_axiom_rejection'}
    good=set()
    for c in CASES:
        r=by[c.id];need(r['expected']==c.expected and all(r.get(k) is v for k,v in FLAGS.items()),'witness scope or authority differs')
        need(type(r['passed']) is bool,'invalid witness pass flag')
        if r['passed']:
            status=expected.get(c.expected,'local_equality_accepted' if c.kind=='equality' else 'local_proof_accepted')
            need(r['status']==status,'invalid passing witness status');good.add(c.id)
    source_ok=source_compiled and 'source_guard' in good
    positives=[b for b in ('b','c','d') if source_ok and f'reuse_{b}' in good]
    all_passed=source_compiled and len(good)==len(CASES)
    return {'source_compiled':source_compiled,'source_guard_passed':source_ok,'direct_target_rechecks_passed':len(positives),'direct_target_rechecks_total':3,
      'rechecked_targets':[b.upper()+'.H2' for b in positives], 'primary_target_locally_checked':source_ok and 'reuse_d' in good and 'equality_a_d' in good,
      'controls_passed':sum(c.id in good for c in CASES if c.expected!='accepted'),'controls_total':4,
      'witnesses_passed':len(good),'witnesses_total':len(CASES),'all_passed':all_passed,**FLAGS}
