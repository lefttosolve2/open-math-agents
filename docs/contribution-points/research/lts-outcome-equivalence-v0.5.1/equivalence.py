"""Read-only local qualification of exact proposition conversion. No score authority."""
from dataclasses import dataclass
import csv
import hashlib
import json
from pathlib import Path
import re
import secrets

REF = '7b89561ebeec8b0fd1d224c8a0363128371f9de8'
REPO = 'lefttosolve2/open-math-agents'
STAGE_OID = 'e0e6064c6c70e6e184a9186571a4a4131bfc128b'
CHECK_OID = '6098833f653126b3398d5827a352e3c171291b22'
BRANCHES = {
    'a': ('Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R1.H1.R3', '77c58b6f0a02fa27b2bf9a232f115c8e0813ceda'),
    'b': ('Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H2.R2.H3.R3', 'cf59c9a014ae5b4792084766c2fbbcc64406ad49'),
    'c': ('Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R2.H3.R3', '0f2670234574965c506ce29b5109d523e13c945c'),
    'd': ('Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R1.H3.R3', 'e5e9567991d0918828b7aa565388f06b121d04bc'),
}
SOURCES = {f'reductions/{stem}.lean': oid for stem, oid in BRANCHES.values()} | {
    'statements/oeis-a389219.lean': '71aeac33a07ff37a20c8bc3e609a57f2f6402d2c',
    'proofs/oeis-a389219.lean': '05edc6a4da1fe1c82c2ebb62a2fffd1df498b240',
}
ALLOWED_AXIOMS = frozenset({'propext', 'Classical.choice', 'Quot.sound'})
NS = 'LTSOutcomeQualification'
IDENT = re.compile(r'[A-Za-z_][A-Za-z0-9_.]*', re.ASCII)
HEX40 = re.compile(r'[0-9a-f]{40}', re.ASCII)
HEX64 = re.compile(r'[0-9a-f]{64}', re.ASCII)
MAX_LOG = 2_000_000


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()


def wire(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':'), ensure_ascii=True, allow_nan=False).encode()


def module(branch):
    return 'R_'+BRANCHES[branch][0].replace('.', '_')


def decl(branch, hyp):
    need(branch in BRANCHES and hyp in ('H1','H2','H3','H4'), 'unknown hypothesis')
    return 'OMA.'+module(branch)+'.'+hyp


@dataclass(frozen=True)
class Case:
    id: str
    group: str
    left: str
    right: str
    expected: str
    prelude: str = ''
    imports: tuple[str, ...] = ('Lean',)
    term: str = ''


def real_cases():
    return tuple(Case(f'{hyp.lower()}_a_{b}', 'real', decl('a',hyp), decl(b,hyp), 'equality',
                     imports=tuple('OMAReductions.'+module(x) for x in ('a',b)))
                 for hyp in ('H1','H2','H3') for b in ('b','c','d'))


def controls():
    # Each file is independently elaborated, with a known exact expected result.
    # No equality of H4 is asserted; a failed defeq is not a disproof of equivalence.
    namespace = 'namespace Left\ndef v : Nat := 0\ndef claim : Prop := v = 0\nend Left\nnamespace Right\ndef v : Nat := 1\ndef claim : Prop := v = 0\nend Right'
    return (
        Case('alpha_rename','control','P','Q','equality',
             'def P : Prop := ∀ n : Nat, n = n\ndef Q : Prop := ∀ m : Nat, m = m'),
        Case('transparent_alias','control','P','Q','equality',
             'def P : Prop := 0 = (0 : Nat)\ndef Q : Prop := P'),
        Case('namespace_self','control','Left.claim','Left.claim','equality',namespace),
        Case('same_text_other_context','control','Left.claim','Right.claim','type_mismatch',namespace),
        Case('different_universe','control','P','Q','type_mismatch',
             'def P : Prop := ∀ X : Type, True\ndef Q : Prop := ∀ X : Type 1, True'),
        Case('hidden_hypothesis','control','P','Q','type_mismatch',
             'def P : Prop := ∀ n : Nat, n = 0 → n = 0\ndef Q : Prop := ∀ n : Nat, n = 0'),
        Case('one_way_implication','control','P','Q','type_mismatch',
             'def P : Prop := True ∧ False\ndef Q : Prop := True'),
        Case('distinct_true_propositions','control','P','Q','type_mismatch',
             'def P : Prop := True\ndef Q : Prop := 0 = (0 : Nat)'),
        Case('opposite_polarity','control','P','Q','type_mismatch',
             'def P : Prop := True\ndef Q : Prop := False'),
        Case('forbidden_axiom','control','P','Q','forbidden_axiom',
             'def P : Prop := True\ndef Q : Prop := False\naxiom fabricated : P = Q',term='fabricated'),
    )


def cases():
    return real_cases()+controls()


def qname(case, side):
    value = getattr(case, side)
    need(IDENT.fullmatch(value), 'unsafe declaration name')
    return '_root_.'+value if case.group=='real' else value


def witness(case, nonce=None):
    need(case in cases(), 'case not in fixed qualification plan')
    nonce = nonce or ('LTS_EQ_'+secrets.token_hex(24))
    need(re.fullmatch(r'LTS_EQ_[0-9a-f]{48}',nonce), 'invalid nonce')
    left, right = qname(case,'left'),qname(case,'right')
    lines = ['import '+i for i in case.imports]+['', 'set_option autoImplicit false',
             'set_option relaxedAutoImplicit false', 'namespace '+NS]
    if case.prelude:
        lines.extend(case.prelude.splitlines())
    lines.append('')
    # A direct Eq.refl term, not `by rfl` or proof search. Both propositions
    # must elaborate at Prop. No implication or arbitrary proof of iff is used.
    term = case.term or f'_root_.Eq.refl {left}'
    target_line = len(lines)+1
    lines.append(f'theorem {case.id} : ({left} : Prop) = ({right} : Prop) := {term}')
    mark_line = len(lines)+1
    lines.append(f'#print "{nonce}"')
    audit_line = len(lines)+1
    lines.extend([f'#print axioms {case.id}', 'end '+NS, ''])
    return '\n'.join(lines), {'nonce':nonce,'target_line':target_line,'marker_line':mark_line,
                               'audit_line':audit_line,'theorem':NS+'.'+case.id}


def parse_messages(raw):
    need(isinstance(raw,bytes) and len(raw)<=MAX_LOG,'invalid or excessive Lean output')
    result=[]
    for line in raw.decode('utf-8',errors='strict').splitlines():
        if not line.strip():
            continue
        value=json.loads(line)
        need(isinstance(value,dict) and isinstance(value.get('data'),str)
             and value.get('severity') in ('information','warning','error'), 'invalid Lean JSON message')
        result.append(value)
    return result


def at(m, name, line):
    pos=m.get('pos')
    return (m.get('fileName')==name and isinstance(pos,dict) and pos.get('line')==line
            and pos.get('column')==0 and not m.get('caption'))


def classify(case, metadata, name, rc, raw, *, timed_out=False):
    """Strict adapter for frozen checker-style Lean JSON. Never an issuance receipt."""
    def out(status, passed=False, axioms=None, reason=''):
        return {'status':status,'passed':passed,'axioms':axioms,'reason':reason,
                'production_equivalence_certified':False,'distinct_value_established':False,
                'earned':False,'amount_minor':None,'issuance_enabled':False}
    if timed_out:
        return out('timeout', reason='comparison exceeded local execution budget')
    try:
        need(case in cases(),'unexpected case')
        need(isinstance(rc,int) and not isinstance(rc,bool),'invalid exit status')
        messages=parse_messages(raw)
        errors=[m for m in messages if m['severity']=='error']
        if case.expected=='type_mismatch':
            good=(rc==1 and len(errors)==1 and errors[0].get('fileName')==name
                  and isinstance(errors[0].get('pos'),dict)
                  and errors[0]['pos'].get('line')==metadata['target_line']
                  and re.search(r'\btype mismatch\b',errors[0]['data'],re.I) is not None)
            if good:
                return out('expected_nonconversion',True,reason='definitional conversion rejected at exact witness')
            return out('control_failed',reason='expected exact witness type mismatch, not a generic failure')
        if rc!=0 or errors:
            return out('unresolved',reason='Lean did not accept exact witness')
        # The nonce and report must be unique, position-bound and in the right order.
        marks=[i for i,m in enumerate(messages) if m['data']==metadata['nonce']]
        need(len(marks)==1,'missing or duplicate marker')
        i=marks[0]
        need(messages[i]['severity']=='information' and at(messages[i],name,metadata['marker_line']),'unbound marker')
        shaped=[(j,m) for j,m in enumerate(messages) if re.search(r'depends? on (any )?axioms',m['data'])]
        need(len(shaped)==1,'missing or duplicate axiom report')
        j,m=shaped[0]
        need(j>i and m['severity']=='information' and at(m,name,metadata['audit_line']),'unbound axiom report')
        text=m['data'].rstrip(); thm=re.escape("'"+metadata['theorem']+"'")
        if re.fullmatch(thm+r' does not depend on any axioms',text):
            axioms=[]
        else:
            match=re.fullmatch(thm+r' depends on axioms: \[([^\]]*)\]',text)
            need(match is not None,'wrong theorem or malformed axiom report')
            axioms=[v.strip() for v in match[1].replace('\n',' ').split(',') if v.strip()]
            need(len(axioms)==len(set(axioms)) and all(IDENT.fullmatch(v) for v in axioms),'invalid axiom list')
        bad=set(axioms)-ALLOWED_AXIOMS
        if case.expected=='forbidden_axiom':
            # Lean may print names relative to the witness namespace. Only the
            # fixed negative control declares this exact synthetic axiom. Both
            # spellings are forbidden everywhere else; neither joins the allowlist.
            need(bad in ({NS+'.fabricated'}, {'fabricated'}),
                 'forbidden-axiom control did not expose exact forbidden axiom')
            return out('expected_axiom_rejection',True,sorted(axioms),'kernel accepted a proof that the audit must reject')
        if bad:
            return out('forbidden_axioms',False,sorted(axioms),'outside existing checker allowlist')
        return out('local_definitional_equality',True,sorted(axioms),
                   'exact Eq.refl witness accepted in local staged environment')
    except (ValueError,TypeError,KeyError,AttributeError,UnicodeError) as e:
        return out('unresolved',reason=str(e))


def verify_baseline_plan(root):
    """Compare packaged plan against an independently pinned 9-edge census."""
    manifest=json.loads((root/'evidence/source-examples.json').read_text())
    need(manifest['repository']==REPO and manifest['ref']==REF,'baseline provenance changed')
    got={}
    for item in manifest['files']:
        path=item['path']; local=Path(item['local'])
        need(path in SOURCES and path not in got and item['git_blob']==SOURCES[path] and
             local.parent==Path('source-examples') and local.name not in ('.','..'),'baseline source changed')
        data=(root/'evidence'/local).read_bytes()
        need(git_blob(data)==SOURCES[path],'baseline blob mismatch')
        got[path]=sha(data)
    need(set(got)==set(SOURCES),'baseline source census mismatch')
    by_decl={decl(b,h):got[f'reductions/{stem}.lean'] for b,(stem,_) in BRANCHES.items() for h in ('H1','H2','H3','H4')}
    with (root/'results/comparison-jobs.csv').open(newline='') as f:
        rows=list(csv.DictReader(f))
    expected={frozenset((c.left,c.right)) for c in real_cases()}
    observed=set()
    for row in rows:
        l,r=row['left_declaration'],row['right_declaration']; pair=frozenset((l,r))
        need(pair in expected and pair not in observed,'comparison plan changed or duplicated')
        need(row['left_artifact_sha256']==by_decl[l] and row['right_artifact_sha256']==by_decl[r]
             and row['state']=='pending_comparison' and row['earned']=='False' and row['issuance_enabled']=='False',
             'comparison evidence changed')
        observed.add(pair)
    need(observed==expected and len(rows)==9,'comparison plan incomplete')
    return got


def summarize(rows):
    expected={c.id:c for c in cases()}
    need(len(rows)==len(expected) and {r['id'] for r in rows}==set(expected),'incomplete or duplicate comparison census')
    positive=[]; controls_pass=0
    for row in rows:
        c=expected[row['id']]
        need(row['group']==c.group and row['expected']==c.expected,'comparison scope mismatch')
        status = {'equality':'local_definitional_equality','type_mismatch':'expected_nonconversion',
                  'forbidden_axiom':'expected_axiom_rejection'}[c.expected]
        if row.get('passed') is True:
            need(row.get('status')==status,'incorrect passing status')
            if c.group=='real':positive.append(c.id)
            else:controls_pass+=1
    components={h:[b for b in ('b','c','d') if f'{h.lower()}_a_{b}' in positive] for h in ('H1','H2','H3')}
    return {'real_passed':len(positive),'real_total':9,'controls_passed':controls_pass,'controls_total':len(controls()),
            'complete_local_groups':sum(len(bs)==3 for bs in components.values()),'local_anchor_edges':components,
            'all_passed':len(positive)==9 and controls_pass==len(controls()),
            'production_equivalence_certified':False,'distinct_value_established':False,
            'earned':False,'amount_minor':None,'issuance_enabled':False}
