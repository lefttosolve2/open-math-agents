import OMAReductions.R_mo_104415_R1_H2_R1_H1_R1
import Mathlib.Tactic
namespace P
open Function
private lemma Z {p : Prop} [Decidable p] (h : p := by decide) : p := h
private lemma uN {α β} [DecidableEq α] {f : α → β} {a b : α} {v : β} (h : b ≠ a) : update f a v b = f b := update_of_ne h v f
private lemma uS {α β} [DecidableEq α] {f : α → β} {a : α} {v : β} : update f a v a = v := update_self a v f
private lemma mR {n m : ℕ} (k : ℕ) (h : n ≤ m) : n * k ≤ m * k := Nat.mul_le_mul_right k h
private lemma mL {n m : ℕ} (k : ℕ) (h : n ≤ m) : k * n ≤ k * m := Nat.mul_le_mul_left k h
private lemma mM {a b c d : ℕ} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := Nat.mul_le_mul h1 h2
private lemma pR {n i j : ℕ} (hn : 0 < n) (h : i ≤ j) : n ^ i ≤ n ^ j := Nat.pow_le_pow_right hn h
private lemma pL {n m : ℕ} (h : n ≤ m) (k : ℕ) : n ^ k ≤ m ^ k := Nat.pow_le_pow_left h k
private lemma oP (k n : ℕ) (h : 0 < n) : 1 ≤ n ^ k := Nat.one_le_pow k n h
private lemma mLt {a b : ℕ} (h : a < b) : a % b = a := Nat.mod_eq_of_lt h
private lemma aR {n m : ℕ} (h : n ≤ m) (k : ℕ) : n + k ≤ m + k := Nat.add_le_add_right h k
open OMA.S_mo_104415
open OMA.R_mo_104415_R1_H2_R1
inductive Stmt where
 | nop
 | instr (i : Instr)
 | seq (a b : Stmt)
 | ifLT (l r : ℕ) (thn els : Stmt)
 | whileLT (l r : ℕ) (body : Stmt)
def Stmt.len : Stmt->ℕ
 | .nop => 0
 | .instr _ => 1
 | .seq a b => a.len+b.len
 | .ifLT _ _ thn els => 2+els.len+thn.len
 | .whileLT _ _ body => 3+body.len
def aU (base : ℕ) : Stmt->List Instr
 | .nop => []
 | .instr i => [i]
 | .seq a b => aU base a ++ aU (base+a.len) b
 | .ifLT l r thn els =>
  let elsBase:=base+1
  let thnBase:=base+2+els.len
  let endLabel:=thnBase+thn.len
  [.jumpLT l r thnBase] ++ aU elsBase els ++ [.jump endLabel] ++ aU thnBase thn
 | .whileLT l r body =>
  let bodyBase:=base+2
  let endLabel:=base+3+body.len
  [.jumpLT l r bodyBase,.jump endLabel] ++ aU bodyBase body ++ [.jump base]
lemma d1 (base : ℕ) (s : Stmt) : (aU base s).length=s.len:=by
 induction s generalizing base with
 | nop => rfl
 | instr _ => rfl
 | seq a b iha ihb => simp [aU,Stmt.len,iha,ihb]
 | ifLT l r thn els iht ihe =>
  simp only [aU,Stmt.len,List.length_append,List.length_cons,List.length_nil,iht,ihe]
  omega
 | whileLT l r body ihb =>
  simp only [aU,Stmt.len,List.length_append,List.length_cons,List.length_nil,ihb]
  omega
def bV (prog : List Instr) (base : ℕ) (code : List Instr) : Prop :=
 ∀ i (hi : i < code.length),prog[base+i]?=some code[i]
lemma fk (code suffix : List Instr) : bV (code ++ suffix) 0 code:=by
 intro i hi
 simp only [Nat.zero_add]
 rw [List.getElem?_append_left hi,List.getElem?_eq_getElem hi]
lemma cd {prog : List Instr} {base : ℕ} {c1 c2 : List Instr}
  (h : bV prog base (c1 ++ c2)) : bV prog base c1:=by
 intro i hi
 have hi' : i < (c1 ++ c2).length:=by simp;omega
 have h1:=h i hi'
 rw [List.getElem_append_left hi] at h1
 exact h1
lemma b9 {prog : List Instr} {base : ℕ} {c1 c2 : List Instr}
  (h : bV prog base (c1 ++ c2)) : bV prog (base+c1.length) c2:=by
 intro i hi
 have hi' : c1.length+i < (c1 ++ c2).length:=by simp;omega
 have h1:=h (c1.length+i) hi'
 rw [Nat.add_assoc]
 rw [List.getElem_append_right (Nat.le_add_right _ _)] at h1
 simpa using h1
lemma bD {prog : List Instr} {base : ℕ} {c : List Instr}
 (h : bV prog base c) {i : ℕ} (hi : i < c.length) :
 prog[base+i]?=some c[i]:=h i hi
structure State where
 reg : ℕ->ℕ
 mem : ℕ->ℕ
inductive Eval (M : ℕ) : Stmt->State->State->ℕ->Prop where
 | nop (st : State) : Eval M .nop st st 0
 | const (dst val : ℕ) (st : State) :
  Eval M (.instr (.const dst val)) st
   { st with reg:=update st.reg dst (val % M) } 1
 | binop (op : WordOp) (dst l r : ℕ) (st : State) :
  Eval M (.instr (.calc op dst l r)) st
   { st with reg:=update st.reg dst (wordOp M op (st.reg l) (st.reg r)) } 1
 | load (dst addr : ℕ) (st : State) :
  Eval M (.instr (.load dst addr)) st
   { st with reg:=update st.reg dst (st.mem (st.reg addr)) } 1
 | store (addr src : ℕ) (st : State) :
  Eval M (.instr (.store addr src)) st
   { st with mem:=update st.mem (st.reg addr) (st.reg src) } 1
 | seq {a b : Stmt} {st1 st2 st3 : State} {t1 t2 : ℕ} :
  Eval M a st1 st2 t1->Eval M b st2 st3 t2->Eval M (.seq a b) st1 st3 (t1+t2)
 | ifLT_true {l r : ℕ} {thn els : Stmt} {st1 st2 : State} {t : ℕ} :
  st1.reg l < st1.reg r->Eval M thn st1 st2 t →
  Eval M (.ifLT l r thn els) st1 st2 (1+t)
 | ifLT_false {l r : ℕ} {thn els : Stmt} {st1 st2 : State} {t : ℕ} :
  ¬ (st1.reg l < st1.reg r)->Eval M els st1 st2 t →
  Eval M (.ifLT l r thn els) st1 st2 (1+t+1)
 | whileLT_false {l r : ℕ} {body : Stmt} {st : State} :
  ¬ (st.reg l < st.reg r)->Eval M (.whileLT l r body) st st 2
 | whileLT_true {l r : ℕ} {body : Stmt} {st1 st2 st3 : State} {t1 t2 : ℕ} :
  st1.reg l < st1.reg r->Eval M body st1 st2 t1 →
  Eval M (.whileLT l r body) st2 st3 t2 →
  Eval M (.whileLT l r body) st1 st3 (1+t1+1+t2)
lemma fm {M : ℕ} {s : Stmt} {st1 st2 : State} {t : ℕ}
  (h : Eval M s st1 st2 t) :
  ∀ (prog : List Instr) (base : ℕ),bV prog base (aU base s) →
   (step prog M)^[t] ⟨base,st1.reg,st1.mem,false⟩ =
    ⟨base+s.len,st2.reg,st2.mem,false⟩:=by
 induction h with
 | nop st => intro prog base _;simp [Stmt.len]
 | const dst val st =>
   intro prog base hc
   have h0:=bD hc (i:=0) (by simp [aU])
   simp only [Nat.add_zero,aU,List.getElem_cons_zero] at h0
   simp [step,writeReg,h0,Stmt.len]
 | binop op dst l r st =>
   intro prog base hc
   have h0:=bD hc (i:=0) (by simp [aU])
   simp only [Nat.add_zero,aU,List.getElem_cons_zero] at h0
   simp [step,writeReg,h0,Stmt.len]
 | load dst addr st =>
   intro prog base hc
   have h0:=bD hc (i:=0) (by simp [aU])
   simp only [Nat.add_zero,aU,List.getElem_cons_zero] at h0
   simp [step,writeReg,h0,Stmt.len]
 | store addr src st =>
   intro prog base hc
   have h0:=bD hc (i:=0) (by simp [aU])
   simp only [Nat.add_zero,aU,List.getElem_cons_zero] at h0
   simp [step,h0,Stmt.len]
 | @seq a b st1 st2 st3 t1 t2 _ _ iha ihb =>
   intro prog base hc
   have hca : bV prog base (aU base a):=cd hc
   have hcb : bV prog (base+a.len) (aU (base+a.len) b):=by
    simpa [d1] using b9 hc
   rw [Nat.add_comm t1 t2,Function.iterate_add_apply,iha prog base hca,
    ihb prog (base+a.len) hcb,Stmt.len,Nat.add_assoc]
 | @ifLT_true l r thn els st1 st2 t hlt _ iht =>
   intro prog base hc
   have mY : prog[base]?=some (.jumpLT l r (base+2+els.len)):=by
    have h0:=bD hc (i:=0) (by simp [aU])
    simpa [aU] using h0
   have hct : bV prog (base+2+els.len) (aU (base+2+els.len) thn):=by
    have h1 : bV prog base (([.jumpLT l r (base+2+els.len)] ++
      aU (base+1) els ++ [.jump (base+2+els.len+thn.len)]) ++
      aU (base+2+els.len) thn):=by
     simpa [aU,List.append_assoc] using hc
    have h2:=b9 h1
    have hlen : ([Instr.jumpLT l r (base+2+els.len)] ++
      aU (base+1) els ++ [Instr.jump (base+2+els.len+thn.len)]).length =
      2+els.len:=by
     simp [d1];omega
    rw [hlen,← Nat.add_assoc] at h2
    exact h2
   have pD : step prog M ⟨base,st1.reg,st1.mem,false⟩ =
     ⟨base+2+els.len,st1.reg,st1.mem,false⟩:=by simp [step,mY,hlt]
   rw [Nat.add_comm 1 t,Function.iterate_add_apply,Function.iterate_one,pD,
    iht prog (base+2+els.len) hct]
   simp [Stmt.len,Nat.add_assoc]
 | @ifLT_false l r thn els st1 st2 t hge _ ihe =>
   intro prog base hc
   have mY : prog[base]?=some (.jumpLT l r (base+2+els.len)):=by
    have h0:=bD hc (i:=0) (by simp [aU])
    simpa [aU] using h0
   have hce : bV prog (base+1) (aU (base+1) els):=by
    have h1 : bV prog base ([.jumpLT l r (base+2+els.len)] ++
      (aU (base+1) els ++ ([.jump (base+2+els.len+thn.len)] ++
      aU (base+2+els.len) thn))):=by
     simpa [aU,List.append_assoc] using hc
    have h2:=b9 h1
    simp only [List.length_singleton] at h2
    exact cd h2
   have vs : prog[base+1+els.len]?=some (.jump (base+2+els.len+thn.len)):=by
    have h1 : bV prog base (([.jumpLT l r (base+2+els.len)] ++
      aU (base+1) els) ++ ([.jump (base+2+els.len+thn.len)] ++
      aU (base+2+els.len) thn)):=by
     simpa [aU,List.append_assoc] using hc
    have h2:=b9 h1
    have hlen : ([Instr.jumpLT l r (base+2+els.len)] ++ aU (base+1) els).length =
      1+els.len:=by simp [d1];omega
    rw [hlen,← Nat.add_assoc] at h2
    have h0:=bD h2 (i:=0) (by simp)
    simpa using h0
   have qY : step prog M ⟨base,st1.reg,st1.mem,false⟩ =
     ⟨base+1,st1.reg,st1.mem,false⟩:=by simp [step,mY,hge]
   have mB : step prog M ⟨base+1+els.len,st2.reg,st2.mem,false⟩ =
     ⟨base+2+els.len+thn.len,st2.reg,st2.mem,false⟩:=by simp [step,vs]
   calc (step prog M)^[1+t+1] ⟨base,st1.reg,st1.mem,false⟩
     = step prog M ((step prog M)^[t] (step prog M ⟨base,st1.reg,st1.mem,false⟩)):=by
         rw [Function.iterate_succ_apply',Nat.add_comm 1 t,Function.iterate_add_apply,
          Function.iterate_one]
    _ = step prog M ((step prog M)^[t] ⟨base+1,st1.reg,st1.mem,false⟩):=by rw [qY]
    _ = step prog M ⟨base+1+els.len,st2.reg,st2.mem,false⟩:=by rw [ihe prog _ hce]
    _ = ⟨base+2+els.len+thn.len,st2.reg,st2.mem,false⟩:=mB
    _ = ⟨base+(2+els.len+thn.len),st2.reg,st2.mem,false⟩:=by simp [Nat.add_assoc]
 | @whileLT_false l r body st hge =>
   intro prog base hc
   have h0:=bD hc (i:=0) (by simp [aU])
   have h1:=bD hc (i:=1) (by simp [aU])
   simp only [Nat.add_zero,aU,List.cons_append,List.getElem_cons_zero] at h0
   simp only [aU,List.cons_append,List.getElem_cons_succ,List.getElem_cons_zero] at h1
   have hs1 : step prog M ⟨base,st.reg,st.mem,false⟩ =
     ⟨base+1,st.reg,st.mem,false⟩:=by simp [step,h0,hge]
   have hs2 : step prog M ⟨base+1,st.reg,st.mem,false⟩ =
     ⟨base+(3+body.len),st.reg,st.mem,false⟩:=by simp [step,h1,Nat.add_assoc]
   change step prog M (step prog M ⟨base,st.reg,st.mem,false⟩)=_
   rw [hs1,hs2];rfl
 | @whileLT_true l r body st1 st2 st3 t1 t2 hlt _ _ ihb ihw =>
   intro prog base hc
   have h0:=bD hc (i:=0) (by simp [aU])
   simp only [Nat.add_zero,aU,List.cons_append,List.getElem_cons_zero] at h0
   have hcb : bV prog (base+2) (aU (base+2) body):=by
    have h1 : bV prog base ([.jumpLT l r (base+2),.jump (base+3+body.len)] ++
      (aU (base+2) body ++ [.jump base])):=by
     simpa [aU,List.append_assoc] using hc
    exact cd (by simpa using b9 h1)
   have qu : prog[base+2+body.len]?=some (.jump base):=by
    have h1 : bV prog base (([.jumpLT l r (base+2),.jump (base+3+body.len)] ++
      aU (base+2) body) ++ [.jump base]):=by
     simpa [aU,List.append_assoc] using hc
    have h2:=b9 h1
    have hlen : ([Instr.jumpLT l r (base+2),Instr.jump (base+3+body.len)] ++
      aU (base+2) body).length=2+body.len:=by simp [d1];omega
    rw [hlen,← Nat.add_assoc] at h2
    have hb:=bD h2 (i:=0) (by simp)
    simpa using hb
   have qY : step prog M ⟨base,st1.reg,st1.mem,false⟩ =
     ⟨base+2,st1.reg,st1.mem,false⟩:=by simp [step,h0,hlt]
   have mB : step prog M ⟨base+2+body.len,st2.reg,st2.mem,false⟩ =
     ⟨base,st2.reg,st2.mem,false⟩:=by simp [step,qu]
   calc (step prog M)^[1+t1+1+t2] ⟨base,st1.reg,st1.mem,false⟩
     = (step prog M)^[t2] (step prog M ((step prog M)^[t1]
       (step prog M ⟨base,st1.reg,st1.mem,false⟩))):=by
         rw [Nat.add_comm (1+t1+1) t2,Function.iterate_add_apply,
          Function.iterate_succ_apply',Nat.add_comm 1 t1,Function.iterate_add_apply,
          Function.iterate_one]
    _ = (step prog M)^[t2] (step prog M ((step prog M)^[t1] ⟨base+2,st1.reg,st1.mem,false⟩)):=by
         rw [qY]
    _ = (step prog M)^[t2] (step prog M ⟨base+2+body.len,st2.reg,st2.mem,false⟩):=by
         rw [ihb prog _ hcb]
    _ = (step prog M)^[t2] ⟨base,st2.reg,st2.mem,false⟩:=by rw [mB]
    _ = ⟨base+(3+body.len),st3.reg,st3.mem,false⟩:=ihw prog base hc
def ag : List Stmt->Stmt
 | [] => .nop
 | [s] => s
 | s :: rest => .seq s (ag rest)
def aC (dst val : ℕ) : Stmt:=.instr (.const dst val)
def bN (dst l r : ℕ) : Stmt:=.instr (.calc .add dst l r)
def fu (dst l r : ℕ) : Stmt:=.instr (.calc .mul dst l r)
def fy (dst l r : ℕ) : Stmt:=.instr (.calc .div dst l r)
def fx (dst l r : ℕ) : Stmt:=.instr (.calc .rem dst l r)
def fr (dst addr : ℕ) : Stmt:=.instr (.load dst addr)
def fv (addr src : ℕ) : Stmt:=.instr (.store addr src)
def cn (idx stop rOne : ℕ) (body : Stmt) : Stmt :=
 .whileLT idx stop (.seq body (bN idx idx rOne))
lemma bH {M idx stop rOne : ℕ} {body : Stmt}
  (Inv : ℕ->State->Prop) (bound : ℕ->ℕ)
  (nA : idx≠stop) (qb : idx≠rOne)
  (a2d : ∀ {i st},Inv i st->st.reg idx=i->st.reg rOne=1 →
   i < st.reg stop->st.reg stop < M →
   ∃ st' t,Eval M body st st' t∧t ≤ bound i ∧
    st'.reg idx=i∧st'.reg stop=st.reg stop∧st'.reg rOne=1 ∧
    Inv (i+1) { st' with reg:=update st'.reg idx (i+1) }) :
  ∀ {lo hi : ℕ} {st : State},
   lo ≤ hi->hi < M->st.reg idx=lo->st.reg stop=hi->st.reg rOne=1 →
   Inv lo st →
   ∃ st' t,Eval M (cn idx stop rOne body) st st' t ∧
    t ≤ 2+∑ i ∈ Finset.Ico lo hi,(bound i+3) ∧
    st'.reg idx=hi∧st'.reg stop=hi∧st'.reg rOne=1∧Inv hi st':=by
 intro lo hi
 suffices ∀ d (lo : ℕ) (st : State),
   lo+d=hi->hi < M->st.reg idx=lo->st.reg stop=hi->st.reg rOne=1 →
   Inv lo st →
   ∃ st' t,Eval M (cn idx stop rOne body) st st' t ∧
    t ≤ 2+∑ i ∈ Finset.Ico lo hi,(bound i+3) ∧
    st'.reg idx=hi∧st'.reg stop=hi∧st'.reg rOne=1∧Inv hi st' by
  intro st hle hhi hidx ke hone hinv
  exact this (hi - lo) lo st (by omega) hhi hidx ke hone hinv
 intro d
 induction d with
 | zero =>
   intro lo st heq hhi hidx ke hone hinv
   subst heq
   refine ⟨st,2,Eval.whileLT_false (by rw [hidx,ke];omega),by simp,
    hidx,ke,hone,hinv⟩
 | succ d ih =>
   intro lo st heq hhi hidx ke hone hinv
   have hlt : lo < st.reg stop:=by rw [ke];omega
   obtain ⟨st1,t1,hb,ht1,a2v,zN,xb,a1U⟩ :=
    a2d hinv hidx hone hlt (by rw [ke];exact hhi)
   have hmod : (lo+1) % M=lo+1:=mLt (by omega)
   have hinc : Eval M (bN idx idx rOne) st1
     { st1 with reg:=update st1.reg idx (lo+1) } 1:=by
    have h:=Eval.binop (M:=M) .add idx idx rOne st1
    simp only [wordOp,a2v,xb,hmod] at h
    exact h
   set st2 : State:={ st1 with reg:=update st1.reg idx (lo+1) }
   have a1J : st2.reg idx=lo+1:=by simp [st2]
   have zc : st2.reg stop=hi:=by
    simp [st2,uN (Ne.symm nA),zN,ke]
   have a1n : st2.reg rOne=1:=by
    simp [st2,uN (Ne.symm qb),xb]
   obtain ⟨st3,t2,hw,ht2,a0z,yz,a2q,a27⟩ :=
    ih (lo+1) st2 (by omega) hhi a1J zc a1n a1U
   have hsum : ∑ i ∈ Finset.Ico lo hi,(bound i+3) =
     (bound lo+3)+∑ i ∈ Finset.Ico (lo+1) hi,(bound i+3):=by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
   refine ⟨st3,1+(t1+1)+1+t2,
    Eval.whileLT_true (by rw [hidx,ke];omega) (Eval.seq hb hinc) hw,?_,
    a0z,yz,a2q,a27⟩
   omega
abbrev dj : ℕ:=0
abbrev R_ZERO : ℕ:=1
abbrev R_ONE : ℕ:=2
abbrev R_TWO : ℕ:=3
abbrev R_THREE : ℕ:=4
abbrev R_B : ℕ:=5
abbrev R_N : ℕ:=6
abbrev cF : ℕ:=7
abbrev fw : ℕ:=8
abbrev fp : ℕ:=9
abbrev az : ℕ:=10
abbrev bu : ℕ:=100
inductive Expr where
 | lit (v : ℕ)
 | reg (r : ℕ)
 | op (o : WordOp) (l r : Expr)
 | mem (addr : Expr)
def ad (v : ℕ) : Expr:=.lit v
def a0 (r : ℕ) : Expr:=.reg r
def aa (l r : Expr) : Expr:=.op .add l r
def ff (l r : Expr) : Expr:=.op .sub l r
def aw (l r : Expr) : Expr:=.op .mul l r
def f1 (l r : Expr) : Expr:=.op .div l r
def ft (l r : Expr) : Expr:=.op .rem l r
def b8 (a : Expr) : Expr:=.mem a
def Expr.eval (st : State) : Expr->ℕ
 | .lit v => v
 | .reg r => st.reg r
 | .op .add l r => l.eval st+r.eval st
 | .op .sub l r => l.eval st - r.eval st
 | .op .mul l r => l.eval st*r.eval st
 | .op .div l r => l.eval st / r.eval st
 | .op .rem l r => l.eval st % r.eval st
 | .mem a => st.mem (a.eval st)
def Expr.safe (M : ℕ) (st : State) : Expr->Prop
 | .lit v => v < M
 | .reg r => st.reg r < M
 | .op .add l r => l.safe M st∧r.safe M st∧l.eval st+r.eval st < M
 | .op .sub l r => l.safe M st∧r.safe M st∧r.eval st ≤ l.eval st∧l.eval st < M
 | .op .mul l r => l.safe M st∧r.safe M st∧l.eval st*r.eval st < M
 | .op .div l r => l.safe M st∧r.safe M st
 | .op .rem l r => l.safe M st∧r.safe M st
 | .mem a => a.safe M st
def Expr.usesLt (bound : ℕ) : Expr->Bool
 | .lit _ => true
 | .reg r => decide (r < bound)
 | .op _ l r => l.usesLt bound && r.usesLt bound
 | .mem a => a.usesLt bound
def Expr.cost : Expr->ℕ
 | .lit _ => 1
 | .reg _ => 1
 | .op _ l r => l.cost+r.cost+1
 | .mem a => a.cost+1
def d7 (dst : ℕ) : Expr->Stmt
 | .lit v => aC dst v
 | .reg r => bN dst r R_ZERO
 | .op o l r => ag [d7 dst l,d7 (dst+1) r,.instr (.calc o dst dst (dst+1))]
 | .mem a => ag [d7 dst a,fr dst dst]
lemma Expr.usesLt_mono {e : Expr} {b1 b2 : ℕ} (h : b1 ≤ b2) (hu : e.usesLt b1=true) :
  e.usesLt b2=true:=by
 induction e with
 | lit _ => rfl
 | reg r => simp only [usesLt,decide_eq_true_eq] at hu ⊢;omega
 | op _ l r ihl ihr =>
   simp only [usesLt,Bool.and_eq_true] at hu ⊢
   exact ⟨ihl hu.1,ihr hu.2⟩
 | mem a iha => exact iha hu
lemma Expr.eval_congr {e : Expr} {s1 s2 : State} {b : ℕ}
  (hu : e.usesLt b=true) (hreg : ∀ r < b,s1.reg r=s2.reg r) (hmem : s1.mem=s2.mem) :
  e.eval s1=e.eval s2:=by
 induction e with
 | lit _ => rfl
 | reg r =>
   simp only [usesLt,decide_eq_true_eq] at hu
   exact hreg r hu
 | op o l r ihl ihr =>
   simp only [usesLt,Bool.and_eq_true] at hu
   cases o <;> simp only [Expr.eval,ihl hu.1,ihr hu.2]
 | mem a iha =>
   simp only [Expr.eval,iha hu,hmem]
lemma Expr.safe_congr {M : ℕ} {e : Expr} {s1 s2 : State} {b : ℕ}
  (hu : e.usesLt b=true) (hreg : ∀ r < b,s1.reg r=s2.reg r) (hmem : s1.mem=s2.mem)
  (hs : e.safe M s1) : e.safe M s2:=by
 induction e with
 | lit _ => exact hs
 | reg r =>
   simp only [usesLt,decide_eq_true_eq] at hu
   simp only [Expr.safe] at hs ⊢
   rwa [← hreg r hu]
 | op o l r ihl ihr =>
   simp only [usesLt,Bool.and_eq_true] at hu
   have hel:=Expr.eval_congr hu.1 hreg hmem
   have her:=Expr.eval_congr hu.2 hreg hmem
   cases o with
   | add => exact ⟨ihl hu.1 hs.1,ihr hu.2 hs.2.1,by rw [← hel,← her];exact hs.2.2⟩
   | sub => exact ⟨ihl hu.1 hs.1,ihr hu.2 hs.2.1,by rw [← hel,← her];exact hs.2.2.1,by rw [← hel];exact hs.2.2.2⟩
   | mul => exact ⟨ihl hu.1 hs.1,ihr hu.2 hs.2.1,by rw [← hel,← her];exact hs.2.2⟩
   | div => exact ⟨ihl hu.1 hs.1,ihr hu.2 hs.2⟩
   | rem => exact ⟨ihl hu.1 hs.1,ihr hu.2 hs.2⟩
 | mem a iha => exact iha hu hs
lemma dx {M : ℕ} :
  ∀ {e : Expr} {dst : ℕ} {st : State},
   R_ZERO < dst->e.usesLt dst=true->st.reg R_ZERO=0->e.safe M st →
   ∃ st',Eval M (d7 dst e) st st' e.cost ∧
    st'.mem=st.mem ∧
    st'.reg dst=e.eval st ∧
    (∀ r < dst,st'.reg r=st.reg r):=by
 intro e
 induction e with
 | lit v =>
   intro dst st _ _ _ hs
   refine ⟨{ st with reg:=update st.reg dst (v % M) },
    Eval.const dst v st,rfl,?_,fun r hr => by simp [uN (show r≠dst by omega)]⟩
   simp only [uS,Expr.eval]
   exact mLt hs
 | reg r0 =>
   intro dst st _ _ hz hs
   refine ⟨{ st with reg:=update st.reg dst (wordOp M .add (st.reg r0) (st.reg R_ZERO)) },
    Eval.binop .add dst r0 R_ZERO st,rfl,?_,
    fun r hr => by simp [uN (show r≠dst by omega)]⟩
   simp only [uS,wordOp,hz,Nat.add_zero,Expr.eval]
   exact mLt hs
 | op o l r ihl ihr =>
   intro dst st hzd hu hz hs
   simp only [Expr.usesLt,Bool.and_eq_true] at hu
   have hsl : l.safe M st:=by cases o <;> exact hs.1
   have hsr : r.safe M st:=by
    cases o with
    | add => exact hs.2.1
    | sub => exact hs.2.1
    | mul => exact hs.2.1
    | div => exact hs.2
    | rem => exact hs.2
   obtain ⟨s1,h1,hm1,hd1,hr1⟩:=ihl hzd hu.1 hz hsl
   have hsr1 : r.safe M s1:=Expr.safe_congr hu.2 (fun q hq => (hr1 q hq).symm) hm1.symm hsr
   have her1 : r.eval s1=r.eval st:=Expr.eval_congr hu.2 (fun q hq => hr1 q hq) hm1
   obtain ⟨s2,h2,hm2,hd2,hr2⟩ :=
    ihr (dst:=dst+1) (by omega) (Expr.usesLt_mono (by omega) hu.2) (by rw [hr1 R_ZERO hzd,hz]) hsr1
   have h3:=Eval.binop (M:=M) o dst dst (dst+1) s2
   set s3 : State:={ s2 with reg:=update s2.reg dst (wordOp M o (s2.reg dst) (s2.reg (dst+1))) }
   have k9 : s2.reg dst=l.eval st:=by rw [hr2 dst (by omega),hd1]
   have mD : s2.reg (dst+1)=r.eval st:=by rw [hd2,her1]
   have wK : s3.reg dst=(Expr.op o l r).eval st:=by
    cases o with
    | add =>
      simp only [s3,uS,k9,mD,wordOp,Expr.eval]
      exact mLt hs.2.2
    | sub =>
      simp only [s3,uS,k9,mD,wordOp,Expr.eval]
      have hle:=hs.2.2.1
      have hlt:=hs.2.2.2
      have hsub : l.eval st+M - r.eval st=(l.eval st - r.eval st)+M:=by omega
      rw [hsub,Nat.add_mod_right,mLt (by omega)]
    | mul =>
      simp only [s3,uS,k9,mD,wordOp,Expr.eval]
      exact mLt hs.2.2
    | div => simp only [s3,uS,k9,mD,wordOp,Expr.eval]
    | rem => simp only [s3,uS,k9,mD,wordOp,Expr.eval]
   have a0O : l.cost+(r.cost+1)=(Expr.op o l r).cost:=by simp [Expr.cost];omega
   refine ⟨s3,by rw [← a0O];exact Eval.seq h1 (Eval.seq h2 h3),
    by simp [s3,hm2,hm1],wK,fun q hq => by
     simp only [s3,uN (show q≠dst by omega)]
     rw [hr2 q (by omega),hr1 q hq]⟩
 | mem a iha =>
   intro dst st hzd hu hz hs
   obtain ⟨s1,h1,hm1,hd1,hr1⟩:=iha hzd hu hz hs
   have h2:=Eval.load (M:=M) dst dst s1
   set s2 : State:={ s1 with reg:=update s1.reg dst (s1.mem (s1.reg dst)) }
   refine ⟨s2,Eval.seq h1 h2,by simp [s2,hm1],
    by simp [s2,hd1,hm1,Expr.eval],
    fun q hq => by simp [s2,uN (show q≠dst by omega),hr1 q hq]⟩
def ab (dst : ℕ) (e : Expr) : Stmt :=
 ag [d7 bu e,bN dst bu R_ZERO]
lemma bv {M dst : ℕ} {e : Expr} {st : State}
  (_hdst : dst < 100) (hu : e.usesLt 100=true)
  (hz : st.reg R_ZERO=0) (hs : e.safe M st) (a0K : e.eval st < M) :
  ∃ st',Eval M (ab dst e) st st' (e.cost+1) ∧
   st'.mem=st.mem ∧
   st'.reg dst=e.eval st ∧
   (∀ r < 100,r≠dst->st'.reg r=st.reg r):=by
 obtain ⟨s1,h1,hm1,hd1,hr1⟩:=dx Z hu hz hs
 have h2:=Eval.binop (M:=M) .add dst bu R_ZERO s1
 set s2 : State:={ s1 with reg:=update s1.reg dst (wordOp M .add (s1.reg bu) (s1.reg R_ZERO)) }
 have hz1 : s1.reg R_ZERO=0:=by rw [hr1 R_ZERO Z,hz]
 refine ⟨s2,Eval.seq h1 h2,by simp [s2,hm1],?_,fun r hr hne => by
  simp [s2,uN hne,hr1 r hr]⟩
 simp only [s2,uS,wordOp,hd1,hz1,Nat.add_zero]
 exact mLt a0K
def aO (addr val : Expr) : Stmt :=
 ag [d7 bu addr,d7 (bu+1) val,
  fv bu (bu+1)]
lemma bx {M : ℕ} {addr val : Expr} {st : State}
  (hua : addr.usesLt 100=true) (huv : val.usesLt 100=true)
  (hz : st.reg R_ZERO=0) (hsa : addr.safe M st) (hsv : val.safe M st) :
  ∃ st',Eval M (aO addr val) st st' (addr.cost+val.cost+1) ∧
   st'.mem=update st.mem (addr.eval st) (val.eval st) ∧
   (∀ r < 100,st'.reg r=st.reg r):=by
 obtain ⟨s1,h1,hm1,hd1,hr1⟩:=dx Z hua hz hsa
 have hsv1 : val.safe M s1:=Expr.safe_congr huv (fun q hq => (hr1 q hq).symm) hm1.symm hsv
 have hev1 : val.eval s1=val.eval st:=Expr.eval_congr huv (fun q hq => hr1 q hq) hm1
 obtain ⟨s2,h2,hm2,hd2,hr2⟩ :=
  dx (dst:=bu+1) Z (Expr.usesLt_mono Z huv) (by rw [hr1 R_ZERO Z,hz]) hsv1
 have h3:=Eval.store (M:=M) bu (bu+1) s2
 have a0D : s2.reg bu=addr.eval st:=by rw [hr2 bu (by omega),hd1]
 have a15 : s2.reg (bu+1)=val.eval st:=by rw [hd2,hev1]
 refine ⟨{ s2 with mem:=update s2.mem (s2.reg bu) (s2.reg (bu+1)) },
  by rw [Nat.add_assoc];exact Eval.seq h1 (Eval.seq h2 h3),
  by simp [a0D,a15,hm2,hm1],
  fun r hr => by
   have a2x : r < bu+1:=by dsimp only [bu];omega
   simp [hr2 r a2x,hr1 r hr]⟩
lemma f4 {ι : Type*} (s : Finset ι) (k : ι->ℕ) (K : ℕ)
  (hsum : ∑ i ∈ s,3 ^ k i ≤ 3 ^ K) :
  ∑ i ∈ s,5 ^ k i ≤ 5 ^ K:=by
 have rU : ∀ i ∈ s,k i ≤ K:=by
  intro i hi
  have h1 : 3 ^ k i ≤ 3 ^ K :=
   le_trans (Finset.single_le_sum (f:=fun j => 3 ^ k j) (fun _ _ => Nat.zero_le _) hi) hsum
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 3)).mp h1
 have hmul : (∑ i ∈ s,5 ^ k i)*3 ^ K ≤ 5 ^ K*3 ^ K:=by
  rw [Finset.sum_mul]
  calc ∑ i ∈ s,5 ^ k i*3 ^ K
    ≤ ∑ i ∈ s,3 ^ k i*5 ^ K:=by
        apply Finset.sum_le_sum
        intro i hi
        have hle:=rU i hi
        calc 5 ^ k i*3 ^ K
          = 5 ^ k i*(3 ^ k i*3 ^ (K - k i)):=by rw [← pow_add,Nat.add_sub_of_le hle]
         _ ≤ 5 ^ k i*(3 ^ k i*5 ^ (K - k i)) :=
              mL _ (mL _ (pL (by omega) _))
         _ = 3 ^ k i*(5 ^ k i*5 ^ (K - k i)):=by ring
         _ = 3 ^ k i*5 ^ K:=by rw [← pow_add,Nat.add_sub_of_le hle]
   _ = (∑ i ∈ s,3 ^ k i)*5 ^ K:=by rw [Finset.sum_mul]
   _ ≤ 3 ^ K*5 ^ K:=mR _ hsum
   _ = 5 ^ K*3 ^ K:=mul_comm _ _
 exact Nat.le_of_mul_le_mul_right hmul (Nat.pos_of_ne_zero (by positivity))
lemma dD (k : ℕ) : (5 ^ k) ^ 100 ≤ (3 ^ k) ^ 147:=by
 calc (5 ^ k) ^ 100=(5 ^ 100) ^ k:=by rw [← pow_mul,mul_comm k 100,pow_mul]
  _ ≤ (3 ^ 147) ^ k:=pL (by norm_num : 5 ^ 100 ≤ 3 ^ 147) k
  _ = (3 ^ k) ^ 147:=by rw [← pow_mul,mul_comm 147 k,pow_mul]
def aS (B : ℕ) (mem : ℕ->ℕ) (base len : ℕ) : ℕ :=
 ∑ i ∈ Finset.range len,mem (base+i)*B ^ i
def aN (B : ℕ) (mem : ℕ->ℕ) (base len : ℕ) : Prop :=
 ∀ i < len,mem (base+i) < B
lemma eG {B : ℕ} {m1 m2 : ℕ->ℕ} {b1 b2 len : ℕ}
  (h : ∀ i < len,m1 (b1+i)=m2 (b2+i)) :
  aS B m1 b1 len=aS B m2 b2 len:=by
 unfold aS
 apply Finset.sum_congr rfl
 intro i hi
 rw [h i (Finset.mem_range.mp hi)]
lemma aZ {B : ℕ} {m1 m2 : ℕ->ℕ} {base len : ℕ}
  (h : ∀ i < len,m1 (base+i)=m2 (base+i)) :
  aS B m1 base len=aS B m2 base len :=
 eG h
def aF (g : ℕ) : ℕ->ℕ
 | 0 => 0
 | n+1 =>
  let d:=Nat.gcd (n+1) g
  if d ≤ 1 then n+1 else aF g ((n+1) / d)
termination_by a => a
decreasing_by
 have jK : 1 < Nat.gcd (n+1) g:=by omega
 exact Nat.div_lt_self (Nat.succ_pos n) jK
lemma bX (a g : ℕ) : aF g a ∣ a:=by
 induction a using Nat.strong_induction_on with
 | h a ih =>
  cases a with
  | zero => simp [aF]
  | succ m =>
   unfold aF
   dsimp only
   split_ifs with h
   . exact dvd_refl _
   .
    have jK : 1 < Nat.gcd (m+1) g:=by omega
    have hlt : (m+1) / Nat.gcd (m+1) g < m+1:=Nat.div_lt_self (by omega) jK
    exact dvd_trans (ih _ hlt) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
lemma e3 {a g : ℕ} (ha : 0 < a) : (aF g a).Coprime g:=by
 induction a using Nat.strong_induction_on with
 | h a ih =>
  cases a with
  | zero => omega
  | succ m =>
   unfold aF
   dsimp only
   split_ifs with h
   .
    rw [Nat.coprime_iff_gcd_eq_one]
    have hpos : 0 < Nat.gcd (m+1) g:=Nat.gcd_pos_of_pos_left g (by omega)
    omega
   .
    have jK : 1 < Nat.gcd (m+1) g:=by omega
    have hlt : (m+1) / Nat.gcd (m+1) g < m+1:=Nat.div_lt_self (by omega) jK
    have hpos : 0 < (m+1) / Nat.gcd (m+1) g :=
     Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) (by omega)
    exact ih _ hlt hpos
lemma cG {a g p : ℕ} (hp : p.Prime) (hpa : p ∣ a) (hpg : ¬ p ∣ g) :
  p ∣ aF g a:=by
 induction a using Nat.strong_induction_on with
 | h a ih =>
  cases a with
  | zero => simp [aF]
  | succ m =>
   unfold aF
   dsimp only
   split_ifs with h
   . exact hpa
   .
    have jK : 1 < Nat.gcd (m+1) g:=by omega
    have hlt : (m+1) / Nat.gcd (m+1) g < m+1:=Nat.div_lt_self (by omega) jK
    have hcop : p.Coprime (Nat.gcd (m+1) g) :=
     hp.coprime_iff_not_dvd.mpr (fun hd => hpg (dvd_trans hd (Nat.gcd_dvd_right _ _)))
    have hmul : Nat.gcd (m+1) g*((m+1) / Nat.gcd (m+1) g)=m+1 :=
     Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    rw [← hmul] at hpa
    exact ih _ hlt (hcop.dvd_of_dvd_mul_left hpa)
lemma eN {a g : ℕ} (ha : 0 < a) : 0 < aF g a:=by
 have hd:=bX a g
 exact Nat.pos_of_dvd_of_pos hd ha
def aJ (G : List ℕ) : Prop :=
 G.Nodup∧(∀ g ∈ G,2 ≤ g)∧(∀ g1 ∈ G,∀ g2 ∈ G,g1≠g2->g1.Coprime g2)
def e5 (G S : List ℕ) : Prop :=
 (∀ x ∈ S,∀ p : ℕ,p.Prime->p ∣ x->∃ g ∈ G,p ∣ g) ∧
 (∀ x ∈ S,∀ g ∈ G,¬ g.Coprime x->g ∣ x)
lemma e5.trans {G1 G2 S : List ℕ} (h1 : e5 G1 G2) (h2 : e5 G2 S) :
  e5 G1 S:=by
 refine ⟨fun x hx p hp hpx => ?_,fun x hx g hg hnc => ?_⟩
 .
  obtain ⟨g2,hg2,hpg2⟩:=h2.1 x hx p hp hpx
  exact h1.1 g2 hg2 p hp hpg2
 .
  have hne1 : Nat.gcd g x≠1:=fun h => hnc (Nat.coprime_iff_gcd_eq_one.mpr h)
  obtain ⟨p,hp,hpd⟩:=Nat.exists_prime_and_dvd hne1
  have hpg : p ∣ g:=dvd_trans hpd (Nat.gcd_dvd_left _ _)
  have hpx : p ∣ x:=dvd_trans hpd (Nat.gcd_dvd_right _ _)
  obtain ⟨g2,hg2,hpg2⟩:=h2.1 x hx p hp hpx
  have hnc1 : ¬ g.Coprime g2:=fun hc =>
   hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpg hpg2)
  have hnc2 : ¬ g2.Coprime x:=fun hc =>
   hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpg2 hpx)
  exact dvd_trans (h1.2 g2 hg2 g hg hnc1) (h2.2 x hx g2 hg2 hnc2)
def b7 (A B : List ℕ) : List ℕ :=
 let aOnly:=(A.map (fun a => aF B.prod a)).filter (fun x => 1 < x)
 let bOnly:=(B.map (fun b => aF A.prod b)).filter (fun x => 1 < x)
 let shared:=B.flatMap (fun b => (A.map (fun a => Nat.gcd a b)).filter (fun g => 1 < g))
 aOnly ++ bOnly ++ shared
lemma bU {L : List ℕ} {x : ℕ}
  (hnd : L.Nodup) (hcop : ∀ a ∈ L,∀ b ∈ L,a≠b->a.Coprime b)
  (hdvd : ∀ a ∈ L,a ∣ x) : L.prod ∣ x:=by
 induction L with
 | nil => simp
 | cons a tl ih =>
  rw [List.nodup_cons] at hnd
  rw [List.prod_cons]
  have htl : tl.prod ∣ x:=ih hnd.2
   (fun u hu v hv hne => hcop u (by simp [hu]) v (by simp [hv]) hne)
   (fun u hu => hdvd u (by simp [hu]))
  have hca : a.Coprime tl.prod:=by
   refine Nat.coprime_list_prod_right_iff.mpr (fun b hb => ?_)
   exact hcop a (by simp) b (by simp [hb]) (fun heq => hnd.1 (heq ▸ hb))
  exact hca.mul_dvd_of_dvd_of_dvd (hdvd a (by simp)) htl
lemma cf {L : List ℕ}
  (hge : ∀ x ∈ L,2 ≤ x)
  (hpair : L.Pairwise (fun x y => x.Coprime y)) :
  aJ L:=by
 refine ⟨?_,hge,?_⟩
 .
  exact hpair.imp_of_mem (fun {a b} ha _ hcop heq => by
   subst heq
   have h2:=hge a ha
   have:=hcop.gcd_eq_one
   rw [Nat.gcd_self] at this
   omega)
 .
  intro g1 hg1 g2 hg2 hne
  rcases (List.pairwise_iff_getElem.mp hpair) with hp
  obtain ⟨i,hi,rfl⟩:=List.getElem_of_mem hg1
  obtain ⟨j,hj,rfl⟩:=List.getElem_of_mem hg2
  rcases lt_trichotomy i j with hlt | rfl | hgt
  . exact hp i j hi hj hlt
  . exact absurd rfl hne
  . exact (hp j i hj hi hgt).symm
lemma et {A B : List ℕ} (hA : aJ A) (hB : aJ B) :
  aJ (b7 A B) ∧
  e5 (b7 A B) (A ++ B) ∧
  (b7 A B).prod ∣ A.prod*B.prod:=by
 set aOnly:=(A.map (fun a => aF B.prod a)).filter (fun x => 1 < x)
 set bOnly:=(B.map (fun b => aF A.prod b)).filter (fun x => 1 < x)
 set shared:=B.flatMap (fun b => (A.map (fun a => Nat.gcd a b)).filter (fun g => 1 < g))
 have gB : ∀ a ∈ A,0 < a:=fun a ha => by have:=hA.2.1 a ha;omega
 have ja : ∀ b ∈ B,0 < b:=fun b hb => by have:=hB.2.1 b hb;omega
 have hA_pw : A.Pairwise (fun x y => x.Coprime y):=by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hlt
  exact hA.2.2 A[i] (List.getElem_mem hi) A[j] (List.getElem_mem hj)
   (fun h => by
    have hinj : (⟨i,hi⟩ : Fin A.length)=⟨j,hj⟩ :=
     List.nodup_iff_injective_getElem.mp hA.1 h
    have:=congrArg Fin.val hinj;dsimp only at this;omega)
 have hB_pw : B.Pairwise (fun x y => x.Coprime y):=by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hlt
  exact hB.2.2 B[i] (List.getElem_mem hi) B[j] (List.getElem_mem hj)
   (fun h => by
    have hinj : (⟨i,hi⟩ : Fin B.length)=⟨j,hj⟩ :=
     List.nodup_iff_injective_getElem.mp hB.1 h
    have:=congrArg Fin.val hinj;dsimp only at this;omega)
 have a2b : ∀ x ∈ aOnly,2 ≤ x:=by
  intro x hx;simp only [aOnly,List.mem_filter,decide_eq_true_eq] at hx;omega
 have a2e : ∀ x ∈ bOnly,2 ≤ x:=by
  intro x hx;simp only [bOnly,List.mem_filter,decide_eq_true_eq] at hx;omega
 have a26 : ∀ x ∈ shared,2 ≤ x:=by
  intro x hx;simp only [shared,List.mem_flatMap,List.mem_filter,decide_eq_true_eq] at hx
  rcases hx with ⟨_,_,_,h⟩;omega
 have mm : ∀ x ∈ aOnly,x.Coprime B.prod:=by
  intro x hx
  simp only [aOnly,List.mem_filter,List.mem_map] at hx
  rcases hx.1 with ⟨a,ha,rfl⟩
  exact e3 (gB a ha)
 have pP : ∀ x ∈ bOnly,x.Coprime A.prod:=by
  intro x hx
  simp only [bOnly,List.mem_filter,List.mem_map] at hx
  rcases hx.1 with ⟨b,hb,rfl⟩
  exact e3 (ja b hb)
 have qa : ∀ x ∈ aOnly,∃ a ∈ A,x ∣ a:=by
  intro x hx
  simp only [aOnly,List.mem_filter,List.mem_map] at hx
  rcases hx.1 with ⟨a,ha,rfl⟩
  exact ⟨a,ha,bX a B.prod⟩
 have mP : ∀ x ∈ bOnly,∃ b ∈ B,x ∣ b:=by
  intro x hx
  simp only [bOnly,List.mem_filter,List.mem_map] at hx
  rcases hx.1 with ⟨b,hb,rfl⟩
  exact ⟨b,hb,bX b A.prod⟩
 have p7 : ∀ x ∈ shared,∃ a ∈ A,∃ b ∈ B,x=Nat.gcd a b:=by
  intro x hx
  simp only [shared,List.mem_flatMap,List.mem_filter,List.mem_map] at hx
  rcases hx with ⟨b,hb,⟨a,ha,rfl⟩,_⟩
  exact ⟨a,ha,b,hb,rfl⟩
 have a24 : aOnly.Pairwise Nat.Coprime:=by
  apply List.Pairwise.filter
  rw [List.pairwise_map]
  exact hA_pw.imp (fun {x y} hc => (hc.coprime_dvd_left (bX x _)).coprime_dvd_right (bX y _))
 have a1g : bOnly.Pairwise Nat.Coprime:=by
  apply List.Pairwise.filter
  rw [List.pairwise_map]
  exact hB_pw.imp (fun {x y} hc => (hc.coprime_dvd_left (bX x _)).coprime_dvd_right (bX y _))
 have a1F : shared.Pairwise Nat.Coprime:=by
  unfold shared
  rw [List.pairwise_flatMap]
  refine ⟨fun b _ => ?_,?_⟩
  .
   apply List.Pairwise.filter
   rw [List.pairwise_map]
   exact hA_pw.imp (fun {a1 a2} hc =>
    (hc.coprime_dvd_left (Nat.gcd_dvd_left a1 b)).coprime_dvd_right (Nat.gcd_dvd_left a2 b))
  .
   exact hB_pw.imp (fun {b1 b2} hcb x hx y hy => by
    simp only [List.mem_filter,List.mem_map] at hx hy
    rcases hx.1 with ⟨a1,_,rfl⟩
    rcases hy.1 with ⟨a2,_,rfl⟩
    exact (hcb.coprime_dvd_left (Nat.gcd_dvd_right a1 b1)).coprime_dvd_right (Nat.gcd_dvd_right a2 b2))
 have w8 : (aOnly ++ bOnly ++ shared).Pairwise Nat.Coprime:=by
  rw [List.pairwise_append,List.pairwise_append]
  refine ⟨⟨a24,a1g,?_⟩,a1F,?_⟩
  .
   intro x hx y hy
   obtain ⟨b,hb,hyb⟩:=mP y hy
   exact (mm x hx).coprime_dvd_right (dvd_trans hyb (List.dvd_prod hb))
  .
   intro x hx y hy
   obtain ⟨a,ha,b,hb,rfl⟩:=p7 y hy
   rcases List.mem_append.mp hx with hxa | hxb
   . exact (mm x hxa).coprime_dvd_right (dvd_trans (Nat.gcd_dvd_right a b) (List.dvd_prod hb))
   . exact (pP x hxb).coprime_dvd_right (dvd_trans (Nat.gcd_dvd_left a b) (List.dvd_prod ha))
 have vR : ∀ x ∈ b7 A B,2 ≤ x:=by
  intro x hx
  simp only [b7,List.mem_append] at hx
  rcases hx with (h | h) | h
  . exact a2b x h
  . exact a2e x h
  . exact a26 x h
 have hbasis : aJ (b7 A B) :=
  cf vR w8
 have href : e5 (b7 A B) (A ++ B):=by
  refine ⟨?_,?_⟩
  .
   intro x hx p hp hpx
   rcases List.mem_append.mp hx with hxA | hxB
   .
    by_cases hpB : p ∣ B.prod
    .
     obtain ⟨b,hb,hpb⟩:=(hp.prime.dvd_finsetProd_iff id).mp (by
      have h1 : B.prod=∏ y ∈ B.toFinset,y:=by simpa using (List.prod_toFinset (f:=id) hB.1).symm
      simpa [h1] using hpB)
     have hb' : b ∈ B:=List.mem_toFinset.mp hb
     have hpg : p ∣ Nat.gcd x b:=Nat.dvd_gcd hpx hpb
     have hgt : 1 < Nat.gcd x b:=lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b (gB x hxA)) hpg)
     refine ⟨Nat.gcd x b,?_,hpg⟩
     simp only [b7,List.mem_append,List.mem_flatMap,List.mem_filter,List.mem_map,decide_eq_true_eq]
     exact Or.inr ⟨b,hb',⟨x,hxA,rfl⟩,hgt⟩
    .
     have hps : p ∣ aF B.prod x:=cG hp hpx hpB
     have hgt : 1 < aF B.prod x :=
      lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (eN (gB x hxA)) hps)
     refine ⟨aF B.prod x,?_,hps⟩
     simp only [b7,List.mem_append,List.mem_filter,List.mem_map,decide_eq_true_eq]
     exact Or.inl (Or.inl ⟨⟨x,hxA,rfl⟩,hgt⟩)
   .
    by_cases hpA : p ∣ A.prod
    .
     obtain ⟨a,ha,hpa⟩:=(hp.prime.dvd_finsetProd_iff id).mp (by
      have h1 : A.prod=∏ y ∈ A.toFinset,y:=by simpa using (List.prod_toFinset (f:=id) hA.1).symm
      simpa [h1] using hpA)
     have ha' : a ∈ A:=List.mem_toFinset.mp ha
     have hpg : p ∣ Nat.gcd a x:=Nat.dvd_gcd hpa hpx
     have hgt : 1 < Nat.gcd a x:=lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left x (gB a ha')) hpg)
     refine ⟨Nat.gcd a x,?_,hpg⟩
     simp only [b7,List.mem_append,List.mem_flatMap,List.mem_filter,List.mem_map,decide_eq_true_eq]
     exact Or.inr ⟨x,hxB,⟨a,ha',rfl⟩,hgt⟩
    .
     have hps : p ∣ aF A.prod x:=cG hp hpx hpA
     have hgt : 1 < aF A.prod x :=
      lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (eN (ja x hxB)) hps)
     refine ⟨aF A.prod x,?_,hps⟩
     simp only [b7,List.mem_append,List.mem_filter,List.mem_map,decide_eq_true_eq]
     exact Or.inl (Or.inr ⟨⟨x,hxB,rfl⟩,hgt⟩)
  .
   intro x hx g hg hnc
   simp only [b7,List.mem_append] at hg
   rcases List.mem_append.mp hx with hxA | hxB
   .
    rcases hg with (hga | hgb) | hgs
    .
     obtain ⟨a,ha,hga'⟩:=qa g hga
     by_cases heq : a=x
     . exact heq ▸ hga'
     . exact absurd ((hA.2.2 a ha x hxA heq).coprime_dvd_left hga') hnc
    . exact absurd ((pP g hgb).coprime_dvd_right (List.dvd_prod hxA)) hnc
    .
     obtain ⟨a,ha,b,_,rfl⟩:=p7 g hgs
     by_cases heq : a=x
     . exact heq ▸ Nat.gcd_dvd_left a b
     . exact absurd ((hA.2.2 a ha x hxA heq).coprime_dvd_left (Nat.gcd_dvd_left a b)) hnc
   .
    rcases hg with (hga | hgb) | hgs
    . exact absurd ((mm g hga).coprime_dvd_right (List.dvd_prod hxB)) hnc
    .
     obtain ⟨b,hb,hgb'⟩:=mP g hgb
     by_cases heq : b=x
     . exact heq ▸ hgb'
     . exact absurd ((hB.2.2 b hb x hxB heq).coprime_dvd_left hgb') hnc
    .
     obtain ⟨a,_,b,hb,rfl⟩:=p7 g hgs
     by_cases heq : b=x
     . exact heq ▸ Nat.gcd_dvd_right a b
     . exact absurd ((hB.2.2 b hb x hxB heq).coprime_dvd_left (Nat.gcd_dvd_right a b)) hnc
 have tm : (b7 A B).prod ∣ A.prod*B.prod:=by
  apply bU hbasis.1 hbasis.2.2
  intro g hg
  simp only [b7,List.mem_append] at hg
  rcases hg with (hga | hgb) | hgs
  .
   obtain ⟨a,ha,hga'⟩:=qa g hga
   exact dvd_mul_of_dvd_left (dvd_trans hga' (List.dvd_prod ha)) _
  .
   obtain ⟨b,hb,hgb'⟩:=mP g hgb
   exact dvd_mul_of_dvd_right (dvd_trans hgb' (List.dvd_prod hb)) _
  .
   obtain ⟨a,ha,b,_,rfl⟩:=p7 g hgs
   exact dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left a b) (List.dvd_prod ha)) _
 exact ⟨hbasis,href,tm⟩
def bf (n : ℕ) (w : Fin n->Fin n->ℕ) : List ℕ :=
 (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j => [w i j]))
lemma ca (n : ℕ) (w : Fin n->Fin n->ℕ) : (bf n w).length=n*n:=by
 simp [bf,List.length_flatMap,List.map_const']
lemma dh (n : ℕ) (w : Fin n->Fin n->ℕ) (i j : Fin n) :
  (bf n w).getD (i.val*n+j.val) 0=w i j:=by
 have hlen : i.val*n+j.val < (bf n w).length:=by
  rw [ca]
  calc i.val*n+j.val < i.val*n+n:=by omega
   _ = (i.val+1)*n:=by ring
   _ ≤ n*n:=mR n (by omega)
 rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlen,Option.getD_some]
 have gq : ∀ (m : ℕ) (k : ℕ) (hk : k < m),
   List.finRange m=(List.finRange m).take k ++ [⟨k,hk⟩] ++ (List.finRange m).drop (k+1):=by
  intro m k hk
  have h1:=(List.take_append_drop (k+1) (List.finRange m)).symm
  have h2 : k < (List.finRange m).length:=by simp [hk]
  rw [List.take_succ_eq_append_getElem h2] at h1
  simpa using h1
 set row:=fun i' : Fin n => (List.finRange n).flatMap (fun j' => [w i' j'])
 have vL : ∀ i' : Fin n,(row i').length=n:=fun i' => by simp [row,List.length_flatMap,List.map_const']
 have hmat : bf n w =
   ((List.finRange n).take i.val).flatMap row ++ row i ++ ((List.finRange n).drop (i.val+1)).flatMap row:=by
  change (List.finRange n).flatMap row=_
  conv_lhs => arg 2;rw [gq n i.val i.isLt]
  simp [List.flatMap_append]
 have gW : (((List.finRange n).take i.val).flatMap row).length=i.val*n:=by
  rw [List.length_flatMap]
  have hmap : (((List.finRange n).take i.val).map (fun x => (row x).length)) =
     List.replicate i.val n:=by
   apply List.ext_getElem (by simp [Nat.min_eq_left (le_of_lt i.isLt)])
   intro t ht1 ht2;simp [vL]
  rw [hmap,List.sum_replicate,smul_eq_mul]
 have wh : row i=((List.finRange n).take j.val).flatMap (fun j' => [w i j']) ++
   [w i j] ++ ((List.finRange n).drop (j.val+1)).flatMap (fun j' => [w i j']):=by
  unfold row
  conv_lhs => rw [gq n j.val j.isLt]
  simp [List.flatMap_append]
 have qq : (((List.finRange n).take j.val).flatMap (fun j' => [w i j'])).length=j.val:=by
  rw [List.length_flatMap]
  have hmap : (((List.finRange n).take j.val).map (fun x => ([w i x] : List ℕ).length)) =
     List.replicate j.val 1:=by
   apply List.ext_getElem (by simp [Nat.min_eq_left (le_of_lt j.isLt)])
   intro t ht1 ht2;simp
  rw [hmap,List.sum_replicate,smul_eq_mul,mul_one]
 set p1:=((List.finRange n).take i.val).flatMap row
 set p2:=((List.finRange n).take j.val).flatMap (fun j' => [w i j'])
 have xE : bf n w=(p1 ++ p2) ++ [w i j] ++
   (((List.finRange n).drop (j.val+1)).flatMap (fun j' => [w i j']) ++
    ((List.finRange n).drop (i.val+1)).flatMap row):=by
  rw [hmat,wh];simp [List.append_assoc]
 have zh : (p1 ++ p2).length=i.val*n+j.val:=by simp [gW,qq]
 have a1x : (bf n w)[i.val*n+j.val]'hlen =
   ((p1 ++ p2) ++ ([w i j] ++ (((List.finRange n).drop (j.val+1)).flatMap (fun j' => [w i j']) ++
    ((List.finRange n).drop (i.val+1)).flatMap row)))[i.val*n+j.val]'(by rw [← List.append_assoc,← xE];exact hlen):=by
  congr 1;rw [xE,List.append_assoc]
 rw [a1x,List.getElem_append_right (by omega)]
 simp [zh]
def a6 (m : ℕ) : ℕ :=
 if m ≤ 1 then 0 else (m - 1).log2+1
lemma aA (m : ℕ) : m ≤ 2 ^ a6 m:=by
 unfold a6
 split_ifs with h
 . simp;omega
 .
  have hpos : m - 1≠0:=by omega
  have hlt:=(Nat.log2_lt hpos).mp (Nat.lt_succ_self _)
  omega
lemma cb (m : ℕ) (hm : 1 ≤ m) : 2 ^ a6 m < 2*m:=by
 unfold a6
 split_ifs with h
 . simp;omega
 .
  rw [pow_succ']
  have hle:=Nat.log2_self_le (by omega : m - 1≠0)
  omega
def aj : List (List ℕ)->List (List ℕ)
 | [] => []
 | [A] => [A]
 | A :: B :: rest => b7 A B :: aj rest
lemma dp (L : List (List ℕ)) :
  (aj L).length=(L.length+1) / 2:=by
 match L with
 | [] => simp [aj]
 | [A] => simp [aj]
 | A :: B :: rest =>
   simp only [aj,List.length_cons]
   rw [dp rest]
   omega
lemma dH {L : List (List ℕ)}
  (hB : ∀ G ∈ L,aJ G) :
  (∀ G ∈ aj L,aJ G) ∧
  (∀ G ∈ aj L,∃ orig : List (List ℕ),orig ⊆ L∧e5 G orig.flatten) ∧
  (∀ x ∈ L.flatten,∃ G ∈ aj L,
   (∀ p : ℕ,p.Prime->p ∣ x->∃ g ∈ G,p ∣ g) ∧
   (∀ g ∈ G,¬ g.Coprime x->g ∣ x)) ∧
  ((aj L).map List.prod).prod ∣ (L.map List.prod).prod:=by
 match L with
 | [] => simp [aj]
 | [A] =>
   refine ⟨by simpa [aj] using hB,
    fun G hG => by
     simp only [aj,List.mem_singleton] at hG;subst hG
     refine ⟨[G],by simp,?_,?_⟩
     . intro x hx p hp hpx;exact ⟨x,by simpa using hx,hpx⟩
     .
      intro x hx g hg hnc
      have hx' : x ∈ G:=by simpa using hx
      by_cases heq : g=x
      . exact heq ▸ dvd_refl x
      . exact absurd ((hB G (by simp)).2.2 g hg x hx' heq) hnc,
    fun x hx => by
     refine ⟨A,by simp [aj],fun p hp hpx => ⟨x,by simpa using hx,hpx⟩,fun g hg hnc => ?_⟩
     have hx' : x ∈ A:=by simpa using hx
     by_cases heq : g=x
     . exact heq ▸ dvd_refl x
     . exact absurd ((hB A (by simp)).2.2 g hg x hx' heq) hnc,
    by simp [aj]⟩
 | A :: B :: rest =>
   have hA:=hB A (by simp)
   have hB':=hB B (by simp)
   have hrest : ∀ G ∈ rest,aJ G:=fun G hG => hB G (by simp [hG])
   obtain ⟨yT,hM_ref,vX⟩:=et hA hB'
   obtain ⟨qA,zu,kW,nM⟩:=dH hrest
   refine ⟨?_,?_,?_,?_⟩
   .
    intro G hG
    simp only [aj,List.mem_cons] at hG
    rcases hG with rfl | hG
    . exact yT
    . exact qA G hG
   .
    intro G hG
    simp only [aj,List.mem_cons] at hG
    rcases hG with rfl | hG
    . exact ⟨[A,B],fun z hz => by simp at hz ⊢;tauto,by simpa using hM_ref⟩
    .
     obtain ⟨orig,hsub,href⟩:=zu G hG
     exact ⟨orig,fun z hz => by simp [hsub hz],href⟩
   .
    intro x hx
    simp only [List.flatten_cons,List.mem_append] at hx
    rcases hx with hxA | hxB | hxR
    .
     refine ⟨b7 A B,by simp [aj],
      fun p hp hpx => hM_ref.1 x (List.mem_append_left B hxA) p hp hpx,
      fun g hg hnc => hM_ref.2 x (List.mem_append_left B hxA) g hg hnc⟩
    .
     refine ⟨b7 A B,by simp [aj],
      fun p hp hpx => hM_ref.1 x (List.mem_append_right A hxB) p hp hpx,
      fun g hg hnc => hM_ref.2 x (List.mem_append_right A hxB) g hg hnc⟩
    .
     obtain ⟨G,hG,hp1,hp2⟩:=kW x hxR
     exact ⟨G,by simp [aj,hG],hp1,hp2⟩
   .
    simp only [aj,List.map_cons,List.prod_cons,← mul_assoc]
    exact mul_dvd_mul vX nM
def ae (n : ℕ) (w : Fin n->Fin n->ℕ) : List (List ℕ) :=
 let H:=a6 (n*n)
 (List.range (2 ^ H)).map (fun k =>
  let x:=(bf n w).getD k 0
  if 1 < x then [x] else [])
def aG (n : ℕ) (w : Fin n->Fin n->ℕ) : List ℕ :=
 let H:=a6 (n*n)
 ((aj^[H]) (ae n w)).headD []
def fac (n : ℕ) (w : Fin n->Fin n->ℕ) (i j : Fin n) : List ℕ :=
 if w i j=0 then [] else (aG n w).filter (fun g => decide (g ∣ w i j))
lemma ez :
  ∀ (t : ℕ) (L : List (List ℕ)),L.length=2 ^ t->(∀ G ∈ L,aJ G) →
   ∃ G,(aj^[t]) L=[G]∧aJ G∧e5 G L.flatten ∧
    G.prod ∣ (L.map List.prod).prod:=by
 intro t
 induction t with
 | zero =>
   intro L hlen hB
   match L with
   | [A] =>
     refine ⟨A,rfl,hB A (by simp),?_,by simp⟩
     refine ⟨fun x hx p hp hpx => ⟨x,by simpa using hx,hpx⟩,fun x hx g hg hnc => ?_⟩
     have hx' : x ∈ A:=by simpa using hx
     by_cases heq : g=x
     . exact heq ▸ dvd_refl x
     . exact absurd ((hB A (by simp)).2.2 g hg x hx' heq) hnc
   | [] => simp at hlen
   | _ :: _ :: _ => simp at hlen
 | succ t ih =>
   intro L hlen hB
   have hlen' : (aj L).length=2 ^ t:=by
    rw [dp,hlen,pow_succ];omega
   obtain ⟨qA,_,kW,nM⟩:=dH hB
   obtain ⟨G,tM,hG_bas,hG_ref,nE⟩:=ih (aj L) hlen' qA
   refine ⟨G,?_,hG_bas,?_,dvd_trans nE nM⟩
   . rw [Function.iterate_succ_apply,tM]
   .
    refine ⟨fun x hx p hp hpx => ?_,fun x hx g hg hnc => ?_⟩
    .
     obtain ⟨G0,hG0,hp1,_⟩:=kW x hx
     obtain ⟨g0,hg0,hpg0⟩:=hp1 p hp hpx
     exact hG_ref.1 g0 (List.mem_flatten.mpr ⟨G0,hG0,hg0⟩) p hp hpg0
    .
     have hne1 : Nat.gcd g x≠1:=fun h => hnc (Nat.coprime_iff_gcd_eq_one.mpr h)
     obtain ⟨p,hp,hpd⟩:=Nat.exists_prime_and_dvd hne1
     have hpg : p ∣ g:=dvd_trans hpd (Nat.gcd_dvd_left _ _)
     have hpx : p ∣ x:=dvd_trans hpd (Nat.gcd_dvd_right _ _)
     obtain ⟨G0,hG0,hp1,hp2⟩:=kW x hx
     obtain ⟨g0,hg0,hpg0⟩:=hp1 p hp hpx
     have hnc1 : ¬ g.Coprime g0:=fun hc => hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpg hpg0)
     have hnc2 : ¬ g0.Coprime x:=fun hc => hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpg0 hpx)
     exact dvd_trans (hG_ref.2 g0 (List.mem_flatten.mpr ⟨G0,hG0,hg0⟩) g hg hnc1) (hp2 g0 hg0 hnc2)
lemma dc (n : ℕ) (w : Fin n->Fin n->ℕ) :
  aJ (aG n w) ∧
  (∀ i j,2 ≤ w i j →
   (∀ p : ℕ,p.Prime->p ∣ w i j->∃ g ∈ aG n w,p ∣ g) ∧
   (∀ g ∈ aG n w,¬ g.Coprime (w i j)->g ∣ w i j)) ∧
  (aG n w).prod ∣ ((ae n w).map List.prod).prod:=by
 set H:=a6 (n*n)
 have hlen : (ae n w).length=2 ^ H:=by simp [ae,H]
 have xP : ∀ G ∈ ae n w,aJ G:=by
  intro G hG
  simp only [ae,List.mem_map,List.mem_range] at hG
  rcases hG with ⟨k,_,rfl⟩
  split_ifs with h
  .
   exact ⟨by simp,fun g hg => by simp only [List.mem_singleton] at hg;omega,
    fun g1 h1 g2 h2 hne => by simp only [List.mem_singleton] at h1 h2;exact absurd (h1.trans h2.symm) hne⟩
  . exact ⟨by simp,by simp,by simp⟩
 obtain ⟨G,tM,hG_bas,hG_ref,nE⟩:=ez H (ae n w) hlen xP
 have hgb : aG n w=G:=by simp [aG,H,tM]
 rw [hgb]
 refine ⟨hG_bas,fun i j h2 => ?_,nE⟩
 have fF : i.val*n+j.val < 2 ^ H:=by
  have h1 : i.val*n+j.val < n*n:=by
   calc i.val*n+j.val < i.val*n+n:=by omega
    _ = (i.val+1)*n:=by ring
    _ ≤ n*n:=mR n (by omega)
  exact lt_of_lt_of_le h1 (aA (n*n))
 have np : w i j ∈ (ae n w).flatten:=by
  rw [List.mem_flatten]
  refine ⟨[w i j],?_,by simp⟩
  simp only [ae,List.mem_map,List.mem_range]
  refine ⟨i.val*n+j.val,fF,?_⟩
  rw [dh n w i j]
  have hgt : 1 < w i j:=by omega
  simp [hgt]
 exact ⟨hG_ref.1 (w i j) np,hG_ref.2 (w i j) np⟩
lemma fac_spec {C n : ℕ} {w : Fin n->Fin n->ℕ} (hV : ValidInput C w) :
  (∀ i j,fac n w i j=fac n w j i) ∧
  (∀ i j,w i j=0->fac n w i j=[]) ∧
  (∀ i j,(fac n w i j).Nodup) ∧
  (∀ i j g,g ∈ fac n w i j->2 ≤ g) ∧
  (∀ i1 j1 i2 j2 g1 g2,
   g1 ∈ fac n w i1 j1->g2 ∈ fac n w i2 j2->g1≠g2->g1.Coprime g2) ∧
  (∀ i j,0 < w i j->(fac n w i j).prod ∣ w i j) ∧
  (∀ i j p,0 < w i j->p.Prime->p ∣ w i j->∃ g ∈ fac n w i j,p ∣ g):=by
 obtain ⟨hG_bas,hG_ref,_⟩:=dc n w
 refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
 . intro i j;simp [fac,hV.2.1 i j]
 . intro i j h0;simp [fac,h0]
 . intro i j;unfold fac;split_ifs;exact List.nodup_nil;exact hG_bas.1.filter _
 .
  intro i j g hg
  unfold fac at hg;split_ifs at hg
  . simp at hg
  . exact hG_bas.2.1 g (List.mem_filter.mp hg).1
 .
  intro i1 j1 i2 j2 g1 g2 h1 h2 hne
  unfold fac at h1 h2
  split_ifs at h1 <;> simp at h1
  split_ifs at h2 <;> simp at h2
  exact hG_bas.2.2 g1 h1.1 g2 h2.1 hne
 .
  intro i j hpos
  have hne : w i j≠0:=by omega
  unfold fac;simp only [hne,↓reduceIte]
  apply bU (hG_bas.1.filter _)
  .
   intro a ha b hb hne'
   exact hG_bas.2.2 a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 hne'
  .
   intro a ha
   exact of_decide_eq_true (List.mem_filter.mp ha).2
 .
  intro i j p hpos hp hpw
  have hne : w i j≠0:=by omega
  have h2 : 2 ≤ w i j:=le_trans hp.two_le (Nat.le_of_dvd hpos hpw)
  obtain ⟨g,hg,hpg⟩:=(hG_ref i j h2).1 p hp hpw
  have hnc : ¬ g.Coprime (w i j):=fun hc => hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpg hpw)
  have hgd : g ∣ w i j:=(hG_ref i j h2).2 g hg hnc
  refine ⟨g,?_,hpg⟩
  unfold fac;simp only [hne,↓reduceIte,List.mem_filter,decide_eq_true_eq]
  exact ⟨hg,hgd⟩
abbrev fs : ℕ:=85
abbrev eD : ℕ:=86
abbrev ck : ℕ:=87
abbrev cu : ℕ:=88
abbrev de : ℕ:=89
abbrev dm : ℕ:=90
abbrev fz : ℕ:=91
@[simp] lemma r_zero_lt100 : R_ZERO < 100:=by decide
@[simp] lemma r_one_lt100 : R_ONE < 100:=by decide
@[simp] lemma r_two_lt100 : R_TWO < 100:=by decide
@[simp] lemma r_three_lt100 : R_THREE < 100:=by decide
@[simp] lemma r_B_lt100 : R_B < 100:=by decide
@[simp] lemma r5_carry_lt100 : fs < 100:=by decide
@[simp] lemma r5_i_lt100 : eD < 100:=by decide
@[simp] lemma r5_t0_lt100 : ck < 100:=by decide
@[simp] lemma r5_t1_lt100 : cu < 100:=by decide
@[simp] lemma r5_t2_lt100 : de < 100:=by decide
@[simp] lemma r5_t3_lt100 : dm < 100:=by decide
@[simp] lemma r5_t4_lt100 : fz < 100:=by decide
def eP (ptrReg lenReg : ℕ) : Stmt :=
 ag [
  aC eD 0,
  cn eD lenReg R_ONE (aO (aa (a0 ptrReg) (a0 eD)) (ad 0))
 ]
lemma f5 {M ptrReg lenReg ptr len : ℕ} {st : State}
  (hpr : ptrReg < 85) (hlr : lenReg < 85)
  (hz : st.reg R_ZERO=0) (hone : st.reg R_ONE=1)
  (hptr : st.reg ptrReg=ptr) (hlen : st.reg lenReg=len)
  (hM : ptr+len+1 < M) :
  ∃ st' t,Eval M (eP ptrReg lenReg) st st' t ∧
    t ≤ 8*len+4 ∧
    (∀ r < 85,st'.reg r=st.reg r) ∧
    (∀ a,st'.mem a=if ptr ≤ a∧a < ptr+len then 0 else st.mem a):=by
 have he0:=Eval.const (M:=M) eD 0 st
 set s0 : State:={ st with reg:=update st.reg eD (0 % M) }
 have gu:=bH (M:=M) (idx:=eD) (stop:=lenReg) (rOne:=R_ONE)
  (body:=aO (aa (a0 ptrReg) (a0 eD)) (ad 0))
  (Inv:=fun i s =>
    (∀ r < 85,s.reg r=st.reg r) ∧
    (∀ a,s.mem a=if ptr ≤ a∧a < ptr+i then 0 else st.mem a))
  (bound:=fun _ => 5)
  (by dsimp only [eD];omega) Z
  (by
    intro i s ⟨hreg,hmem⟩ hi fE hlt _
    have uy : i < len:=by rw [hreg lenReg hlr,hlen] at hlt;exact hlt
    have tB : s.reg ptrReg=ptr:=by rw [hreg ptrReg hpr,hptr]
    have hz_s : s.reg R_ZERO=0:=by rw [hreg R_ZERO Z,hz]
    obtain ⟨s1,h1,hm1,hr1⟩:=bx (M:=M)
     (addr:=aa (a0 ptrReg) (a0 eD)) (val:=ad 0) (st:=s)
     (by simp [aa,a0,Expr.usesLt];omega) (by simp [ad,Expr.usesLt]) hz_s
     ⟨by simp [a0,Expr.safe,tB];omega,by simp [a0,Expr.safe,hi];omega,
      by simp [a0,Expr.eval,tB,hi];omega⟩
     (by simp [ad,Expr.safe];omega)
    refine ⟨s1,_,h1,by dsimp [Expr.cost,aa,b8,a0,ad];omega,
     by rw [hr1 eD Z,hi],
     by rw [hr1 lenReg (by omega)],
     by rw [hr1 R_ONE Z,fE],
     fun r hr => by
      simp only [uN (show r≠eD by dsimp only [eD];omega)]
      rw [hr1 r (by omega),hreg r hr],
     fun a => by
      rw [hm1];simp only [aa,a0,ad,Expr.eval,tB,hi]
      by_cases ha : a=ptr+i
      . subst ha;simp
      .
       simp only [uN ha,hmem a]
       split_ifs <;> first | rfl | omega⟩)
  (lo:=0) (hi:=len) (st:=s0) (Nat.zero_le _) (by omega)
  (by simp [s0,mLt (by omega : 0 < M)])
  (by simp [s0,uN (show lenReg≠eD by dsimp only [eD];omega),hlen])
  (by simp [s0,hone])
  ⟨fun r hr => by simp [s0,uN (show r≠eD by dsimp only [eD];omega)],
   fun a => by simp [s0]⟩
 obtain ⟨s1,t1,h1,ht1,_,_,_,hreg1,a0v⟩:=gu
 refine ⟨s1,1+t1,Eval.seq he0 h1,?_,hreg1,a0v⟩
 simp only [Finset.sum_const,Nat.card_Ico,Nat.sub_zero,smul_eq_mul] at ht1;omega
def e6 (aReg bReg outReg : ℕ) : Stmt :=
 ag [
  ab ck (a0 aReg),
  ab cu (a0 bReg),
  .whileLT R_ZERO cu (ag [
   fx de ck cu,
   bN ck cu R_ZERO,
   bN cu de R_ZERO
  ]),
  bN outReg ck R_ZERO
 ]
lemma fh {M : ℕ} :
  ∀ (k : ℕ) (a b : ℕ) (st : State),
   b < 2 ^ k->a < M->b < M->st.reg R_ZERO=0 →
   st.reg ck=a->st.reg cu=b →
   ∃ st' t,Eval M (.whileLT R_ZERO cu (ag [
     fx de ck cu,bN ck cu R_ZERO,bN cu de R_ZERO])) st st' t ∧
    t ≤ 10*k+8 ∧
    st'.mem=st.mem ∧
    (∀ r < 87,st'.reg r=st.reg r) ∧
    st'.reg ck=Nat.gcd a b:=by
 intro k
 induction k with
 | zero =>
   intro a b st hlt _ _ hz ha hb
   have hb0 : b=0:=by simp at hlt;omega
   subst hb0
   refine ⟨st,2,Eval.whileLT_false (by rw [hz,hb];omega),by omega,rfl,fun _ _ => rfl,by simpa using ha⟩
 | succ k ih =>
   intro a b st hlt haM hbM hz ha hb
   by_cases hb0 : b=0
   .
    subst hb0
    refine ⟨st,2,Eval.whileLT_false (by rw [hz,hb];omega),by omega,rfl,fun _ _ => rfl,by simpa using ha⟩
   .
    have h1:=Eval.binop (M:=M) .rem de ck cu st
    set s1 : State:={ st with reg:=update st.reg de (wordOp M .rem (st.reg ck) (st.reg cu)) }
    have zj : s1.reg de=a % b:=by simp [s1,wordOp,ha,hb]
    have h2:=Eval.binop (M:=M) .add ck cu R_ZERO s1
    set s2 : State:={ s1 with reg:=update s1.reg ck (wordOp M .add (s1.reg cu) (s1.reg R_ZERO)) }
    have r5 : s2.reg ck=b:=by
     simp [s2,s1,wordOp,hb,hz,mLt hbM]
    have h3:=Eval.binop (M:=M) .add cu de R_ZERO s2
    set s3 : State:={ s2 with reg:=update s2.reg cu (wordOp M .add (s2.reg de) (s2.reg R_ZERO)) }
    have km : a % b < b:=Nat.mod_lt a (by omega)
    have nK : s3.reg cu=a % b:=by
     have yS : s2.reg de=a % b:=by simp [s2,zj]
     have rj : s2.reg R_ZERO=0:=by simp [s2,s1,hz]
     simp only [s3,uS,wordOp,yS,rj,Nat.add_zero]
     exact mLt (lt_trans km hbM)
    have v0 : s3.reg ck=b:=by simp [s3,r5]
    have jF : ∀ r < 87,s3.reg r=st.reg r:=fun r hr => by
     simp [s3,s2,s1,
      uN (show r≠cu by dsimp only [cu];omega),
      uN (show r≠ck by dsimp only [ck];omega),
      uN (show r≠de by dsimp only [de];omega)]
    by_cases hr0 : a % b=0
    .
     refine ⟨s3,1+(1+(1+1))+1+2,
      Eval.whileLT_true (by rw [hz,hb];omega) (Eval.seq h1 (Eval.seq h2 h3))
       (Eval.whileLT_false (by rw [jF R_ZERO Z,hz,nK,hr0];omega)),
      by omega,rfl,jF,?_⟩
     rw [v0,Nat.gcd_comm,Nat.gcd_rec,hr0,Nat.gcd_zero_left]
    .
     have pt : b % (a % b) < a % b:=Nat.mod_lt b (by omega)
     have hrem2_half : 2*(b % (a % b)) < b:=by
      by_cases hhalf : 2*(a % b) ≤ b
      . omega
      .
       have hq : 1 ≤ b / (a % b):=Nat.div_pos (by omega) (by omega)
       have hdm:=Nat.div_add_mod b (a % b)
       have : (a % b)*1 ≤ (a % b)*(b / (a % b)):=mL _ hq
       omega
     have vc : b % (a % b) < 2 ^ k:=by rw [pow_succ'] at hlt;omega
     have j1:=Eval.binop (M:=M) .rem de ck cu s3
     set u1 : State:={ s3 with reg:=update s3.reg de (wordOp M .rem (s3.reg ck) (s3.reg cu)) }
     have zI : u1.reg de=b % (a % b):=by simp [u1,wordOp,v0,nK]
     have j2:=Eval.binop (M:=M) .add ck cu R_ZERO u1
     set u2 : State:={ u1 with reg:=update u1.reg ck (wordOp M .add (u1.reg cu) (u1.reg R_ZERO)) }
     have xS : u2.reg ck=a % b:=by
      simp [u2,u1,wordOp,nK,jF R_ZERO Z,hz,mLt (lt_trans km hbM)]
     have j3:=Eval.binop (M:=M) .add cu de R_ZERO u2
     set u3 : State:={ u2 with reg:=update u2.reg cu (wordOp M .add (u2.reg de) (u2.reg R_ZERO)) }
     have yA : u3.reg cu=b % (a % b):=by
      have zy : u2.reg de=b % (a % b):=by simp [u2,zI]
      have a1G : u2.reg R_ZERO=0:=by simp [u2,u1,jF R_ZERO Z,hz]
      simp only [u3,uS,wordOp,zy,a1G,Nat.add_zero]
      exact mLt (lt_trans pt (lt_trans km hbM))
     have yQ : u3.reg ck=a % b:=by simp [u3,xS]
     have rE : ∀ r < 87,u3.reg r=st.reg r:=fun r hr => by
      simp [u3,u2,u1,
       uN (show r≠cu by dsimp only [cu];omega),
       uN (show r≠ck by dsimp only [ck];omega),
       uN (show r≠de by dsimp only [de];omega),
       jF r hr]
     obtain ⟨u4,t4,h4,ht4,hm4,hr4,hg4⟩ :=
      ih (a % b) (b % (a % b)) u3 vc (lt_trans km hbM)
       (lt_trans pt (lt_trans km hbM)) (by rw [rE R_ZERO Z,hz]) yQ yA
     refine ⟨u4,1+(1+(1+1))+1+(1+(1+(1+1))+1+t4),
      Eval.whileLT_true (by rw [hz,hb];omega) (Eval.seq h1 (Eval.seq h2 h3))
       (Eval.whileLT_true (by rw [jF R_ZERO Z,hz,nK];omega)
        (Eval.seq j1 (Eval.seq j2 j3)) h4),
      by omega,hm4,fun r hr => by rw [hr4 r hr,rE r hr],?_⟩
     rw [hg4]
     calc Nat.gcd (a % b) (b % (a % b))=Nat.gcd (b % (a % b)) (a % b):=Nat.gcd_comm _ _
      _ = Nat.gcd (a % b) b:=(Nat.gcd_rec (a % b) b).symm
      _ = Nat.gcd b a:=(Nat.gcd_rec b a).symm
      _ = Nat.gcd a b:=Nat.gcd_comm _ _
lemma dO {M aReg bReg outReg a b : ℕ} {st : State}
  (har : aReg < 85) (hbr : bReg < 85) (_hor : outReg < 100)
  (hz : st.reg R_ZERO=0) (ha : st.reg aReg=a) (hb : st.reg bReg=b)
  (haM : a < M) (hbM : b < M) :
  ∃ st' t,Eval M (e6 aReg bReg outReg) st st' t ∧
   t ≤ 10*((a+b).log2+1)+15 ∧
   st'.mem=st.mem ∧
   (∀ r < 87,r≠outReg->st'.reg r=st.reg r) ∧
   st'.reg outReg=Nat.gcd a b:=by
 obtain ⟨s1,h1,hm1,hd1,hr1⟩:=bv (M:=M) (dst:=ck) (e:=a0 aReg) (st:=st)
  Z (by simp [a0,Expr.usesLt];omega) hz
  (by simp [a0,Expr.safe,ha,haM]) (by simp [a0,Expr.eval,ha,haM])
 have hd1' : s1.reg ck=a:=by rw [hd1];simp [a0,Expr.eval,ha]
 have tQ : s1.reg bReg=b:=by rw [hr1 bReg (by omega) (by dsimp only [ck];omega),hb]
 obtain ⟨s2,h2,hm2,hd2,hr2⟩:=bv (M:=M) (dst:=cu) (e:=a0 bReg) (st:=s1)
  Z (by simp [a0,Expr.usesLt];omega)
  (by rw [hr1 R_ZERO Z Z,hz])
  (by simp [a0,Expr.safe,tQ,hbM]) (by simp [a0,Expr.eval,tQ,hbM])
 have hd2' : s2.reg cu=b:=by rw [hd2];simp [a0,Expr.eval,tQ]
 have r5 : s2.reg ck=a:=by rw [hr2 ck Z Z,hd1']
 have rj : s2.reg R_ZERO=0:=by rw [hr2 R_ZERO Z Z,hr1 R_ZERO Z Z,hz]
 have sx : a+b < 2 ^ ((a+b).log2+1):=by
  by_cases h0 : a+b=0
  . simp [h0]
  . exact (Nat.log2_lt h0).mp (Nat.lt_succ_self _)
 obtain ⟨s3,t3,h3,ht3,hm3,hr3,hg3⟩ :=
  fh ((a+b).log2+1) a b s2 (by omega : b < 2 ^ ((a+b).log2+1)) haM hbM rj r5 hd2'
 have h4:=Eval.binop (M:=M) .add outReg ck R_ZERO s3
 set s4 : State:={ s3 with reg:=update s3.reg outReg (wordOp M .add (s3.reg ck) (s3.reg R_ZERO)) }
 have a03 : Nat.gcd a b < M:=by
  by_cases hb0 : b=0
  . subst hb0;simpa using haM
  . exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right a b)) hbM
 refine ⟨s4,_+(_+(t3+1)),Eval.seq h1 (Eval.seq h2 (Eval.seq h3 h4)),
  by dsimp [Expr.cost,a0];omega,
  by simp [s4,hm3,hm2,hm1],
  fun r hr hne => by
   simp only [s4,uN hne]
   rw [hr3 r hr,hr2 r (by omega) (by dsimp only [cu];omega),hr1 r (by omega) (by dsimp only [ck];omega)],
  by
    simp only [s4,uS,wordOp,hg3,hr3 R_ZERO Z,rj,Nat.add_zero]
    exact mLt a03⟩
def eZ (aReg gReg outReg : ℕ) : Stmt :=
 ag [
  ab outReg (a0 aReg),
  e6 outReg gReg dm,
  .whileLT R_ONE dm (ag [
   fy outReg outReg dm,
   e6 outReg gReg dm
  ])
 ]
lemma fa {M gReg outReg g : ℕ} (hgr : gReg < 85) (hor : outReg < 85)
  (nX : outReg≠gReg) (p0 : outReg≠R_ZERO) (nO : outReg≠R_ONE)
  (hgM : g < M) :
  ∀ (k : ℕ) (a : ℕ) (st : State),
   0 < a->a < 2 ^ k->a < M->st.reg R_ZERO=0->st.reg R_ONE=1 →
   st.reg gReg=g->st.reg outReg=a->st.reg dm=Nat.gcd a g →
   ∃ st' t,Eval M (.whileLT R_ONE dm (ag [fy outReg outReg dm,e6 outReg gReg dm])) st st' t ∧
    t ≤ k*(10*((a+g).log2+1)+20)+4 ∧
    st'.mem=st.mem ∧
    (∀ r < 85,r≠outReg->st'.reg r=st.reg r) ∧
    st'.reg outReg=aF g a:=by
 intro k
 induction k with
 | zero =>
   intro a st ha hlt _ _ _ _ _ _
   simp at hlt;omega
 | succ k ih =>
   intro a st ha hlt haM hz hone hg hout hd
   by_cases hle1 : Nat.gcd a g ≤ 1
   .
    refine ⟨st,2,Eval.whileLT_false (by rw [hone,hd];omega),by omega,rfl,fun _ _ _ => rfl,?_⟩
    obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
    unfold aF;simp [hle1,hout]
   .
    have jK : 1 < Nat.gcd a g:=by omega
    have hdiv:=Eval.binop (M:=M) .div outReg outReg dm st
    set s1 : State:={ st with reg:=update st.reg outReg (wordOp M .div (st.reg outReg) (st.reg dm)) }
    set a':=a / Nat.gcd a g
    have rP : s1.reg outReg=a':=by simp [s1,wordOp,hout,hd,a']
    have wW : 0 < a':=Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a g)) (by omega)
    have zg : a' < 2 ^ k:=by
     have h1 : 2*a' ≤ a:=by
      have hle1 : Nat.gcd a g*a' ≤ a:=Nat.mul_div_le a (Nat.gcd a g)
      have hle2 : 2*a' ≤ Nat.gcd a g*a':=mR a' (by omega)
      omega
     rw [pow_succ'] at hlt;omega
    have ha'_le : a' ≤ a:=Nat.div_le_self a _
    have pr : s1.reg gReg=g:=by simp [s1,uN (Ne.symm nX),hg]
    have pz : s1.reg R_ZERO=0:=by simp [s1,uN (Ne.symm p0),hz]
    have ma : s1.reg R_ONE=1:=by simp [s1,uN (Ne.symm nO),hone]
    obtain ⟨s2,t2,h2,ht2,hm2,hr2,hd2⟩ :=
     dO (M:=M) (aReg:=outReg) (bReg:=gReg) (outReg:=dm)
      (a:=a') (b:=g) (st:=s1) hor hgr Z pz rP pr (by omega) hgM
    obtain ⟨s3,t3,h3,ht3,hm3,hr3,hs3⟩ :=
     ih a' s2 wW zg (by omega)
      (by rw [hr2 R_ZERO Z Z,pz])
      (by rw [hr2 R_ONE Z Z,ma])
      (by rw [hr2 gReg (by omega) (by dsimp only [dm];omega),pr])
      (by rw [hr2 outReg (by omega) (by dsimp only [dm];omega),rP])
      hd2
    have hlog_mono : (a'+g).log2 ≤ (a+g).log2:=by
     have h1 : 2 ^ (a'+g).log2 ≤ a'+g:=Nat.log2_self_le (by omega)
     exact (Nat.le_log2 (by omega)).mpr (by omega)
    have tA : aF g a=aF g a':=by
     obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
     conv_lhs => unfold aF
     simp [hle1,a']
    refine ⟨s3,1+(1+t2)+1+t3,
     Eval.whileLT_true (by rw [hone,hd];omega) (Eval.seq hdiv h2) h3,?_,
     by rw [hm3,hm2],
     fun r hr hne => by
      rw [hr3 r hr hne,hr2 r (by omega) (by dsimp only [dm];omega)]
      simp [s1,uN hne],
     by rw [hs3,tA]⟩
    have hmul : k*(10*((a'+g).log2+1)+20) ≤ k*(10*((a+g).log2+1)+20) :=
     mL k (by omega)
    rw [Nat.succ_mul];omega
lemma f9 {M aReg gReg outReg a g : ℕ} {st : State}
  (har : aReg < 85) (hgr : gReg < 85) (hor : outReg < 85)
  (nX : outReg≠gReg) (p0 : outReg≠R_ZERO) (nO : outReg≠R_ONE)
  (hz : st.reg R_ZERO=0) (hone : st.reg R_ONE=1)
  (ha : st.reg aReg=a) (hg : st.reg gReg=g)
  (qW : 0 < a) (haM : a < M) (hgM : g < M) :
  ∃ st' t,Eval M (eZ aReg gReg outReg) st st' t ∧
   t ≤ (a.log2+2)*(10*((a+g).log2+1)+20)+10 ∧
   st'.mem=st.mem ∧
   (∀ r < 85,r≠outReg->st'.reg r=st.reg r) ∧
   st'.reg outReg=aF g a:=by
 obtain ⟨s1,h1,hm1,hd1,hr1⟩:=bv (M:=M) (dst:=outReg) (e:=a0 aReg) (st:=st)
  (by omega) (by simp [a0,Expr.usesLt];omega) hz
  (by simp [a0,Expr.safe,ha,haM]) (by simp [a0,Expr.eval,ha,haM])
 have hd1' : s1.reg outReg=a:=by rw [hd1];simp [a0,Expr.eval,ha]
 have pr : s1.reg gReg=g:=by rw [hr1 gReg (by omega) (Ne.symm nX),hg]
 have pz : s1.reg R_ZERO=0:=by rw [hr1 R_ZERO Z (Ne.symm p0),hz]
 have ma : s1.reg R_ONE=1:=by rw [hr1 R_ONE Z (Ne.symm nO),hone]
 obtain ⟨s2,t2,h2,ht2,hm2,hr2,hd2⟩ :=
  dO (M:=M) (aReg:=outReg) (bReg:=gReg) (outReg:=dm)
   (a:=a) (b:=g) (st:=s1) hor hgr Z pz hd1' pr haM hgM
 have hlt : a < 2 ^ (a.log2+1):=(Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
 obtain ⟨s3,t3,h3,ht3,hm3,hr3,hs3⟩ :=
  fa hgr hor nX p0 nO hgM (a.log2+1) a s2 qW hlt haM
   (by rw [hr2 R_ZERO Z Z,pz])
   (by rw [hr2 R_ONE Z Z,ma])
   (by rw [hr2 gReg (by omega) (by dsimp only [dm];omega),pr])
   (by rw [hr2 outReg (by omega) (by dsimp only [dm];omega),hd1'])
   hd2
 refine ⟨s3,_+(t2+t3),Eval.seq h1 (Eval.seq h2 h3),?_,
  by rw [hm3,hm2,hm1],
  fun r hr hne => by rw [hr3 r hr hne,hr2 r (by omega) (by dsimp only [dm];omega),hr1 r (by omega) hne],
  hs3⟩
 have : (a.log2+2)*(10*((a+g).log2+1)+20) =
   (a.log2+1)*(10*((a+g).log2+1)+20)+(10*((a+g).log2+1)+20):=by ring
 dsimp [Expr.cost,a0];omega
structure StdRegs (B : ℕ) (st : State) : Prop where
 z : st.reg R_ZERO=0
 one : st.reg R_ONE=1
 two : st.reg R_TWO=2
 three : st.reg R_THREE=3
 base : st.reg R_B=B
abbrev a5 (k : ℕ) (s1 s2 : State) : Prop:=∀ r < k,s2.reg r=s1.reg r
abbrev bs (lo hi : ℕ) (s1 s2 : State) : Prop:=∀ a,a < lo∨hi ≤ a->s2.mem a=s1.mem a
lemma StdRegs.of_eq {B s1 s2} (h : StdRegs B s1) (heq : ∀ r < 6,s2.reg r=s1.reg r) : StdRegs B s2 :=
 ⟨by rw [heq R_ZERO Z,h.z],by rw [heq R_ONE Z,h.one],
  by rw [heq R_TWO Z,h.two],by rw [heq R_THREE Z,h.three],
  by rw [heq R_B Z,h.base]⟩
lemma a5.trans {k s1 s2 s3} (h1 : a5 k s1 s2) (h2 : a5 k s2 s3) : a5 k s1 s3 :=
 fun r hr => (h2 r hr).trans (h1 r hr)
lemma a5.mono {k1 k2 s1 s2} (hle : k1 ≤ k2) (h : a5 k2 s1 s2) : a5 k1 s1 s2 :=
 fun r hr => h r (lt_of_lt_of_le hr hle)
lemma a5.std {B k s1 s2} (hk : 6 ≤ k) (hstd : StdRegs B s1) (h : a5 k s1 s2) : StdRegs B s2 :=
 hstd.of_eq (fun r hr => h r (lt_of_lt_of_le hr hk))
lemma bs.trans {lo hi s1 s2 s3} (h1 : bs lo hi s1 s2) (h2 : bs lo hi s2 s3) :
 bs lo hi s1 s3:=fun a ha => (h2 a ha).trans (h1 a ha)
lemma bs.mono {lo1 hi1 lo2 hi2 s1 s2} (hl : lo2 ≤ lo1) (hh : hi1 ≤ hi2)
  (h : bs lo1 hi1 s1 s2) : bs lo2 hi2 s1 s2 :=
 fun a ha => h a (by omega)
lemma bs.val {B lo hi p l s1 s2} (h : bs lo hi s1 s2)
  (rh : p+l ≤ lo∨hi ≤ p) : aS B s2.mem p l=aS B s1.mem p l :=
 aZ (fun i hi' => h (p+i) (by omega))
def ac (M : ℕ) (s : Stmt) (st : State) (T : ℕ) (P : State->Prop) : Prop :=
 ∃ st' t,Eval M s st st' t∧t ≤ T∧P st'
lemma ac.seq {M s1 s2 st T1 T2 P Q}
  (h1 : ac M s1 st T1 P) (h2 : ∀ s',P s'->ac M s2 s' T2 Q) :
  ac M (.seq s1 s2) st (T1+T2) Q:=by
 rcases h1 with ⟨s1',t1,he1,ht1,hp1⟩
 rcases h2 s1' hp1 with ⟨s2',t2,he2,ht2,hq2⟩
 exact ⟨s2',t1+t2,.seq he1 he2,by omega,hq2⟩
lemma ac.weaken {M s st T T' P Q} (h : ac M s st T P) (hT : T ≤ T') (hPQ : ∀ s',P s'->Q s') :
  ac M s st T' Q:=by
 rcases h with ⟨s',t,he,ht,hp⟩
 exact ⟨s',t,he,le_trans ht hT,hPQ s' hp⟩
@[simp] lemma eLit_eval {s v} : (ad v).eval s=v:=rfl
@[simp] lemma eReg_eval {s r} : (a0 r).eval s=s.reg r:=rfl
@[simp] lemma eAdd_eval {s l r} : (aa l r).eval s=l.eval s+r.eval s:=rfl
@[simp] lemma eSub_eval {s l r} : (ff l r).eval s=l.eval s - r.eval s:=rfl
@[simp] lemma eMul_eval {s l r} : (aw l r).eval s=l.eval s*r.eval s:=rfl
@[simp] lemma eDiv_eval {s l r} : (f1 l r).eval s=l.eval s / r.eval s:=rfl
@[simp] lemma eRem_eval {s l r} : (ft l r).eval s=l.eval s % r.eval s:=rfl
@[simp] lemma eMem_eval {s a} : (b8 a).eval s=s.mem (a.eval s):=rfl
@[simp] lemma eLit_safe {M s v} : (ad v).safe M s ↔ v < M:=Iff.rfl
@[simp] lemma eReg_safe {M s r} : (a0 r).safe M s ↔ s.reg r < M:=Iff.rfl
@[simp] lemma eAdd_safe {M s l r} : (aa l r).safe M s ↔ l.safe M s∧r.safe M s∧l.eval s+r.eval s < M:=Iff.rfl
@[simp] lemma eSub_safe {M s l r} : (ff l r).safe M s ↔ l.safe M s∧r.safe M s∧r.eval s ≤ l.eval s∧l.eval s < M:=Iff.rfl
@[simp] lemma eMul_safe {M s l r} : (aw l r).safe M s ↔ l.safe M s∧r.safe M s∧l.eval s*r.eval s < M:=Iff.rfl
@[simp] lemma eDiv_safe {M s l r} : (f1 l r).safe M s ↔ l.safe M s∧r.safe M s:=Iff.rfl
@[simp] lemma eRem_safe {M s l r} : (ft l r).safe M s ↔ l.safe M s∧r.safe M s:=Iff.rfl
@[simp] lemma eMem_safe {M s a} : (b8 a).safe M s ↔ a.safe M s:=Iff.rfl
@[simp] lemma eLit_uses {b v} : (ad v).usesLt b=true:=rfl
@[simp] lemma eReg_uses {b r} : (a0 r).usesLt b=decide (r < b):=rfl
@[simp] lemma eAdd_uses {b l r} : (aa l r).usesLt b=(l.usesLt b && r.usesLt b):=rfl
@[simp] lemma eSub_uses {b l r} : (ff l r).usesLt b=(l.usesLt b && r.usesLt b):=rfl
@[simp] lemma eMul_uses {b l r} : (aw l r).usesLt b=(l.usesLt b && r.usesLt b):=rfl
@[simp] lemma eDiv_uses {b l r} : (f1 l r).usesLt b=(l.usesLt b && r.usesLt b):=rfl
@[simp] lemma eRem_uses {b l r} : (ft l r).usesLt b=(l.usesLt b && r.usesLt b):=rfl
@[simp] lemma eMem_uses {b a} : (b8 a).usesLt b=a.usesLt b:=rfl
@[simp] lemma eLit_cost {v} : (ad v).cost=1:=rfl
@[simp] lemma eReg_cost {r} : (a0 r).cost=1:=rfl
@[simp] lemma eAdd_cost {l r} : (aa l r).cost=l.cost+r.cost+1:=rfl
@[simp] lemma eSub_cost {l r} : (ff l r).cost=l.cost+r.cost+1:=rfl
@[simp] lemma eMul_cost {l r} : (aw l r).cost=l.cost+r.cost+1:=rfl
@[simp] lemma eDiv_cost {l r} : (f1 l r).cost=l.cost+r.cost+1:=rfl
@[simp] lemma eRem_cost {l r} : (ft l r).cost=l.cost+r.cost+1:=rfl
@[simp] lemma eMem_cost {a} : (b8 a).cost=a.cost+1:=rfl
lemma a9 {M dst v : ℕ} {e : Expr} {st : State}
  (hd : dst < 100) (hu : e.usesLt 100=true) (hz : st.reg R_ZERO=0)
  (hs : e.safe M st) (hv : e.eval st=v) (hvM : v < M) :
  ac M (ab dst e) st (e.cost+1) fun s' =>
   s'.mem=st.mem∧s'.reg dst=v∧(∀ r < 100,r≠dst->s'.reg r=st.reg r):=by
 obtain ⟨s',he,hm,hdst,hr⟩:=bv hd hu hz hs (hv.symm ▸ hvM)
 exact ⟨s',_,he,le_refl _,hm,hdst.trans hv,hr⟩
lemma cM {M av vv : ℕ} {addr val : Expr} {st : State}
  (hua : addr.usesLt 100=true) (huv : val.usesLt 100=true) (hz : st.reg R_ZERO=0)
  (hsa : addr.safe M st) (hsv : val.safe M st) (hav : addr.eval st=av) (hvv : val.eval st=vv) :
  ac M (aO addr val) st (addr.cost+val.cost+1) fun s' =>
   s'.mem=update st.mem av vv∧a5 100 st s':=by
 obtain ⟨s',he,hm,hr⟩:=bx hua huv hz hsa hsv
 exact ⟨s',_,he,le_refl _,by rw [hm,hav,hvv],hr⟩
lemma eV {M l r : ℕ} {body : Stmt} {st : State} {T1 T2 : ℕ} {P Q : State->Prop}
  (hlt : st.reg l < st.reg r) (h1 : ac M body st T1 P)
  (h2 : ∀ s',P s'->ac M (.whileLT l r body) s' T2 Q) :
  ac M (.whileLT l r body) st (T1+2+T2) Q:=by
 rcases h1 with ⟨s1,t1,he1,ht1,hp1⟩
 rcases h2 s1 hp1 with ⟨s2,t2,he2,ht2,hq2⟩
 exact ⟨s2,1+t1+1+t2,Eval.whileLT_true hlt he1 he2,by omega,hq2⟩
lemma eR {M l r : ℕ} {body : Stmt} {st : State} {P : State->Prop}
  (hge : st.reg r ≤ st.reg l) (hp : P st) :
  ac M (.whileLT l r body) st 2 P :=
 ⟨st,2,Eval.whileLT_false (not_lt.mpr hge),le_refl _,hp⟩
abbrev aH : ℕ:=47
abbrev aT : ℕ:=48
abbrev aI : ℕ:=49
abbrev b0 : ℕ:=50
abbrev aQ : ℕ:=51
def pow3CeilExp (s : ℕ) : ℕ :=
 if s ≤ 1 then 0 else Nat.log 3 (s - 1)+1
lemma bS (s : ℕ) : s ≤ 3 ^ pow3CeilExp s:=by
 unfold pow3CeilExp
 split_ifs with h
 . simp;omega
 .
  have hlt:=Nat.lt_pow_succ_log_self (Z : 1 < 3) (s - 1)
  omega
lemma bI (s : ℕ) : 3 ^ pow3CeilExp s ≤ 3*max s 1:=by
 unfold pow3CeilExp
 split_ifs with h
 . simp;omega
 .
  rw [pow_succ']
  have h1 : 3 ^ Nat.log 3 (s - 1) ≤ s - 1:=Nat.pow_log_le_self 3 (by omega)
  omega
lemma b6 {s1 s2 : ℕ} (hle : s1 ≤ s2) : pow3CeilExp s1 ≤ pow3CeilExp s2:=by
 unfold pow3CeilExp
 split_ifs with h1 h2
 . exact le_refl 0
 . exact Nat.zero_le _
 . omega
 . exact aR (Nat.log_mono_right (by omega)) 1
structure BigIntEngine where
 L : Bool->ℕ
 C : ℕ
 c : Bool->ℕ->List Instr
 hlen : ∀ b x,(c b x).length=L b
 hspec : ∀ (op : Bool) (P : List Instr) (pc M B sb a la b lb o : ℕ) (r m : ℕ->ℕ),
  let V (f : ℕ->ℕ) p l:=∑ i ∈ Finset.range l,f (p+i)*B ^ i
  let D x y u v:=x+y ≤ u∨u+v ≤ x
  let s:=if op then lb else max la lb
  let k:=if s ≤ 1 then 0 else Nat.log 3 (s - 1)+1
  let sz:=(if op then 160 else 40)*3 ^ k+220
  let ol:=if op then lb else la+lb
  (∀ i (h : i < (c op pc).length),P[pc+i]?=some ((c op pc)[i]'h))->32 ≤ B->B ^ 4+1000 < M →
  r 1=0∧r 2=1∧r 3=2∧r 4=3∧r 5=B∧r 10=sb∧r 47=a∧r 48=la∧r 49=b∧r 50=lb∧r 51=o →
  (op=true->1 ≤ lb∧0 < V m b lb)->(∀ i < la,m (a+i) < B)∧(∀ i < lb,m (b+i) < B) →
  D sb sz a la∧D sb sz b lb∧D sb sz o ol →
  a+la+100 < M∧b+lb+100 < M∧o+ol+100 < M∧sb+sz+100 < M →
  ∃ t r' m',t ≤ C*(if op then la / lb+lb.log2+2 else 2)*5 ^ k ∧
  (step P M)^[t] ⟨pc,r,m,false⟩=⟨pc+L op,r',m',false⟩∧(∀ j < 52,r' j=r j) ∧
  (∀ x,(x < o∨o+ol ≤ x)->(x < sb∨sb+sz ≤ x)->m' x=m x) ∧
  (∀ i < ol,m' (o+i) < B)∧V m' o ol=if op then V m a la % V m b lb else V m a la*V m b lb
inductive EStmt where
 | basic (s : Stmt)
 | call (op : Bool)
 | seq (a b : EStmt)
 | ifLT (l r : ℕ) (thn els : EStmt)
 | whileLT (l r : ℕ) (body : EStmt)
def bA : List EStmt->EStmt
 | [] => .basic .nop
 | [s] => s
 | s :: rest => .seq s (bA rest)
def EStmt.len (L : Bool->ℕ) : EStmt->ℕ
 | .basic s => s.len
 | .call op => L op
 | .seq a b => a.len L+b.len L
 | .ifLT _ _ thn els => 2+els.len L+thn.len L
 | .whileLT _ _ body => 3+body.len L
def ecompile (L : Bool->ℕ) (c : Bool->ℕ->List Instr) (base : ℕ) : EStmt->List Instr
 | .basic s => aU base s
 | .call op => c op base
 | .seq a b => ecompile L c base a ++ ecompile L c (base+a.len L) b
 | .ifLT l r thn els =>
  let elsBase:=base+1
  let thnBase:=base+2+els.len L
  let endLabel:=thnBase+thn.len L
  [.jumpLT l r thnBase] ++ ecompile L c elsBase els ++ [.jump endLabel] ++ ecompile L c thnBase thn
 | .whileLT l r body =>
  let bodyBase:=base+2
  let endLabel:=base+3+body.len L
  [.jumpLT l r bodyBase,.jump endLabel] ++ ecompile L c bodyBase body ++ [.jump base]
lemma cS (eng : BigIntEngine) (base : ℕ) (s : EStmt) :
  (ecompile eng.L eng.c base s).length=s.len eng.L:=by
 induction s generalizing base with
 | basic s => exact d1 base s
 | call op => exact eng.hlen op base
 | seq a b iha ihb => simp [ecompile,EStmt.len,iha,ihb]
 | ifLT l r thn els iht ihe =>
   simp only [ecompile,EStmt.len,List.length_append,List.length_cons,List.length_nil,iht,ihe];omega
 | whileLT l r body ihb =>
   simp only [ecompile,EStmt.len,List.length_append,List.length_cons,List.length_nil,ihb];omega
def af (eng : BigIntEngine) (prog : List Instr) (M : ℕ) (base : ℕ) (s : EStmt)
  (st : State) (T : ℕ) (P : State->Prop) : Prop :=
 bV prog base (ecompile eng.L eng.c base s) →
  ∃ st' t,t ≤ T ∧
   (step prog M)^[t] ⟨base,st.reg,st.mem,false⟩=⟨base+s.len eng.L,st'.reg,st'.mem,false⟩ ∧
   P st'
lemma af.ofBasic {eng : BigIntEngine} {prog : List Instr} {M base T : ℕ} {s : Stmt} {st : State} {P : State->Prop}
  (h : ac M s st T P) : af eng prog M base (.basic s) st T P:=by
 intro hc
 obtain ⟨st',t,hev,ht,hp⟩:=h
 exact ⟨st',t,ht,fm hev prog base hc,hp⟩
lemma af.weaken {eng : BigIntEngine} {prog : List Instr} {M base T T' : ℕ} {s : EStmt} {st : State} {P Q : State->Prop}
  (h : af eng prog M base s st T P) (hT : T ≤ T') (hPQ : ∀ s',P s'->Q s') :
  af eng prog M base s st T' Q:=by
 intro hc
 obtain ⟨st',t,ht,hrun,hp⟩:=h hc
 exact ⟨st',t,le_trans ht hT,hrun,hPQ st' hp⟩
lemma af.seq {eng : BigIntEngine} {prog : List Instr} {M base T1 T2 : ℕ} {a b : EStmt} {st : State} {P Q : State->Prop}
  (h1 : af eng prog M base a st T1 P)
  (h2 : ∀ s',P s'->af eng prog M (base+a.len eng.L) b s' T2 Q) :
  af eng prog M base (.seq a b) st (T1+T2) Q:=by
 intro hc
 have hca : bV prog base (ecompile eng.L eng.c base a):=cd hc
 have hcb : bV prog (base+a.len eng.L) (ecompile eng.L eng.c (base+a.len eng.L) b):=by
  simpa [cS] using b9 hc
 obtain ⟨s1,t1,ht1,hr1,hp1⟩:=h1 hca
 obtain ⟨s2,t2,ht2,hr2,hq2⟩:=h2 s1 hp1 hcb
 refine ⟨s2,t1+t2,by omega,?_,hq2⟩
 rw [Nat.add_comm t1 t2,Function.iterate_add_apply,hr1,hr2,EStmt.len,Nat.add_assoc]
lemma af.ifLT_true {eng : BigIntEngine} {prog : List Instr} {M base l r T : ℕ} {thn els : EStmt}
  {st : State} {P : State->Prop} (hlt : st.reg l < st.reg r)
  (hthn : af eng prog M (base+2+els.len eng.L) thn st T P) :
  af eng prog M base (.ifLT l r thn els) st (1+T) P:=by
 intro hc
 have mY : prog[base]?=some (.jumpLT l r (base+2+els.len eng.L)):=by
  have h0:=bD hc (i:=0) (by simp [ecompile])
  simpa [ecompile] using h0
 have hct : bV prog (base+2+els.len eng.L) (ecompile eng.L eng.c (base+2+els.len eng.L) thn):=by
  have h1 : bV prog base (([.jumpLT l r (base+2+els.len eng.L)] ++
    ecompile eng.L eng.c (base+1) els ++ [.jump (base+2+els.len eng.L+thn.len eng.L)]) ++
    ecompile eng.L eng.c (base+2+els.len eng.L) thn):=by
   simpa [ecompile,List.append_assoc] using hc
  have h2:=b9 h1
  have hlen : ([Instr.jumpLT l r (base+2+els.len eng.L)] ++
    ecompile eng.L eng.c (base+1) els ++ [Instr.jump (base+2+els.len eng.L+thn.len eng.L)]).length =
    2+els.len eng.L:=by simp [cS];omega
  rw [hlen,← Nat.add_assoc] at h2;exact h2
 obtain ⟨st',t,ht,hrun,hp⟩:=hthn hct
 refine ⟨st',1+t,by omega,?_,hp⟩
 have hs1 : step prog M ⟨base,st.reg,st.mem,false⟩=⟨base+2+els.len eng.L,st.reg,st.mem,false⟩:=by
  simp [step,mY,hlt]
 rw [Nat.add_comm 1 t,Function.iterate_add_apply,Function.iterate_one,hs1,hrun]
 simp [EStmt.len,Nat.add_assoc]
lemma af.ifLT_false {eng : BigIntEngine} {prog : List Instr} {M base l r T : ℕ} {thn els : EStmt}
  {st : State} {P : State->Prop} (hge : st.reg r ≤ st.reg l)
  (hels : af eng prog M (base+1) els st T P) :
  af eng prog M base (.ifLT l r thn els) st (2+T) P:=by
 intro hc
 have mY : prog[base]?=some (.jumpLT l r (base+2+els.len eng.L)):=by
  have h0:=bD hc (i:=0) (by simp [ecompile])
  simpa [ecompile] using h0
 have hce : bV prog (base+1) (ecompile eng.L eng.c (base+1) els):=by
  have h1 : bV prog base ([.jumpLT l r (base+2+els.len eng.L)] ++
    (ecompile eng.L eng.c (base+1) els ++ ([.jump (base+2+els.len eng.L+thn.len eng.L)] ++
    ecompile eng.L eng.c (base+2+els.len eng.L) thn))):=by
   simpa [ecompile,List.append_assoc] using hc
  have h2:=b9 h1
  simp only [List.length_singleton] at h2
  exact cd h2
 have vs : prog[base+1+els.len eng.L]?=some (.jump (base+2+els.len eng.L+thn.len eng.L)):=by
  have h1 : bV prog base (([.jumpLT l r (base+2+els.len eng.L)] ++
    ecompile eng.L eng.c (base+1) els) ++ ([.jump (base+2+els.len eng.L+thn.len eng.L)] ++
    ecompile eng.L eng.c (base+2+els.len eng.L) thn)):=by
   simpa [ecompile,List.append_assoc] using hc
  have h2:=b9 h1
  have hlen : ([Instr.jumpLT l r (base+2+els.len eng.L)] ++
    ecompile eng.L eng.c (base+1) els).length=1+els.len eng.L:=by simp [cS];omega
  rw [hlen,← Nat.add_assoc] at h2
  simpa using bD h2 (i:=0) (by simp)
 obtain ⟨st',t,ht,hrun,hp⟩:=hels hce
 refine ⟨st',1+t+1,by omega,?_,hp⟩
 have hs1 : step prog M ⟨base,st.reg,st.mem,false⟩=⟨base+1,st.reg,st.mem,false⟩:=by
  simp [step,mY,not_lt.mpr hge]
 have hs2 : step prog M ⟨base+1+els.len eng.L,st'.reg,st'.mem,false⟩ =
   ⟨base+2+els.len eng.L+thn.len eng.L,st'.reg,st'.mem,false⟩:=by simp [step,vs]
 calc (step prog M)^[1+t+1] ⟨base,st.reg,st.mem,false⟩
   = step prog M ((step prog M)^[t] (step prog M ⟨base,st.reg,st.mem,false⟩)):=by
       rw [Function.iterate_succ_apply',Nat.add_comm 1 t,Function.iterate_add_apply,Function.iterate_one]
  _ = step prog M ((step prog M)^[t] ⟨base+1,st.reg,st.mem,false⟩):=by rw [hs1]
  _ = step prog M ⟨base+1+els.len eng.L,st'.reg,st'.mem,false⟩:=by rw [hrun]
  _ = ⟨base+2+els.len eng.L+thn.len eng.L,st'.reg,st'.mem,false⟩:=hs2
  _ = ⟨base+(2+els.len eng.L+thn.len eng.L),st'.reg,st'.mem,false⟩:=by simp [Nat.add_assoc]
lemma af.whileLT_done {eng : BigIntEngine} {prog : List Instr} {M base l r : ℕ} {body : EStmt}
  {st : State} {P : State->Prop} (hge : st.reg r ≤ st.reg l) (hp : P st) :
  af eng prog M base (.whileLT l r body) st 2 P:=by
 intro hc
 have h0:=bD hc (i:=0) (by simp [ecompile])
 have h1:=bD hc (i:=1) (by simp [ecompile])
 simp only [Nat.add_zero,ecompile,List.cons_append,List.getElem_cons_zero] at h0
 simp only [ecompile,List.cons_append,List.getElem_cons_succ,List.getElem_cons_zero] at h1
 refine ⟨st,2,le_refl _,?_,hp⟩
 have hs1 : step prog M ⟨base,st.reg,st.mem,false⟩=⟨base+1,st.reg,st.mem,false⟩:=by
  simp [step,h0,not_lt.mpr hge]
 have hs2 : step prog M ⟨base+1,st.reg,st.mem,false⟩=⟨base+(3+body.len eng.L),st.reg,st.mem,false⟩:=by
  simp [step,h1,Nat.add_assoc]
 change step prog M (step prog M ⟨base,st.reg,st.mem,false⟩)=_
 rw [hs1,hs2];rfl
lemma af.whileLT_step {eng : BigIntEngine} {prog : List Instr} {M base l r T1 T2 : ℕ} {body : EStmt}
  {st : State} {P Q : State->Prop} (hlt : st.reg l < st.reg r)
  (h1 : af eng prog M (base+2) body st T1 P)
  (h2 : ∀ s',P s'->af eng prog M base (.whileLT l r body) s' T2 Q) :
  af eng prog M base (.whileLT l r body) st (T1+2+T2) Q:=by
 intro hc
 have h0:=bD hc (i:=0) (by simp [ecompile])
 simp only [Nat.add_zero,ecompile,List.cons_append,List.getElem_cons_zero] at h0
 have hcb : bV prog (base+2) (ecompile eng.L eng.c (base+2) body):=by
  have h1' : bV prog base ([.jumpLT l r (base+2),.jump (base+3+body.len eng.L)] ++
    (ecompile eng.L eng.c (base+2) body ++ [.jump base])):=by
   simpa [ecompile,List.append_assoc] using hc
  exact cd (by simpa using b9 h1')
 have qu : prog[base+2+body.len eng.L]?=some (.jump base):=by
  have h1' : bV prog base (([.jumpLT l r (base+2),.jump (base+3+body.len eng.L)] ++
    ecompile eng.L eng.c (base+2) body) ++ [.jump base]):=by
   simpa [ecompile,List.append_assoc] using hc
  have h2':=b9 h1'
  have hlen : ([Instr.jumpLT l r (base+2),Instr.jump (base+3+body.len eng.L)] ++
    ecompile eng.L eng.c (base+2) body).length=2+body.len eng.L:=by simp [cS];omega
  rw [hlen,← Nat.add_assoc] at h2'
  simpa using bD h2' (i:=0) (by simp)
 obtain ⟨s1,t1,ht1,hr1,hp1⟩:=h1 hcb
 obtain ⟨s2,t2,ht2,hr2,hq2⟩:=h2 s1 hp1 hc
 refine ⟨s2,1+t1+1+t2,by omega,?_,hq2⟩
 have hs1 : step prog M ⟨base,st.reg,st.mem,false⟩=⟨base+2,st.reg,st.mem,false⟩:=by simp [step,h0,hlt]
 have hs2 : step prog M ⟨base+2+body.len eng.L,s1.reg,s1.mem,false⟩=⟨base,s1.reg,s1.mem,false⟩:=by
  simp [step,qu]
 calc (step prog M)^[1+t1+1+t2] ⟨base,st.reg,st.mem,false⟩
   = (step prog M)^[t2] (step prog M ((step prog M)^[t1] (step prog M ⟨base,st.reg,st.mem,false⟩))):=by
       rw [Nat.add_comm (1+t1+1) t2,Function.iterate_add_apply,Function.iterate_succ_apply',
        Nat.add_comm 1 t1,Function.iterate_add_apply,Function.iterate_one]
  _ = (step prog M)^[t2] (step prog M ((step prog M)^[t1] ⟨base+2,st.reg,st.mem,false⟩)):=by rw [hs1]
  _ = (step prog M)^[t2] (step prog M ⟨base+2+body.len eng.L,s1.reg,s1.mem,false⟩):=by rw [hr1]
  _ = (step prog M)^[t2] ⟨base,s1.reg,s1.mem,false⟩:=by rw [hs2]
  _ = ⟨base+(3+body.len eng.L),s2.reg,s2.mem,false⟩:=hr2
lemma af.call {eng : BigIntEngine} {prog : List Instr} {M B sb a la b lb o base : ℕ} {op : Bool} {st : State}
  (hB : 32 ≤ B) (hM4 : B ^ 4+1000 < M) (hstd : StdRegs B st)
  (hsb : st.reg az=sb)
  (ha : st.reg aH=a) (hla : st.reg aT=la)
  (hb : st.reg aI=b) (hlb : st.reg b0=lb) (ho : st.reg aQ=o)
  (hpos : op=true->1 ≤ lb∧0 < aS B st.mem b lb)
  (hva : aN B st.mem a la) (hvb : aN B st.mem b lb)
  (mU : sb+((if op then 160 else 40)*3 ^ pow3CeilExp (if op then lb else max la lb)+220) ≤ a∨a+la ≤ sb)
  (mH : sb+((if op then 160 else 40)*3 ^ pow3CeilExp (if op then lb else max la lb)+220) ≤ b∨b+lb ≤ sb)
  (md : sb+((if op then 160 else 40)*3 ^ pow3CeilExp (if op then lb else max la lb)+220) ≤ o ∨
   o+(if op then lb else la+lb) ≤ sb)
  (hMa : a+la+100 < M) (hMb : b+lb+100 < M)
  (hMo : o+(if op then lb else la+lb)+100 < M)
  (hMsb : sb+((if op then 160 else 40)*3 ^ pow3CeilExp (if op then lb else max la lb)+220)+100 < M) :
  let s:=if op then lb else max la lb
  let k:=pow3CeilExp s
  let sz:=(if op then 160 else 40)*3 ^ k+220
  let ol:=if op then lb else la+lb
  af eng prog M base (.call op) st (eng.C*(if op then la / lb+lb.log2+2 else 2)*5 ^ k) fun st' =>
   a5 52 st st' ∧
   (∀ x,(x < o∨o+ol ≤ x)->(x < sb∨sb+sz ≤ x)->st'.mem x=st.mem x) ∧
   aN B st'.mem o ol ∧
   aS B st'.mem o ol=if op then aS B st.mem a la % aS B st.mem b lb
    else aS B st.mem a la*aS B st.mem b lb:=by
 intro s k sz ol hc
 have hc' : ∀ i (h : i < (eng.c op base).length),prog[base+i]?=some (eng.c op base)[i]:=by
  simpa [bV,ecompile] using hc
 obtain ⟨t,r',m',ht,hrun,hreg,hmem,hv,hval⟩:=eng.hspec op prog base M B sb a la b lb o st.reg st.mem
  hc' hB hM4 ⟨hstd.z,hstd.one,hstd.two,hstd.three,hstd.base,hsb,ha,hla,hb,hlb,ho⟩
  hpos ⟨hva,hvb⟩ ⟨mU,mH,md⟩ ⟨hMa,hMb,hMo,hMsb⟩
 have hrun' : (step prog M)^[t] ⟨base,st.reg,st.mem,false⟩ =
   ⟨base+EStmt.len eng.L (.call op),r',m',false⟩:=by
  simpa [EStmt.len] using hrun
 exact ⟨⟨r',m'⟩,t,ht,hrun',hreg,hmem,hv,hval⟩
theorem eprogram_halt {eng : BigIntEngine} {M T : ℕ} {s : EStmt} {st0 : State} {P : State->Prop}
  (h : af eng (ecompile eng.L eng.c 0 s ++ [.halt]) M 0 s st0 T P) :
  let prog:=ecompile eng.L eng.c 0 s ++ [.halt]
  ∃ st1 t,t ≤ T ∧
   (step prog M)^[t+1] ⟨0,st0.reg,st0.mem,false⟩=⟨s.len eng.L,st1.reg,st1.mem,true⟩ ∧
   P st1:=by
 intro prog
 have hc : bV prog 0 (ecompile eng.L eng.c 0 s):=fk _ _
 obtain ⟨st1,t,ht,hrun,hp⟩:=h hc
 simp only [Nat.zero_add] at hrun
 have a1s : prog[s.len eng.L]?=some .halt:=by
  have hlen : (ecompile eng.L eng.c 0 s).length=s.len eng.L:=cS eng 0 s
  rw [show prog=ecompile eng.L eng.c 0 s ++ [.halt] from rfl,List.getElem?_append_right (by omega)]
  simp [hlen]
 refine ⟨st1,t,ht,?_,hp⟩
 rw [Function.iterate_succ_apply',hrun]
 simp [step,a1s]
lemma dg {α : Type*} (L : List α) (f g : α->ℕ) (h : ∀ x ∈ L,f x ≤ g x) :
  (L.map f).sum ≤ (L.map g).sum:=by
 induction L with
 | nil => simp
 | cons a rest ih =>
   simp only [List.map_cons,List.sum_cons]
   exact Nat.add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))
lemma cY {a b : ℕ} (_ha : 1 ≤ a) (hb : 1 ≤ b) :
  (a / b)*5 ^ pow3CeilExp b ≤ 3*5 ^ pow3CeilExp a:=by
 by_cases hlt : a < b
 . rw [Nat.div_eq_of_lt hlt,zero_mul];exact Nat.zero_le _
 .
  have hba : b ≤ a:=by omega
  set kb:=pow3CeilExp b
  set ka:=pow3CeilExp a
  have rU : kb ≤ ka:=b6 hba
  have h3kb : 3 ^ kb ≤ 3*b:=by
   have:=bI b
   rwa [max_eq_left hb] at this
  have a1I : a ≤ 3 ^ ka:=bS a
  have hmul : (a / b)*5 ^ kb*3 ^ kb ≤ (3*5 ^ ka)*3 ^ kb:=by
   calc (a / b)*5 ^ kb*3 ^ kb
     ≤ (a / b)*5 ^ kb*(3*b):=mL _ h3kb
    _ = 3*((a / b)*b)*5 ^ kb:=by ring
    _ ≤ 3*a*5 ^ kb:=mR _ (mL _ (Nat.div_mul_le_self a b))
    _ ≤ 3*3 ^ ka*5 ^ kb:=mR _ (mL _ a1I)
    _ = 3*(3 ^ kb*3 ^ (ka - kb))*5 ^ kb:=by rw [← pow_add,Nat.add_sub_of_le rU]
    _ ≤ 3*(3 ^ kb*5 ^ (ka - kb))*5 ^ kb :=
         mR _ (mL _ (mL _ (pL Z _)))
    _ = 3*(5 ^ kb*5 ^ (ka - kb))*3 ^ kb:=by ring
    _ = (3*5 ^ ka)*3 ^ kb:=by rw [← pow_add,Nat.add_sub_of_le rU]
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)
lemma ec {ι : Type*} (s : Finset ι) (f : ι->ℕ) (S : ℕ)
  (hsum : ∑ i ∈ s,max (f i) 1 ≤ S) :
  ∑ i ∈ s,5 ^ pow3CeilExp (f i) ≤ 5 ^ pow3CeilExp (3*S):=by
 apply f4 s (fun i => pow3CeilExp (f i)) (pow3CeilExp (3*S))
 calc ∑ i ∈ s,3 ^ pow3CeilExp (f i)
   ≤ ∑ i ∈ s,3*max (f i) 1:=Finset.sum_le_sum (fun i _ => bI (f i))
  _ = 3*∑ i ∈ s,max (f i) 1:=(Finset.mul_sum _ _ _).symm
  _ ≤ 3*S:=mL 3 hsum
  _ ≤ 3 ^ pow3CeilExp (3*S):=bS (3*S)
lemma be (q : ℕ) : q+1 ≤ 2 ^ q:=by
 induction q with
 | zero => simp
 | succ q ih => rw [pow_succ'];omega
lemma eH (m r : ℕ) (hr : 1 ≤ r) : (m+1) ^ r ≤ r ^ r*2 ^ m:=by
 set q:=m / r
 have a12 : m+1 ≤ r*(q+1):=by
  have h1 : r*q+m % r=m:=Nat.div_add_mod m r
  have h2 : m % r < r:=Nat.mod_lt m (by omega)
  rw [mul_add,mul_one];omega
 have yK : q+1 ≤ 2 ^ q:=be q
 have pD : m+1 ≤ r*2 ^ q:=le_trans a12 (mL r yK)
 calc (m+1) ^ r ≤ (r*2 ^ q) ^ r:=pL pD r
  _ = r ^ r*(2 ^ q) ^ r:=mul_pow r (2 ^ q) r
  _ = r ^ r*2 ^ (q*r):=by rw [← pow_mul]
  _ ≤ r ^ r*2 ^ m:=mL _ (pR Z (Nat.div_mul_le_self m r))
lemma subcubic_from_five_pow (T K e : ℕ) :
  ∃ A : ℕ,∀ n u : ℕ,
   u ≤ T*((n+2).log2+1) ^ e*5 ^ pow3CeilExp (K*(n+2) ^ 2*((n+2).log2+1) ^ 2) →
   u ^ 100 ≤ A*(n+2) ^ 299:=by
 set r:=20*e+59
 refine ⟨T ^ 100*(3*(K+1)) ^ 147*(r ^ r) ^ 5,fun n u hu => ?_⟩
 set L:=(n+2).log2+1
 set s:=K*(n+2) ^ 2*L ^ 2
 set k:=pow3CeilExp s
 have gM : 1 ≤ L:=by omega
 have yJ : 3 ^ k ≤ 3*(K+1)*(n+2) ^ 2*L ^ 2:=by
  have h1:=bI s
  have h2 : max s 1 ≤ (K+1)*(n+2) ^ 2*L ^ 2:=by
   have hpos : 1 ≤ (n+2) ^ 2*L ^ 2:=Nat.mul_pos (oP _ _ (by omega)) (oP _ _ (by omega))
   have hs : s ≤ (K+1)*(n+2) ^ 2*L ^ 2:=by
    dsimp only [s];nlinarith
   exact max_le hs (by nlinarith)
  calc 3 ^ k ≤ 3*max s 1:=h1
   _ ≤ 3*((K+1)*(n+2) ^ 2*L ^ 2):=mL 3 h2
   _ = 3*(K+1)*(n+2) ^ 2*L ^ 2:=by ring
 have y0 : (5 ^ k) ^ 100 ≤ (3*(K+1)) ^ 147*(n+2) ^ 294*L ^ 294:=by
  calc (5 ^ k) ^ 100 ≤ (3 ^ k) ^ 147:=dD k
   _ ≤ (3*(K+1)*(n+2) ^ 2*L ^ 2) ^ 147:=pL yJ 147
   _ = (3*(K+1)) ^ 147*(n+2) ^ 294*L ^ 294:=by
        rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
 have hLr : L ^ r ≤ r ^ r*(n+2):=by
  calc L ^ r ≤ r ^ r*2 ^ (n+2).log2:=eH (n+2).log2 r (by omega)
   _ ≤ r ^ r*(n+2):=mL _ (Nat.log2_self_le (by omega))
 have hL5r : L ^ (100*e+294) ≤ (r ^ r) ^ 5*(n+2) ^ 5:=by
  calc L ^ (100*e+294) ≤ L ^ (5*r):=pR gM (by omega)
   _ = (L ^ r) ^ 5:=by rw [mul_comm,pow_mul]
   _ ≤ (r ^ r*(n+2)) ^ 5:=pL hLr 5
   _ = (r ^ r) ^ 5*(n+2) ^ 5:=mul_pow _ _ 5
 calc u ^ 100
   ≤ (T*L ^ e*5 ^ k) ^ 100:=pL hu 100
  _ = T ^ 100*L ^ (100*e)*(5 ^ k) ^ 100:=by rw [mul_pow,mul_pow,← pow_mul,mul_comm e 100]
  _ ≤ T ^ 100*L ^ (100*e)*((3*(K+1)) ^ 147*(n+2) ^ 294*L ^ 294) :=
       mL _ y0
  _ = T ^ 100*(3*(K+1)) ^ 147*(n+2) ^ 294*(L ^ (100*e)*L ^ 294):=by
       simp only [mul_assoc,mul_left_comm,mul_comm]
  _ = T ^ 100*(3*(K+1)) ^ 147*(n+2) ^ 294*L ^ (100*e+294):=by rw [← pow_add]
  _ ≤ T ^ 100*(3*(K+1)) ^ 147*(n+2) ^ 294*((r ^ r) ^ 5*(n+2) ^ 5) :=
       mL _ hL5r
  _ = T ^ 100*(3*(K+1)) ^ 147*(r ^ r) ^ 5*((n+2) ^ 294*(n+2) ^ 5):=by
       simp only [mul_assoc,mul_left_comm,mul_comm]
  _ = T ^ 100*(3*(K+1)) ^ 147*(r ^ r) ^ 5*(n+2) ^ 299:=by rw [← pow_add]
def paramD (C : ℕ) : ℕ:=6*C+40
def bQ (C n : ℕ) : ℕ:=16*(n+2) ^ (C+1)
def paramS (C n : ℕ) : ℕ:=1000*(C+2) ^ 3*(n+2) ^ 5+10000
def e9 (C n : ℕ) : ℕ:=2 ^ (paramD C*((n+2).log2+1))
def bd (C n : ℕ) : ℕ:=C*((n+2).log2+1)+1
lemma d3 (C n : ℕ) : 32 ≤ bQ C n:=by
 unfold bQ
 have h1 : 2 ≤ (n+2) ^ (C+1):=by
  calc 2=2 ^ 1:=by simp
   _ ≤ (n+2) ^ 1:=pL (by omega) 1
   _ ≤ (n+2) ^ (C+1):=pR (by omega) (by omega)
 omega
lemma dB (C n : ℕ) : n ^ C < bQ C n:=by
 unfold bQ
 have h1 : n ^ C ≤ (n+2) ^ C:=pL (by omega) C
 have h2 : (n+2) ^ C ≤ (n+2) ^ (C+1):=pR (by omega) (by omega)
 have h3 : 1 ≤ (n+2) ^ (C+1):=oP _ _ (by omega)
 omega
lemma eT (m : ℕ) (hm : 2 ≤ m) : m.log2+1 ≤ m:=by
 by_contra hge
 have h1 : 2 ^ m.log2 ≤ m:=Nat.log2_self_le (by omega)
 have h2 : m+1 ≤ 2 ^ m:=be m
 have h3 : 2 ^ m ≤ 2 ^ m.log2:=pR Z (by omega)
 omega
lemma fq (C n : ℕ) : bd C n ≤ (C+1)*(n+2):=by
 unfold bd
 have h1 : (n+2).log2+1 ≤ n+2:=eT (n+2) (by omega)
 have h2 : C*((n+2).log2+1) ≤ C*(n+2):=mL C h1
 rw [add_mul,one_mul];omega
lemma cD (C n : ℕ) : (bQ C n) ^ 4+1000 < e9 C n:=by
 unfold bQ e9 paramD
 set t:=(n+2).log2+1
 have a1r : 2 ≤ t:=by
  have : 1 ≤ (n+2).log2:=by rw [Nat.le_log2 (by omega)];omega
  omega
 have kk : n+2 < 2 ^ t:=(Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
 have hB4 : (16*(n+2) ^ (C+1)) ^ 4=2 ^ 16*((n+2) ^ (4*C+4)):=by ring
 have h1 : (n+2) ^ (4*C+4) ≤ 2 ^ ((4*C+4)*t):=by
  rw [mul_comm (4*C+4) t,pow_mul]
  exact pL (le_of_lt kk) _
 have h2 : 2 ^ 16*2 ^ ((4*C+4)*t)=2 ^ (16+(4*C+4)*t):=(pow_add 2 _ _).symm
 have hexp : 16+(4*C+4)*t+1 ≤ (6*C+40)*t:=by nlinarith
 have h3 : 2 ^ (16+(4*C+4)*t)*2 ≤ 2 ^ ((6*C+40)*t):=by
  rw [← pow_succ];exact pR Z hexp
 have h4 : 1000 < 2 ^ (16+(4*C+4)*t):=by
  have h16 : 1000 < 2 ^ 16:=by norm_num
  have hle : 2 ^ 16 ≤ 2 ^ (16+(4*C+4)*t):=pR Z (by omega)
  omega
 have h5 : (16*(n+2) ^ (C+1)) ^ 4 ≤ 2 ^ (16+(4*C+4)*t):=by
  rw [hB4,← h2];exact mL _ h1
 omega
lemma dG (C : ℕ) : (C+2) ^ 2 ≤ 2 ^ (2*C+4):=by
 induction C with
 | zero => norm_num
 | succ k ih =>
  have h1 : (k+3) ^ 2 ≤ 4*(k+2) ^ 2:=by
   have : 4*(k+2) ^ 2=(k+3) ^ 2+(3*k ^ 2+10*k+7):=by ring
   omega
  calc (k+1+2) ^ 2=(k+3) ^ 2:=by ring
   _ ≤ 4*(k+2) ^ 2:=h1
   _ ≤ 4*2 ^ (2*k+4):=mL 4 ih
   _ = 2 ^ (2*(k+1)+4):=by rw [show 2*(k+1)+4=(2*k+4)+2 by omega,pow_add];ring
lemma cw (C n : ℕ) : 20*paramS C n+1000 < e9 C n:=by
 unfold paramS e9 paramD
 set t:=(n+2).log2+1
 have a1r : 2 ≤ t:=by
  have : 1 ≤ (n+2).log2:=by rw [Nat.le_log2 (by omega)];omega
  omega
 have kk : n+2 < 2 ^ t:=(Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
 have hn5 : (n+2) ^ 5 ≤ 2 ^ (5*t):=by
  rw [mul_comm 5 t,pow_mul];exact pL (le_of_lt kk) 5
 have hC3 : (C+2) ^ 3 ≤ 2 ^ (3*C+6):=by
  have hC2 : (C+2) ^ 2 ≤ 2 ^ (2*C+4):=dG C
  have hC1 : C+2 ≤ 2 ^ (C+2):=le_trans (Nat.le_succ _) (be (C+2))
  calc (C+2) ^ 3=(C+2) ^ 2*(C+2):=by ring
   _ ≤ 2 ^ (2*C+4)*2 ^ (C+2):=mM hC2 hC1
   _ = 2 ^ (3*C+6):=by rw [← pow_add];congr 1;omega
 have h20k : 20*1000*(C+2) ^ 3*(n+2) ^ 5 ≤ 2 ^ (15+(3*C+6)+5*t):=by
  calc 20*1000*(C+2) ^ 3*(n+2) ^ 5
    ≤ 2 ^ 15*2 ^ (3*C+6)*2 ^ (5*t) :=
        mM (mM (by norm_num) hC3) hn5
   _ = 2 ^ (15+(3*C+6)+5*t):=by rw [← pow_add,← pow_add]
 have hexp : 15+(3*C+6)+5*t+1 ≤ (6*C+40)*t:=by nlinarith
 have hbig : 2 ^ (15+(3*C+6)+5*t)*2 ≤ 2 ^ ((6*C+40)*t):=by
  rw [← pow_succ];exact pR Z hexp
 have hlow : 20*10000+1000 < 2 ^ (15+(3*C+6)+5*t):=by
  have h19 : 20*10000+1000 < 2 ^ 19:=by norm_num
  have hle : 2 ^ 19 ≤ 2 ^ (15+(3*C+6)+5*t):=pR Z (by omega)
  omega
 have gq : 20*(1000*(C+2) ^ 3*(n+2) ^ 5+10000)+1000 =
   20*1000*(C+2) ^ 3*(n+2) ^ 5+(20*10000+1000):=by ring
 rw [gq];omega
lemma eW : ∀ {a m g : ℕ},0 < a->a ∣ m->aF g a=aF (g % m) a:=by
 intro a
 induction a using Nat.strong_induction_on with
 | h a ih =>
  intro m g ha ham
  cases a with
  | zero => omega
  | succ k =>
   have hgcd : Nat.gcd (k+1) g=Nat.gcd (k+1) (g % m):=by
    obtain ⟨q,rfl⟩:=ham
    have hdm : g=(k+1)*(q*(g / ((k+1)*q)))+g % ((k+1)*q):=by
     have:=(Nat.div_add_mod g ((k+1)*q)).symm
     linarith [mul_assoc (k+1) q (g / ((k+1)*q))]
    conv_lhs => rw [hdm]
    rw [Nat.gcd_mul_left_add_right]
   unfold aF;dsimp only;rw [← hgcd]
   split_ifs with hle
   . rfl
   .
    have jK : 1 < Nat.gcd (k+1) g:=by omega
    have hlt : (k+1) / Nat.gcd (k+1) g < k+1:=Nat.div_lt_self (by omega) jK
    have hpos : 0 < (k+1) / Nat.gcd (k+1) g :=
     Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) (by omega)
    have hdvd : (k+1) / Nat.gcd (k+1) g ∣ m :=
     dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) ham
    exact ih _ hlt hpos hdvd
lemma fg {a g : ℕ} (ha : 0 < a) : aF g a=aF (g % a) a :=
 eW ha (dvd_refl a)
lemma eJ {A B : List ℕ} {bound : ℕ}
  (hA : ∀ x ∈ A,x ≤ bound) (hB : ∀ x ∈ B,x ≤ bound) :
  ∀ x ∈ b7 A B,x ≤ bound:=by
 intro x hx
 simp only [b7,List.mem_append,List.mem_flatMap,List.mem_filter,List.mem_map,
  decide_eq_true_eq] at hx
 rcases hx with (⟨⟨a,ha,rfl⟩,hgt⟩ | ⟨⟨b,hb,rfl⟩,hgt⟩) | ⟨b,hb,⟨a,ha,rfl⟩,hgt⟩
 .
  have qW : 0 < a:=by
   by_contra h0;have : a=0:=by omega
   subst this;simp [aF] at hgt
  exact le_trans (Nat.le_of_dvd qW (bX a B.prod)) (hA a ha)
 .
  have zs : 0 < b:=by
   by_contra h0;have : b=0:=by omega
   subst this;simp [aF] at hgt
  exact le_trans (Nat.le_of_dvd zs (bX b A.prod)) (hB b hb)
 .
  by_cases ha0 : a=0
  . subst ha0;simpa using hB b hb
  . exact le_trans (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left a b)) (hA a ha)
lemma ek {G : List ℕ} (hge : ∀ g ∈ G,2 ≤ g) : 2 ^ G.length ≤ G.prod:=by
 induction G with
 | nil => simp
 | cons a rest ih =>
  simp only [List.length_cons,pow_succ',List.prod_cons]
  exact mM (hge a (by simp)) (ih (fun x hx => hge x (by simp [hx])))
lemma d8 {C n k : ℕ} {G : List ℕ}
  (hge : ∀ g ∈ G,2 ≤ g) (kI : G.prod ≤ (n ^ C) ^ k) :
  G.length ≤ k*bd C n:=by
 have h1 : 2 ^ G.length ≤ (n ^ C) ^ k:=le_trans (ek hge) kI
 have kk : n < 2 ^ ((n+2).log2+1):=by
  have:=(Nat.log2_lt (by omega : n+2≠0)).mp (Nat.lt_succ_self _)
  omega
 have h2 : (n ^ C) ^ k ≤ 2 ^ (k*(C*((n+2).log2+1))):=by
  calc (n ^ C) ^ k=n ^ (C*k):=(pow_mul n C k).symm
   _ ≤ (2 ^ ((n+2).log2+1)) ^ (C*k):=pL (le_of_lt kk) _
   _ = 2 ^ (k*(C*((n+2).log2+1))):=by rw [← pow_mul];congr 1;ring
 have h3 : 2 ^ G.length ≤ 2 ^ (k*(C*((n+2).log2+1))):=le_trans h1 h2
 have h4 : G.length ≤ k*(C*((n+2).log2+1)) :=
  (Nat.pow_le_pow_iff_right (Z : 1 < 2)).mp h3
 unfold bd
 calc G.length ≤ k*(C*((n+2).log2+1)):=h4
  _ ≤ k*(C*((n+2).log2+1)+1):=mL k (Nat.le_add_right _ 1)
lemma cT {L : List (List ℕ)} {bound P : ℕ}
  (hB : ∀ G ∈ L,aJ G)
  (p9 : ∀ G ∈ L,∀ g ∈ G,g ≤ bound)
  (kI : ∀ G ∈ L,G.prod ≤ P) :
  (∀ G ∈ aj L,∀ g ∈ G,g ≤ bound) ∧
  (∀ G ∈ aj L,G.prod ≤ P*P):=by
 match L with
 | [] => simp [aj]
 | [A] =>
   refine ⟨by simpa [aj] using p9,?_⟩
   intro G hG
   simp only [aj,List.mem_singleton] at hG;subst hG
   have hA:=kI G (by simp)
   have hpos : 0 < G.prod:=List.prod_pos (fun x hx => by have:=(hB G (by simp)).2.1 x hx;omega)
   have hP : 1 ≤ P:=by omega
   calc G.prod ≤ P:=hA
    _ = P*1:=(mul_one P).symm
    _ ≤ P*P:=mL P hP
 | A :: B :: rest =>
   have hAB:=et (hB A (by simp)) (hB B (by simp))
   have hrest:=cT (L:=rest) (fun G hG => hB G (by simp [hG]))
    (fun G hG => p9 G (by simp [hG])) (fun G hG => kI G (by simp [hG]))
   refine ⟨?_,?_⟩
   .
    intro G hG
    simp only [aj,List.mem_cons] at hG
    rcases hG with rfl | hG
    . exact eJ (p9 A (by simp)) (p9 B (by simp))
    . exact hrest.1 G hG
   .
    intro G hG
    simp only [aj,List.mem_cons] at hG
    rcases hG with rfl | hG
    .
     have hpos : 0 < A.prod*B.prod:=by
      have hpa : 0 < A.prod:=List.prod_pos (fun x hx => by have:=(hB A (by simp)).2.1 x hx;omega)
      have hpb : 0 < B.prod:=List.prod_pos (fun x hx => by have:=(hB B (by simp)).2.1 x hx;omega)
      exact Nat.mul_pos hpa hpb
     exact le_trans (Nat.le_of_dvd hpos hAB.2.2) (mM (kI A (by simp)) (kI B (by simp)))
    . exact hrest.2 G hG
lemma cq {C n : ℕ} {w : Fin n->Fin n->ℕ} (hV : ValidInput C w) :
  ∀ r ≤ a6 (n*n),
   let L:=(aj^[r]) (ae n w)
   L.length=2 ^ (a6 (n*n) - r) ∧
   (∀ G ∈ L,aJ G∧(∀ g ∈ G,g ≤ n ^ C)∧G.prod ≤ (max (n ^ C) 1) ^ (2 ^ r) ∧
    G.length ≤ 2 ^ r*bd C n) ∧
   (L.map List.length).sum ≤ 2 ^ a6 (n*n)*bd C n:=by
 intro r
 induction r with
 | zero =>
   intro _
   dsimp only [Function.iterate_zero,id_eq]
   have hlen : (ae n w).length=2 ^ a6 (n*n):=by simp [ae]
   have hG : ∀ G ∈ ae n w,aJ G∧(∀ g ∈ G,g ≤ n ^ C) ∧
     G.prod ≤ (max (n ^ C) 1) ^ 1∧G.length ≤ 1*bd C n:=by
    intro G hG
    simp only [ae,List.mem_map,List.mem_range] at hG
    rcases hG with ⟨k,_,rfl⟩
    have hwk : (bf n w).getD k 0 ≤ n ^ C:=by
     by_cases hk : k < (bf n w).length
     .
      rw [ca] at hk
      have jN : 0 < n:=by
       by_cases hn0 : n=0
       . subst hn0;simp at hk
       . omega
      have hi : k / n < n:=Nat.div_lt_of_lt_mul hk
      have hj : k % n < n:=Nat.mod_lt k jN
      have heq : k=(k / n)*n+k % n:=by rw [mul_comm];exact (Nat.div_add_mod k n).symm
      rw [heq]
      have:=dh n w ⟨k / n,hi⟩ ⟨k % n,hj⟩
      dsimp only at this;rw [this];exact hV.2.2 _ _
     . rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)];simp
    split_ifs with hgt
    .
     refine ⟨⟨by simp,fun g hg => by simp only [List.mem_singleton] at hg;omega,
      fun g1 h1 g2 h2 hne => by simp only [List.mem_singleton] at h1 h2;omega⟩,
      fun g hg => by simp only [List.mem_singleton] at hg;subst hg;exact hwk,
      by simp only [List.prod_cons,List.prod_nil,mul_one,pow_one];exact le_trans hwk (le_max_left _ _),
      by simp only [List.length_singleton,one_mul,bd];omega⟩
    . refine ⟨⟨by simp,by simp,by simp⟩,by simp,by simp,by simp⟩
   refine ⟨by simpa using hlen,by simpa using hG,?_⟩
   calc ((ae n w).map List.length).sum
     ≤ ((ae n w).map (fun _ => bd C n)).sum :=
         dg _ _ _ (fun G hGm => by simpa using (hG G hGm).2.2.2)
    _ = (ae n w).length*bd C n:=by simp [List.map_const']
    _ = 2 ^ a6 (n*n)*bd C n:=by rw [hlen]
 | succ r ih =>
   intro hr
   obtain ⟨hlen,hinv,_⟩:=ih (by omega)
   set L:=(aj^[r]) (ae n w)
   have a14 : (aj^[r+1]) (ae n w)=aj L :=
    Function.iterate_succ_apply' aj r (ae n w)
   rw [a14]
   have hlen' : (aj L).length=2 ^ (a6 (n*n) - (r+1)):=by
    rw [dp,hlen]
    have hsub : a6 (n*n) - r=(a6 (n*n) - (r+1))+1:=by omega
    rw [hsub,pow_succ'];omega
   have hbas : ∀ G ∈ aj L,aJ G :=
    (dH (fun G hG => (hinv G hG).1)).1
   have hep:=cT (fun G hG => (hinv G hG).1)
    (fun G hG => (hinv G hG).2.1) (fun G hG => (hinv G hG).2.2.1)
   have hG' : ∀ G ∈ aj L,aJ G∧(∀ g ∈ G,g ≤ n ^ C) ∧
     G.prod ≤ (max (n ^ C) 1) ^ (2 ^ (r+1))∧G.length ≤ 2 ^ (r+1)*bd C n:=by
    intro G hG
    have hb:=hbas G hG
    have he:=hep.1 G hG
    have hp : G.prod ≤ (max (n ^ C) 1) ^ (2 ^ (r+1)):=by
     have h1:=hep.2 G hG
     rw [← pow_add,← two_mul,← pow_succ'] at h1
     exact h1
    have a0L : G.length ≤ 2 ^ (r+1)*bd C n:=by
     by_cases hn0 : n ^ C=0
     .
      have a2m : G=[]:=by
       cases G with
       | nil => rfl
       | cons x xs => have:=hb.2.1 x (by simp);have:=he x (by simp);omega
      simp [a2m]
     .
      have hmax : max (n ^ C) 1=n ^ C:=max_eq_left (by omega)
      rw [hmax] at hp
      exact d8 hb.2.1 hp
    exact ⟨hb,he,hp,a0L⟩
   refine ⟨hlen',hG',?_⟩
   calc ((aj L).map List.length).sum
     ≤ ((aj L).map (fun _ => 2 ^ (r+1)*bd C n)).sum :=
         dg _ _ _ (fun G hGm => (hG' G hGm).2.2.2)
    _ = (aj L).length*(2 ^ (r+1)*bd C n):=by simp [List.map_const']
    _ = (2 ^ (a6 (n*n) - (r+1))*2 ^ (r+1))*bd C n:=by rw [hlen'];ring
    _ = 2 ^ a6 (n*n)*bd C n:=by rw [← pow_add,Nat.sub_add_cancel hr]
def bY (A : List ℕ) (i : ℕ) : ℕ :=
 if h : i < A.length then A[i] else 1
def aY (A : List ℕ) : ℕ->ℕ->ℕ
 | 0,u => bY A u
 | l+1,u => aY A l (2*u)*aY A l (2*u+1)
lemma cx (A : List ℕ) (i : ℕ) (h : i < A.length) : bY A i=A.getD i 0:=by
 simp [bY,h,List.getD_eq_getElem?_getD]
lemma f2 {A : List ℕ} (hpos : ∀ a ∈ A,0 < a) : ∀ l u,0 < aY A l u:=by
 intro l
 induction l with
 | zero =>
  intro u;unfold aY bY;split_ifs with h
  . exact hpos _ (List.getElem_mem h)
  . decide
 | succ l ih => intro u;exact Nat.mul_pos (ih (2*u)) (ih (2*u+1))
lemma dd (A : List ℕ) :
  ∀ l u,aY A l u=((List.range (2 ^ l)).map (fun i => bY A (u*2 ^ l+i))).prod:=by
 intro l
 induction l with
 | zero => intro u;simp [aY]
 | succ l ih =>
   intro u
   rw [aY,ih (2*u),ih (2*u+1),pow_succ',two_mul (2 ^ l),List.range_add,
    List.map_append,List.prod_append]
   congr 1
   .
    congr 1;apply List.map_congr_left;intro i _
    congr 1;ring
   .
    congr 1;rw [List.map_map];apply List.map_congr_left;intro i _
    simp only [Function.comp_apply];congr 1;ring
lemma fb (A : List ℕ) (l u : ℕ) : aY A l (2*u) ∣ aY A (l+1) u :=
 dvd_mul_right _ _
lemma f6 (A : List ℕ) (l u : ℕ) : aY A l (2*u+1) ∣ aY A (l+1) u :=
 dvd_mul_left _ _
lemma dq {L : List ℕ} {y : ℕ} (h : ∀ x ∈ L,x.Coprime y) : L.prod.Coprime y:=by
 induction L with
 | nil => simp
 | cons a rest ih =>
  rw [List.prod_cons]
  exact (h a (by simp)).mul_left (ih (fun x hx => h x (by simp [hx])))
lemma eg {L : List ℕ} {x : ℕ} (h : ∀ y ∈ L,x.Coprime y) : x.Coprime L.prod :=
 (dq (fun y hy => (h y hy).symm)).symm
lemma ep {A : List ℕ} (hA : aJ A) (l u1 u2 : ℕ) (hne : u1≠u2) :
  (aY A l u1).Coprime (aY A l u2):=by
 rw [dd,dd]
 apply dq
 intro x hx
 apply eg
 intro y hy
 simp only [List.mem_map,List.mem_range] at hx hy
 rcases hx with ⟨i1,hi1,rfl⟩
 rcases hy with ⟨i2,hi2,rfl⟩
 unfold bY
 split_ifs with h1 h2
 .
  have w0 : u1*2 ^ l+i1≠u2*2 ^ l+i2:=by
   intro heq
   have hdiv : (2 ^ l*u1+i1) / 2 ^ l=(2 ^ l*u2+i2) / 2 ^ l:=by
    rw [mul_comm (2 ^ l) u1,mul_comm (2 ^ l) u2,heq]
   have hpos : 0 < 2 ^ l:=by positivity
   rw [Nat.mul_add_div hpos,Nat.div_eq_of_lt hi1,Nat.add_zero,
     Nat.mul_add_div hpos,Nat.div_eq_of_lt hi2,Nat.add_zero] at hdiv
   exact hne hdiv
  have wz : A[u1*2 ^ l+i1]≠A[u2*2 ^ l+i2]:=by
   intro heq
   have hinj:=List.nodup_iff_injective_getElem.mp hA.1
   have:=congrArg Fin.val (@hinj ⟨_,h1⟩ ⟨_,h2⟩ heq)
   exact w0 this
  exact hA.2.2 _ (List.getElem_mem h1) _ (List.getElem_mem h2) wz
 . exact Nat.coprime_one_right _
 . exact Nat.coprime_one_left _
 . exact Nat.coprime_one_left _
def ap (A Q : List ℕ) (hA lvl : ℕ) : List (ℕ × ℕ) :=
 (List.range (2 ^ (hA - lvl))).flatMap fun u =>
  ((List.range Q.length).filter fun j =>
   decide (1 < Q.getD j 0∧(lvl=hA∨1 < Nat.gcd (aY A lvl u) (Q.getD j 0)))).map fun j => (u,j)
lemma f0 (A Q : List ℕ) (hA : ℕ) :
  ap A Q hA hA =
   ((List.range Q.length).filter (fun j => decide (1 < Q.getD j 0))).map (fun j => (0,j)):=by
 simp [ap]
lemma f3 {A Q : List ℕ} {hA lvl : ℕ} (hlvl : lvl < hA) :
  ap A Q hA lvl =
   (List.range (2 ^ (hA - (lvl+1)))).flatMap fun u =>
    let grp:=(List.range Q.length).filter fun j =>
     decide (1 < Q.getD j 0∧(lvl+1=hA∨1 < Nat.gcd (aY A (lvl+1) u) (Q.getD j 0)))
    (grp.filter fun j => decide (1 < Nat.gcd (aY A lvl (2*u)) (Q.getD j 0))).map (fun j => (2*u,j)) ++
    (grp.filter fun j => decide (1 < Nat.gcd (aY A lvl (2*u+1)) (Q.getD j 0))).map (fun j => (2*u+1,j)):=by
 have hsub : hA - lvl=(hA - (lvl+1))+1:=by omega
 unfold ap
 rw [hsub,pow_succ]
 set N:=2 ^ (hA - (lvl+1))
 set f:=fun w => ((List.range Q.length).filter fun j =>
  decide (1 < Q.getD j 0∧(lvl=hA∨1 < Nat.gcd (aY A lvl w) (Q.getD j 0)))).map fun j => (w,j)
 have zE : ∀ k,(List.range (k*2)).flatMap f=(List.range k).flatMap (fun u => f (2*u) ++ f (2*u+1)):=by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,List.range_add,List.flatMap_append,ih]
    conv_rhs => rw [List.range_succ,List.flatMap_append]
    congr 1
    simp [show k*2=2*k by ring,List.range_succ]
 change (List.range (N*2)).flatMap f=_
 rw [zE N]
 congr 1;funext u
 have hne : lvl≠hA:=by omega
 dsimp only [f]
 congr 1
 .
  congr 1;rw [List.filter_filter];apply List.filter_congr;intro j _
  rw [Bool.eq_iff_iff];simp only [Bool.and_eq_true,decide_eq_true_eq,hne,false_or]
  constructor
  .
   rintro ⟨hq,hg⟩
   have hdvd : Nat.gcd (aY A lvl (2*u)) (Q.getD j 0) ∣ Nat.gcd (aY A (lvl+1) u) (Q.getD j 0) :=
    Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (fb A lvl u)) (Nat.gcd_dvd_right _ _)
   have hpos : 0 < Nat.gcd (aY A (lvl+1) u) (Q.getD j 0):=Nat.gcd_pos_of_pos_right _ (by omega)
   exact ⟨hg,hq,Or.inr (lt_of_lt_of_le hg (Nat.le_of_dvd hpos hdvd))⟩
  . rintro ⟨hg,hq,_⟩;exact ⟨hq,hg⟩
 .
  congr 1;rw [List.filter_filter];apply List.filter_congr;intro j _
  rw [Bool.eq_iff_iff];simp only [Bool.and_eq_true,decide_eq_true_eq,hne,false_or]
  constructor
  .
   rintro ⟨hq,hg⟩
   have hdvd : Nat.gcd (aY A lvl (2*u+1)) (Q.getD j 0) ∣ Nat.gcd (aY A (lvl+1) u) (Q.getD j 0) :=
    Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (f6 A lvl u)) (Nat.gcd_dvd_right _ _)
   have hpos : 0 < Nat.gcd (aY A (lvl+1) u) (Q.getD j 0):=Nat.gcd_pos_of_pos_right _ (by omega)
   exact ⟨hg,hq,Or.inr (lt_of_lt_of_le hg (Nat.le_of_dvd hpos hdvd))⟩
  . rintro ⟨hg,hq,_⟩;exact ⟨hq,hg⟩
lemma ev {C n : ℕ} {A : List ℕ} (hA : aJ A)
  {l N q : ℕ} (yt : 0 < q) (zT : q ≤ n ^ C) :
  ((List.range N).filter (fun u => decide (1 < Nat.gcd (aY A l u) q))).length ≤ bd C n:=by
 set us:=(List.range N).filter (fun u => decide (1 < Nat.gcd (aY A l u) q))
 set gs:=us.map (fun u => Nat.gcd (aY A l u) q)
 have hge : ∀ g ∈ gs,2 ≤ g:=by
  intro g hg
  simp only [gs,us,List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq] at hg
  rcases hg with ⟨u,⟨_,hgt⟩,rfl⟩;omega
 have hpw : gs.Pairwise Nat.Coprime:=by
  dsimp only [gs]
  rw [List.pairwise_map]
  have yb : us.Nodup:=(List.nodup_range).filter _
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hlt
  have hne : us[i]≠us[j]:=by
   intro heq
   have hinj:=List.nodup_iff_injective_getElem.mp yb
   have:=congrArg Fin.val (@hinj ⟨i,hi⟩ ⟨j,hj⟩ heq)
   dsimp only at this;omega
  exact ((ep hA l us[i] us[j] hne).coprime_dvd_left (Nat.gcd_dvd_left _ _)).coprime_dvd_right
   (Nat.gcd_dvd_left _ _)
 have yU : gs.Nodup:=(cf hge hpw).1
 have vT : ∀ g1 ∈ gs,∀ g2 ∈ gs,g1≠g2->g1.Coprime g2:=(cf hge hpw).2.2
 have hdvd : gs.prod ∣ q:=bU yU vT (fun g hg => by
  simp only [gs,List.mem_map] at hg
  rcases hg with ⟨u,_,rfl⟩;exact Nat.gcd_dvd_right _ _)
 have u6 : gs.prod ≤ (n ^ C) ^ 1:=by
  rw [pow_one];exact le_trans (Nat.le_of_dvd yt hdvd) zT
 have hlen:=d8 hge u6
 simpa [gs] using hlen
lemma ew (U J : ℕ) (P : ℕ->ℕ->Bool) :
  ((List.range U).map (fun u => ((List.range J).filter (fun j => P u j)).length)).sum =
  ((List.range J).map (fun j => ((List.range U).filter (fun u => P u j)).length)).sum:=by
 induction U with
 | zero => simp
 | succ U ih =>
   rw [List.range_succ,List.map_append,List.sum_append,ih]
   simp only [List.map_singleton,List.sum_singleton]
   clear ih
   induction J with
   | zero => simp
   | succ J ihJ =>
    rw [List.range_succ (n:=J),List.map_append,List.sum_append,List.filter_append,List.length_append,
     List.map_append,List.sum_append]
    simp only [List.map_singleton,List.sum_singleton]
    rw [List.filter_append,List.length_append]
    simp only [List.filter_cons,List.filter_nil]
    cases hP : P U J
    . simp only [hP,Bool.false_eq_true,↓reduceIte,List.length_nil];omega
    . simp only [hP,↓reduceIte,List.length_cons,List.length_nil];omega
lemma cz {C n : ℕ} {A Q : List ℕ} (hA : aJ A)
  (hQ : ∀ q ∈ Q,q ≤ n ^ C) {gb lvl : ℕ} (_hlvl : lvl ≤ gb) :
  (ap A Q gb lvl).length ≤ Q.length*bd C n:=by
 unfold ap
 rw [List.length_flatMap]
 have h1 : ((List.range (2 ^ (gb - lvl))).map (fun u =>
   (((List.range Q.length).filter (fun j =>
    decide (1 < Q.getD j 0∧(lvl=gb∨1 < Nat.gcd (aY A lvl u) (Q.getD j 0))))).map
     (fun j => (u,j))).length)).sum =
   ((List.range Q.length).map (fun j =>
    ((List.range (2 ^ (gb - lvl))).filter (fun u =>
     decide (1 < Q.getD j 0∧(lvl=gb∨1 < Nat.gcd (aY A lvl u) (Q.getD j 0))))).length)).sum:=by
  simpa [List.length_map] using ew (2 ^ (gb - lvl)) Q.length (fun u j =>
   decide (1 < Q.getD j 0∧(lvl=gb∨1 < Nat.gcd (aY A lvl u) (Q.getD j 0))))
 rw [h1]
 have gj : ∀ j ∈ List.range Q.length,
   ((List.range (2 ^ (gb - lvl))).filter (fun u =>
    decide (1 < Q.getD j 0∧(lvl=gb∨1 < Nat.gcd (aY A lvl u) (Q.getD j 0))))).length ≤ bd C n:=by
  intro j hj
  have gP : j < Q.length:=List.mem_range.mp hj
  by_cases hq1 : 1 < Q.getD j 0
  .
   by_cases heq : lvl=gb
   .
    subst heq;simp only [Nat.sub_self,pow_zero]
    calc ((List.range 1).filter _).length ≤ (List.range 1).length:=List.length_filter_le _ _
     _ = 1:=by simp
     _ ≤ bd C n:=by unfold bd;omega
   .
    have mZ : Q.getD j 0 ∈ Q:=by
     rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem gP,Option.getD_some]
     exact List.getElem_mem gP
    have a2k : (List.range (2 ^ (gb - lvl))).filter (fun u =>
      decide (1 < Q.getD j 0∧(lvl=gb∨1 < Nat.gcd (aY A lvl u) (Q.getD j 0)))) =
      (List.range (2 ^ (gb - lvl))).filter (fun u => decide (1 < Nat.gcd (aY A lvl u) (Q.getD j 0))):=by
     apply List.filter_congr;intro u _
     rw [Bool.eq_iff_iff];simp only [decide_eq_true_eq,hq1,true_and,heq,false_or]
    rw [a2k]
    exact ev hA (by omega) (hQ _ mZ)
  .
   have hnil : (List.range (2 ^ (gb - lvl))).filter (fun u =>
     decide (1 < Q.getD j 0∧(lvl=gb∨1 < Nat.gcd (aY A lvl u) (Q.getD j 0))))=[]:=by
    rw [List.filter_eq_nil_iff];intro u _;simp only [decide_eq_true_eq,hq1,false_and,not_false_eq_true]
   rw [hnil];simp
 calc ((List.range Q.length).map _).sum
   ≤ ((List.range Q.length).map (fun _ => bd C n)).sum :=
       dg _ _ _ gj
  _ = Q.length*bd C n:=by simp [List.map_const']
def a7 (hits : List (ℕ × ℕ)) (j : ℕ) : List ℕ :=
 (hits.filter (fun p => p.1 == j)).map Prod.snd
def an (A Q : List ℕ) : List (ℕ × ℕ) :=
 (List.range A.length).flatMap fun i =>
  ((List.range Q.length).filter fun j =>
   decide (1 < Q.getD j 0∧1 < Nat.gcd (A.getD i 0) (Q.getD j 0))).map fun j =>
    (j,Nat.gcd (A.getD i 0) (Q.getD j 0))
lemma bw {A Q : List ℕ} {hA : ℕ} (hle : A.length ≤ 2 ^ hA) :
  ((ap A Q hA 0).filter (fun p => decide (1 < Nat.gcd (bY A p.1) (Q.getD p.2 0)))).map
   (fun p => (p.2,Nat.gcd (bY A p.1) (Q.getD p.2 0)))=an A Q:=by
 unfold ap an
 simp only [Nat.sub_zero,List.filter_flatMap,List.map_flatMap]
 have gq : 2 ^ hA=A.length+(2 ^ hA - A.length):=by omega
 rw [gq,List.range_add,List.flatMap_append]
 have a0h : ((List.range (2 ^ hA - A.length)).map (fun i => A.length+i)).flatMap
   (fun u => ((((List.range Q.length).filter fun j =>
    decide (1 < Q.getD j 0∧(0=hA∨1 < Nat.gcd (aY A 0 u) (Q.getD j 0)))).map
     fun j => (u,j)).filter fun p => decide (1 < Nat.gcd (bY A p.1) (Q.getD p.2 0))).map
     fun p => (p.2,Nat.gcd (bY A p.1) (Q.getD p.2 0)))=[]:=by
  rw [List.flatMap_eq_nil_iff]
  intro u hu
  simp only [List.mem_map,List.mem_range] at hu
  rcases hu with ⟨k,_,rfl⟩
  rw [List.map_eq_nil_iff,List.filter_eq_nil_iff]
  intro p hp
  simp only [List.mem_map] at hp
  rcases hp with ⟨j,_,rfl⟩
  simp only [bY,show ¬ (A.length+k < A.length) by omega,↓reduceDIte,Nat.gcd_one_left]
  decide
 rw [a0h,List.append_nil]
 apply List.flatMap_congr
 intro i hi
 have uy : i < A.length:=List.mem_range.mp hi
 rw [List.filter_map,List.map_map,List.filter_filter]
 have mJ : bY A i=A.getD i 0:=cx A i uy
 have a1q : aY A 0 i=A.getD i 0:=by simpa [aY] using mJ
 have uQ : (List.range Q.length).filter (fun a =>
   ((fun p : ℕ × ℕ => decide (1 < Nat.gcd (bY A p.1) (Q.getD p.2 0))) ∘ fun j => (i,j)) a &&
   decide (1 < Q.getD a 0∧(0=hA∨1 < Nat.gcd (aY A 0 i) (Q.getD a 0)))) =
   (List.range Q.length).filter (fun j => decide (1 < Q.getD j 0∧1 < Nat.gcd (A.getD i 0) (Q.getD j 0))):=by
  apply List.filter_congr;intro j _
  rw [Bool.eq_iff_iff];simp only [Function.comp_apply,a1q,mJ,Bool.and_eq_true,decide_eq_true_eq]
  tauto
 rw [uQ]
 apply List.map_congr_left
 intro j _;simp [mJ]
lemma dk (A Q : List ℕ) {j : ℕ} (hj : j < Q.length) :
  a7 (an A Q) j =
   if 1 < Q.getD j 0 then (A.map (fun a => Nat.gcd a (Q.getD j 0))).filter (fun g => 1 < g) else []:=by
 unfold a7 an
 rw [List.filter_flatMap,List.map_flatMap]
 have gr : ∀ i ∈ List.range A.length,
   ((((List.range Q.length).filter (fun j' =>
     decide (1 < Q.getD j' 0∧1 < Nat.gcd (A.getD i 0) (Q.getD j' 0)))).map
     (fun j' => (j',Nat.gcd (A.getD i 0) (Q.getD j' 0)))).filter
     (fun p => p.1 == j)).map Prod.snd =
   if 1 < Q.getD j 0∧1 < Nat.gcd (A.getD i 0) (Q.getD j 0) then [Nat.gcd (A.getD i 0) (Q.getD j 0)] else []:=by
  intro i _
  rw [List.filter_map,List.map_map,List.filter_filter]
  have uQ : (List.range Q.length).filter (fun a =>
    ((fun p : ℕ × ℕ => p.1 == j) ∘ fun j' => (j',Nat.gcd (A.getD i 0) (Q.getD j' 0))) a &&
    decide (1 < Q.getD a 0∧1 < Nat.gcd (A.getD i 0) (Q.getD a 0))) =
    if 1 < Q.getD j 0∧1 < Nat.gcd (A.getD i 0) (Q.getD j 0) then [j] else []:=by
   have gq : List.range Q.length=List.range j ++ [j] ++ (List.range (Q.length - (j+1))).map (fun k => j+1+k):=by
    have h1 : Q.length=(j+1)+(Q.length - (j+1)):=by omega
    conv_lhs => rw [h1,List.range_add,List.range_succ]
   rw [gq,List.filter_append,List.filter_append]
   have uB : (List.range j).filter (fun a =>
     ((fun p : ℕ × ℕ => p.1 == j) ∘ fun j' => (j',Nat.gcd (A.getD i 0) (Q.getD j' 0))) a &&
     decide (1 < Q.getD a 0∧1 < Nat.gcd (A.getD i 0) (Q.getD a 0)))=[]:=by
    rw [List.filter_eq_nil_iff];intro x hx
    have:=List.mem_range.mp hx
    simp [show x≠j by omega]
   have qw : ((List.range (Q.length - (j+1))).map (fun k => j+1+k)).filter (fun a =>
     ((fun p : ℕ × ℕ => p.1 == j) ∘ fun j' => (j',Nat.gcd (A.getD i 0) (Q.getD j' 0))) a &&
     decide (1 < Q.getD a 0∧1 < Nat.gcd (A.getD i 0) (Q.getD a 0)))=[]:=by
    rw [List.filter_eq_nil_iff];intro x hx
    simp only [List.mem_map,List.mem_range] at hx
    rcases hx with ⟨k,_,rfl⟩
    simp [show j+1+k≠j by omega]
   rw [uB,qw,List.nil_append,List.append_nil]
   simp only [List.filter_cons,List.filter_nil,Function.comp_apply,beq_self_eq_true,Bool.true_and]
   by_cases hcond : 1 < Q.getD j 0∧1 < Nat.gcd (A.getD i 0) (Q.getD j 0)
   . rw [decide_eq_true hcond,if_pos rfl,if_pos hcond]
   . rw [decide_eq_false hcond,if_neg Z,if_neg hcond]
  rw [uQ]
  split_ifs <;> simp
 rw [List.flatMap_congr gr]
 split_ifs with hq1
 .
  have hA : A=(List.range A.length).map (fun i => A.getD i 0):=by
   apply List.ext_getElem (by simp)
   intro i hi1 _
   simp [List.getD_eq_getElem?_getD,hi1]
  conv_rhs => rw [hA,List.map_map,List.filter_map]
  clear gr hA
  generalize List.range A.length=xs
  induction xs with
  | nil => simp
  | cons i rest ih =>
    simp only [hq1,true_and] at ih ⊢
    simp only [List.flatMap_cons,List.filter_cons,Function.comp_apply]
    by_cases hg : 1 < Nat.gcd (A.getD i 0) (Q.getD j 0)
    . simp only [hg,↓reduceIte,decide_true,List.map_cons,List.singleton_append,Function.comp_apply,ih]
    . simp only [hg,↓reduceIte,decide_false,Bool.false_eq_true,List.nil_append,ih]
 .
  rw [List.flatMap_eq_nil_iff]
  intro i _;simp only [hq1,false_and,↓reduceIte]
lemma dK {A B : List ℕ} (hB : ∀ b ∈ B,1 < b) :
  (List.range B.length).flatMap (a7 (an A B)) =
   B.flatMap (fun b => (A.map (fun a => Nat.gcd a b)).filter (fun g => 1 < g)):=by
 have a1V : B=(List.range B.length).map (fun j => B.getD j 0):=by
  apply List.ext_getElem (by simp)
  intro j hj1 _
  simp [List.getD_eq_getElem?_getD,hj1]
 conv_rhs => rw [a1V,List.flatMap_map]
 apply List.flatMap_congr
 intro j hj
 have gP : j < B.length:=List.mem_range.mp hj
 rw [dk A B gP]
 have hbj : 1 < B.getD j 0:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem gP,Option.getD_some]
  exact hB _ (List.getElem_mem gP)
 rw [if_pos hbj]
lemma dC (n : ℕ) (w : Fin n->Fin n->ℕ) (i j : Fin n) :
  a7 (an (aG n w) (bf n w)) (i.val*n+j.val)=fac n w i j:=by
 have ss : i.val*n+j.val < (bf n w).length:=by
  rw [ca]
  calc i.val*n+j.val < i.val*n+n:=by omega
   _ = (i.val+1)*n:=by ring
   _ ≤ n*n:=mR n (by omega)
 rw [dk (aG n w) (bf n w) ss,dh]
 obtain ⟨hG_bas,hG_ref,_⟩:=dc n w
 unfold fac
 by_cases hw0 : w i j=0
 . simp [hw0]
 .
  by_cases hw1 : w i j=1
  .
   simp only [hw1,lt_self_iff_false,↓reduceIte,one_ne_zero]
   symm;rw [List.filter_eq_nil_iff]
   intro g hg
   have hg2:=hG_bas.2.1 g hg
   simp only [decide_eq_true_eq]
   intro hd;have:=Nat.le_of_dvd Z hd;omega
  .
   have hw2 : 2 ≤ w i j:=by omega
   simp only [show 1 < w i j by omega,↓reduceIte,hw0]
   have href:=(hG_ref i j hw2).2
   have hge:=hG_bas.2.1
   clear hG_bas hG_ref ss hw0 hw1 hw2
   suffices ∀ G : List ℕ,(∀ g ∈ G,¬ g.Coprime (w i j)->g ∣ w i j)->(∀ g ∈ G,2 ≤ g) →
    (G.map (fun a => Nat.gcd a (w i j))).filter (fun g => decide (1 < g)) =
     G.filter (fun g => decide (g ∣ w i j)) from this (aG n w) href hge
   intro G
   induction G with
   | nil => intro _ _;simp
   | cons g rest ih =>
    intro href' hge'
    simp only [List.map_cons,List.filter_cons]
    by_cases hd : g ∣ w i j
    .
     have hgcd : Nat.gcd g (w i j)=g:=Nat.gcd_eq_left hd
     have hg2 : 2 ≤ g:=hge' g (by simp)
     rw [hgcd,decide_eq_true (show 1 < g by omega),decide_eq_true hd,if_pos rfl,if_pos rfl]
     congr 1
     exact ih (fun x hx => href' x (by simp [hx])) (fun x hx => hge' x (by simp [hx]))
    .
     have hcop : g.Coprime (w i j):=by
      by_contra hnc;exact hd (href' g (by simp) hnc)
     have hgcd : Nat.gcd g (w i j)=1:=hcop.gcd_eq_one
     rw [hgcd,show decide (1 < 1)=false by decide,decide_eq_false hd,if_neg Z,if_neg Z]
     exact ih (fun x hx => href' x (by simp [hx])) (fun x hx => hge' x (by simp [hx]))
abbrev d5 : ℕ:=fw
abbrev ar : ℕ:=fp
abbrev bm : ℕ:=11
abbrev bJ : ℕ:=12
abbrev cA : ℕ:=13
abbrev aL : ℕ:=14
abbrev bh : ℕ:=15
abbrev bc : ℕ:=16
abbrev br : ℕ:=17
abbrev bB : ℕ:=18
abbrev b4 : ℕ:=19
abbrev dw : ℕ:=20
abbrev dE : ℕ:=21
abbrev cH : ℕ:=22
abbrev cj : ℕ:=23
abbrev cZ : ℕ:=24
abbrev bg : ℕ:=25
abbrev cQ : ℕ:=26
abbrev cc : ℕ:=27
abbrev bK : ℕ:=28
abbrev bn : ℕ:=29
abbrev bb : ℕ:=30
abbrev bt : ℕ:=31
abbrev bj : ℕ:=32
abbrev aq : ℕ:=33
abbrev aM : ℕ:=34
abbrev au : ℕ:=35
abbrev ah : ℕ:=36
abbrev ba : ℕ:=37
abbrev cg : ℕ:=38
abbrev aD : ℕ:=39
abbrev aV : ℕ:=40
abbrev bW : ℕ:=41
abbrev bP : ℕ:=42
abbrev aE : ℕ:=43
abbrev b5 : ℕ:=44
abbrev ax : ℕ:=45
abbrev b3 : ℕ:=46
abbrev a8 : ℕ:=52
abbrev am : ℕ:=53
abbrev ay : ℕ:=54
abbrev aW : ℕ:=55
abbrev bz : ℕ:=56
abbrev bp : ℕ:=57
abbrev ef : ℕ:=58
abbrev bE : ℕ:=59
abbrev bO : ℕ:=60
abbrev fe : ℕ:=61
abbrev ed : ℕ:=62
def aX (mem : ℕ->ℕ) (ptr : ℕ) (L : List ℕ) : Prop :=
 ∀ i < L.length,mem (ptr+i)=L.getD i 0
def bG (mem : ℕ->ℕ) (ptr : ℕ) (L : List (ℕ × ℕ)) : Prop :=
 ∀ i < L.length,mem (ptr+2*i)=(L.getD i (0,0)).1∧mem (ptr+2*i+1)=(L.getD i (0,0)).2
def bC (B : ℕ) (mem : ℕ->ℕ) (ptBase : ℕ) (A : List ℕ) (h : ℕ) : Prop :=
 ∀ l ≤ h,∀ u < 2 ^ (h - l),
  aN B mem (ptBase+l*2 ^ h+u*2 ^ l) (2 ^ l) ∧
  aS B mem (ptBase+l*2 ^ h+u*2 ^ l) (2 ^ l)=aY A l u
def f8 (B : ℕ) (mem : ℕ->ℕ) (rtBase : ℕ) (A : List ℕ) (h X : ℕ) : Prop :=
 ∀ l ≤ h,∀ u < 2 ^ (h - l),
  aN B mem (rtBase+l*2 ^ h+u*2 ^ l) (2 ^ l) ∧
  aS B mem (rtBase+l*2 ^ h+u*2 ^ l) (2 ^ l)=X % aY A l u
lemma bC.of_mem {B : ℕ} {m1 m2 : ℕ->ℕ} {ptBase : ℕ} {A : List ℕ} {h : ℕ}
  (hp : bC B m1 ptBase A h)
  (heq : ∀ a,ptBase ≤ a->a < ptBase+(h+1)*2 ^ h->m2 a=m1 a) :
  bC B m2 ptBase A h:=by
 intro l hl u hu
 have h1:=hp l hl u hu
 have gj : u*2 ^ l+2 ^ l ≤ 2 ^ h:=by
  have hpow : 2 ^ (h - l)*2 ^ l=2 ^ h:=by rw [← pow_add,Nat.sub_add_cancel hl]
  calc u*2 ^ l+2 ^ l=(u+1)*2 ^ l:=by ring
   _ ≤ 2 ^ (h - l)*2 ^ l:=mR _ (by omega)
   _ = 2 ^ h:=hpow
 have hseg : ∀ i < 2 ^ l,m2 (ptBase+l*2 ^ h+u*2 ^ l+i)=m1 (ptBase+l*2 ^ h+u*2 ^ l+i):=by
  intro i hi
  apply heq
  . omega
  .
   have : (l+1)*2 ^ h ≤ (h+1)*2 ^ h:=mR _ (by omega)
   have : l*2 ^ h+2 ^ h=(l+1)*2 ^ h:=by ring
   omega
 exact ⟨fun i hi => by rw [hseg i hi];exact h1.1 i hi,
  (aZ hseg).trans h1.2⟩
lemma bF (a b : ℕ) (hb : 1 ≤ b) :
  (a / b)*5 ^ pow3CeilExp b ≤ 3*5 ^ pow3CeilExp a:=by
 by_cases ha0 : a=0
 . subst ha0;simp
 . exact cY (by omega) hb
lemma fd {eng : BigIntEngine} {prog : List Instr} {M B sb a la b lb o base : ℕ} {st : State}
  (hB : 32 ≤ B) (hM4 : B ^ 4+1000 < M) (hstd : StdRegs B st)
  (hsb : st.reg az=sb)
  (ha : st.reg aH=a) (hla : st.reg aT=la)
  (hb : st.reg aI=b) (hlb : st.reg b0=lb) (ho : st.reg aQ=o)
  (hva : aN B st.mem a la) (hvb : aN B st.mem b lb)
  (mU : sb+(40*3 ^ pow3CeilExp (max la lb)+220) ≤ a∨a+la ≤ sb)
  (mH : sb+(40*3 ^ pow3CeilExp (max la lb)+220) ≤ b∨b+lb ≤ sb)
  (md : sb+(40*3 ^ pow3CeilExp (max la lb)+220) ≤ o∨o+(la+lb) ≤ sb)
  (hMa : a+la+100 < M) (hMb : b+lb+100 < M)
  (hMo : o+(la+lb)+100 < M)
  (hMsb : sb+(40*3 ^ pow3CeilExp (max la lb)+220)+100 < M) :
  let k:=pow3CeilExp (max la lb)
  let sz:=40*3 ^ k+220
  af eng prog M base (.call false) st (eng.C*2*5 ^ k) fun st' =>
   a5 52 st st' ∧
   (∀ x,(x < o∨o+(la+lb) ≤ x)->(x < sb∨sb+sz ≤ x)->st'.mem x=st.mem x) ∧
   aN B st'.mem o (la+lb) ∧
   aS B st'.mem o (la+lb)=aS B st.mem a la*aS B st.mem b lb:=by
 simpa only [Bool.false_eq_true,↓reduceIte] using
  af.call (eng:=eng) (prog:=prog) (base:=base) (op:=false) hB hM4 hstd hsb ha hla hb hlb ho
   (fun h => by cases h) hva hvb
   (by simpa only [Bool.false_eq_true,↓reduceIte] using mU)
   (by simpa only [Bool.false_eq_true,↓reduceIte] using mH)
   (by simpa only [Bool.false_eq_true,↓reduceIte] using md)
   hMa hMb (by simpa only [Bool.false_eq_true,↓reduceIte] using hMo)
   (by simpa only [Bool.false_eq_true,↓reduceIte] using hMsb)
lemma e8 {eng : BigIntEngine} {prog : List Instr} {M B sb a la b lb o base : ℕ} {st : State}
  (hB : 32 ≤ B) (hM4 : B ^ 4+1000 < M) (hstd : StdRegs B st)
  (hsb : st.reg az=sb)
  (ha : st.reg aH=a) (hla : st.reg aT=la)
  (hb : st.reg aI=b) (hlb : st.reg b0=lb) (ho : st.reg aQ=o)
  (hpos : 1 ≤ lb∧0 < aS B st.mem b lb)
  (hva : aN B st.mem a la) (hvb : aN B st.mem b lb)
  (mU : sb+(160*3 ^ pow3CeilExp lb+220) ≤ a∨a+la ≤ sb)
  (mH : sb+(160*3 ^ pow3CeilExp lb+220) ≤ b∨b+lb ≤ sb)
  (md : sb+(160*3 ^ pow3CeilExp lb+220) ≤ o∨o+lb ≤ sb)
  (hMa : a+la+100 < M) (hMb : b+lb+100 < M)
  (hMo : o+lb+100 < M)
  (hMsb : sb+(160*3 ^ pow3CeilExp lb+220)+100 < M) :
  let k:=pow3CeilExp lb
  let sz:=160*3 ^ k+220
  af eng prog M base (.call true) st (eng.C*(la / lb+lb.log2+2)*5 ^ k) fun st' =>
   a5 52 st st' ∧
   (∀ x,(x < o∨o+lb ≤ x)->(x < sb∨sb+sz ≤ x)->st'.mem x=st.mem x) ∧
   aN B st'.mem o lb ∧
   aS B st'.mem o lb=aS B st.mem a la % aS B st.mem b lb:=by
 simpa only [↓reduceIte] using
  af.call (eng:=eng) (prog:=prog) (base:=base) (op:=true) hB hM4 hstd hsb ha hla hb hlb ho
   (fun _ => hpos) hva hvb
   (by simpa only [↓reduceIte] using mU)
   (by simpa only [↓reduceIte] using mH)
   (by simpa only [↓reduceIte] using md)
   hMa hMb (by simpa only [↓reduceIte] using hMo)
   (by simpa only [↓reduceIte] using hMsb)
lemma eB {eng : BigIntEngine} {prog : List Instr} {M base dst v : ℕ} {st : State}
  (hvM : v < M) :
  af eng prog M base (.basic (aC dst v)) st 1 fun s' =>
   s'.mem=st.mem∧s'.reg dst=v∧(∀ r,r≠dst->s'.reg r=st.reg r):=by
 apply af.ofBasic
 refine ⟨{ st with reg:=update st.reg dst (v % M) },1,Eval.const dst v st,le_refl _,rfl,?_,?_⟩
 . simp [mLt hvM]
 . intro r hne;simp [uN hne]
lemma eE {eng : BigIntEngine} {prog : List Instr} {M base dst a b va vb : ℕ} {st : State}
  (ha : st.reg a=va) (hb : st.reg b=vb) (hM : va+vb < M) :
  af eng prog M base (.basic (bN dst a b)) st 1 fun s' =>
   s'.mem=st.mem∧s'.reg dst=va+vb∧(∀ r,r≠dst->s'.reg r=st.reg r):=by
 apply af.ofBasic
 refine ⟨{ st with reg:=update st.reg dst (wordOp M .add (st.reg a) (st.reg b)) },
  1,Eval.binop .add dst a b st,le_refl _,rfl,?_,?_⟩
 . simp [wordOp,ha,hb,mLt hM]
 . intro r hne;simp [uN hne]
lemma eF {eng : BigIntEngine} {prog : List Instr} {M base dst v : ℕ} {e : Expr} {st : State}
  (hd : dst < 100) (hu : e.usesLt 100=true) (hz : st.reg R_ZERO=0)
  (hs : e.safe M st) (hv : e.eval st=v) (hvM : v < M) :
  af eng prog M base (.basic (ab dst e)) st (e.cost+1) fun s' =>
   s'.mem=st.mem∧s'.reg dst=v∧(∀ r < 100,r≠dst->s'.reg r=st.reg r) :=
 af.ofBasic (a9 hd hu hz hs hv hvM)
def db (lenReg hReg p2Reg : ℕ) : Stmt :=
 ag [
  aC hReg 0,
  aC p2Reg 1,
  .whileLT p2Reg lenReg (ag [
   bN hReg hReg R_ONE,
   bN p2Reg p2Reg p2Reg
  ])
 ]
lemma dv {M lenReg hReg p2Reg len : ℕ} {st : State}
  (ue : hReg≠lenReg) (uO : p2Reg≠lenReg) (qh : hReg≠p2Reg)
  (z2 : hReg≠R_ONE) (yn : p2Reg≠R_ONE)
  (hone : st.reg R_ONE=1) (hlen : st.reg lenReg=len)
  (hM : 2 ^ a6 len+2 < M) :
  ac M (db lenReg hReg p2Reg) st (4*a6 len+6) fun st' =>
   st'.mem=st.mem ∧
   st'.reg hReg=a6 len ∧
   st'.reg p2Reg=2 ^ a6 len ∧
   (∀ r,r≠hReg->r≠p2Reg->st'.reg r=st.reg r):=by
 have x2 : len ≤ 2 ^ a6 len:=aA len
 have hh_le : a6 len ≤ 2 ^ a6 len:=by
  have:=be (a6 len);omega
 have h1 : ac M (aC hReg 0) st 1 fun s1 =>
   s1.mem=st.mem∧s1.reg hReg=0∧(∀ r,r≠hReg->s1.reg r=st.reg r) :=
  ⟨{ st with reg:=update st.reg hReg (0 % M) },1,Eval.const hReg 0 st,le_refl _,rfl,
   by simp [mLt (by omega : 0 < M)],fun r hr => by simp [uN hr]⟩
 unfold db;dsimp only [ag]
 refine ac.weaken (T:=1+(1+(4*a6 len+2))) ?_ (by omega) (fun _ h => h)
 refine ac.seq h1 ?_
 intro s1 ⟨hm1,hh1,hr1⟩
 have h2 : ac M (aC p2Reg 1) s1 1 fun s2 =>
   s2.mem=st.mem∧s2.reg hReg=0∧s2.reg p2Reg=1 ∧
   (∀ r,r≠hReg->r≠p2Reg->s2.reg r=st.reg r) :=
  ⟨{ s1 with reg:=update s1.reg p2Reg (1 % M) },1,Eval.const p2Reg 1 s1,le_refl _,hm1,
   by simp [uN qh,hh1],by simp [mLt (by omega : 1 < M)],
   fun r hrh hrp => by simp [uN hrp,hr1 r hrh]⟩
 refine ac.seq h2 ?_
 intro s2 ⟨hm2,hh2,hp2,hr2⟩
 suffices gu : ∀ (rem k : ℕ) (s : State),
   k+rem=a6 len->s.mem=st.mem->s.reg hReg=k->s.reg p2Reg=2 ^ k →
   (∀ r,r≠hReg->r≠p2Reg->s.reg r=st.reg r) →
   ac M (.whileLT p2Reg lenReg (ag [bN hReg hReg R_ONE,bN p2Reg p2Reg p2Reg])) s (4*rem+2) fun st' =>
    st'.mem=st.mem∧st'.reg hReg=a6 len∧st'.reg p2Reg=2 ^ a6 len ∧
    (∀ r,r≠hReg->r≠p2Reg->st'.reg r=st.reg r) by
  exact gu (a6 len) 0 s2 (by omega) hm2 hh2 (by simpa using hp2) hr2
 intro rem
 induction rem with
 | zero =>
   intro k s hk hm hh hp hr
   have hkeq : k=a6 len:=by omega
   subst hkeq
   refine eR (by rw [hr lenReg (Ne.symm ue) (Ne.symm uO),hlen,hp];exact x2)
    ⟨hm,hh,hp,hr⟩
 | succ rem ih =>
   intro k s hk hm hh hp hr
   have sx : 2 ^ k < len:=by
    by_contra hge
    have hle' : len ≤ 2 ^ k:=by omega
    have hceil_le : a6 len ≤ k:=by
     unfold a6
     split_ifs with h1'
     . omega
     .
      have hlt' : len - 1 < 2 ^ k:=by omega
      have hlog : (len - 1).log2 < k:=(Nat.log2_lt (by omega)).mpr hlt'
      omega
    omega
   have vQ : 2 ^ k+2 ^ k < M:=by
    have h1' : 2 ^ (k+1) ≤ 2 ^ a6 len:=pR Z (by omega)
    rw [pow_succ'] at h1';omega
   have vU : k+1 < M:=by omega
   have ha1 : ac M (bN hReg hReg R_ONE) s 1 fun s' =>
     s'.mem=st.mem∧s'.reg hReg=k+1∧s'.reg p2Reg=2 ^ k ∧
     (∀ r,r≠hReg->r≠p2Reg->s'.reg r=st.reg r):=by
    refine ⟨_,1,Eval.binop .add hReg hReg R_ONE s,le_refl _,hm,?_,?_,?_⟩
    . simp [wordOp,hh,hr R_ONE (Ne.symm z2) (Ne.symm yn),hone,mLt vU]
    . simp [uN (Ne.symm qh),hp]
    . intro r hrh hrp;simp [uN hrh,hr r hrh hrp]
   have pO : ac M (ag [bN hReg hReg R_ONE,bN p2Reg p2Reg p2Reg]) s (1+1) fun s' =>
     s'.mem=st.mem∧s'.reg hReg=k+1∧s'.reg p2Reg=2 ^ (k+1) ∧
     (∀ r,r≠hReg->r≠p2Reg->s'.reg r=st.reg r):=by
    refine ac.seq ha1 ?_
    intro s' ⟨hm',hh',hp',hr'⟩
    refine ⟨_,1,Eval.binop .add p2Reg p2Reg p2Reg s',le_refl _,hm',?_,?_,?_⟩
    . simp [uN qh,hh']
    .
     simp only [uS,wordOp,hp',mLt vQ]
     rw [pow_succ'];ring
    . intro r hrh hrp;simp [uN hrp,hr' r hrh hrp]
   refine ac.weaken (eV (by rw [hp,hr lenReg (Ne.symm ue) (Ne.symm uO),hlen];exact sx)
    pO (fun s' ⟨hm',hh',hp',hr'⟩ => ih (k+1) s' (by omega) hm' hh' hp' hr')) (by omega) (fun _ h => h)
def d2 : Stmt :=
 ag [
  db am bP aE,
  aC ay 0,
  cn ay aE R_ONE (
   .ifLT ay am
    (aO (aa (a0 aV) (a0 ay)) (b8 (aa (a0 a8) (a0 ay))))
    (aO (aa (a0 aV) (a0 ay)) (ad 1))
  )
 ]
lemma dY {M B ptBase srcPtr : ℕ} {A : List ℕ} {st : State}
  (hB : 32 ≤ B) (hstd : StdRegs B st)
  (hpt : st.reg aV=ptBase) (hsrc : st.reg a8=srcPtr) (hlen : st.reg am=A.length)
  (jg : aX st.mem srcPtr A)
  (gX : ∀ a ∈ A,a < B)
  (rh : srcPtr+A.length ≤ ptBase∨ptBase+2 ^ a6 A.length ≤ srcPtr)
  (hM : max (ptBase+2 ^ a6 A.length) (srcPtr+A.length)+10 < M) :
  let h:=a6 A.length
  let p2:=2 ^ h
  ac M d2 st (16*p2+4*h+20) fun st' =>
   a5 42 st st' ∧
   st'.reg bP=h ∧
   st'.reg aE=p2 ∧
   bs ptBase (ptBase+p2) st st' ∧
   (∀ u < p2,st'.mem (ptBase+u)=bY A u) ∧
   (∀ u < p2,st'.mem (ptBase+u) < B):=by
 set h:=a6 A.length
 set p2:=2 ^ h
 have hle_p2 : A.length ≤ p2:=aA A.length
 have kU : 1 ≤ p2:=oP h 2 Z
 unfold d2;dsimp only [ag]
 refine ac.weaken (T:=(4*h+6)+(1+(2+p2*14))) ?_ (by omega) (fun _ h' => h')
 refine ac.seq (dv (M:=M) (lenReg:=am) (hReg:=bP) (p2Reg:=aE)
  (len:=A.length) Z Z Z Z Z hstd.one hlen (by change p2+2 < M;omega)) ?_
 intro s1 ⟨hm1,hh1,hp1,hr1⟩
 have hc0 : ac M (aC ay 0) s1 1 fun s2 =>
   s2.mem=st.mem∧s2.reg ay=0∧s2.reg bP=h∧s2.reg aE=p2 ∧
   (∀ r,r≠bP->r≠aE->r≠ay->s2.reg r=st.reg r) :=
  ⟨{ s1 with reg:=update s1.reg ay (0 % M) },1,Eval.const ay 0 s1,le_refl _,hm1,
   by simp [mLt (by omega : 0 < M)],
   by dsimp only;rw [uN (Z : bP≠ay)];exact hh1,
   by dsimp only;rw [uN (Z : aE≠ay)];exact hp1,
   fun r h1 h2 h3 => by simp [uN h3,hr1 r h1 h2]⟩
 refine ac.seq hc0 ?_
 intro s2 ⟨hm2,hi2,hh2,hp2,hr2⟩
 have gu:=bH (M:=M) (idx:=ay) (stop:=aE) (rOne:=R_ONE)
  (body:=.ifLT ay am
   (aO (aa (a0 aV) (a0 ay)) (b8 (aa (a0 a8) (a0 ay))))
   (aO (aa (a0 aV) (a0 ay)) (ad 1)))
  (Inv:=fun i s =>
   (∀ r < 100,r≠ay->s.reg r=s2.reg r) ∧
   bs ptBase (ptBase+i) st s ∧
   (∀ u < i,s.mem (ptBase+u)=bY A u))
  (bound:=fun _ => 11) Z Z
  (by
   intro i s ⟨hreg,mh,ns⟩ hi fE hlt _
   have uy : i < p2:=by rw [hreg aE Z Z,hp2] at hlt;exact hlt
   have hz_s : s.reg R_ZERO=0:=by rw [hreg R_ZERO Z Z,hr2 R_ZERO Z Z Z,hstd.z]
   have gK : s.reg aV=ptBase:=by rw [hreg aV Z Z,hr2 aV Z Z Z,hpt]
   have jV : s.reg a8=srcPtr:=by rw [hreg a8 Z Z,hr2 a8 Z Z Z,hsrc]
   have vr : s.reg am=A.length:=by rw [hreg am Z Z,hr2 am Z Z Z,hlen]
   by_cases hia : i < A.length
   .
    obtain ⟨s3,h3,hm3,hr3⟩:=bx (M:=M)
     (addr:=aa (a0 aV) (a0 ay)) (val:=b8 (aa (a0 a8) (a0 ay))) (st:=s)
     Z Z hz_s
     (by simp [gK,hi];repeat' apply And.intro <;> omega)
     (by simp [jV,hi];repeat' apply And.intro <;> omega)
    have tW : s.mem (srcPtr+i)=A.getD i 0:=by
     rw [mh (srcPtr+i) (by rcases rh with hd | hd <;> omega)]
     exact jg i hia
    refine ⟨s3,_,Eval.ifLT_true (by rw [hi,vr];exact hia) h3,by decide,
     by rw [hr3 ay Z,hi],by rw [hr3 aE Z],by rw [hr3 R_ONE Z,fE],
     fun r hr hne => by simp only [uN hne];rw [hr3 r hr,hreg r hr hne],
     fun a ha => by
      simp only [hm3,eAdd_eval,eReg_eval,eMem_eval,gK,jV,hi]
      rw [uN (by omega)];exact mh a (by omega),
     fun u hu => by
      simp only [hm3,eAdd_eval,eReg_eval,eMem_eval,gK,jV,hi]
      by_cases hue : u=i
      . subst hue;rw [uS,tW,cx A u hia]
      . rw [uN (by omega)];exact ns u (by omega)⟩
   .
    obtain ⟨s3,h3,hm3,hr3⟩:=bx (M:=M)
     (addr:=aa (a0 aV) (a0 ay)) (val:=ad 1) (st:=s)
     Z Z hz_s
     (by simp [gK,hi];repeat' apply And.intro <;> omega)
     (by simp;omega)
    refine ⟨s3,_,Eval.ifLT_false (by rw [hi,vr];exact hia) h3,by decide,
     by rw [hr3 ay Z,hi],by rw [hr3 aE Z],by rw [hr3 R_ONE Z,fE],
     fun r hr hne => by simp only [uN hne];rw [hr3 r hr,hreg r hr hne],
     fun a ha => by
      simp only [hm3,eAdd_eval,eReg_eval,eLit_eval,gK,hi]
      rw [uN (by omega)];exact mh a (by omega),
     fun u hu => by
      simp only [hm3,eAdd_eval,eReg_eval,eLit_eval,gK,hi]
      by_cases hue : u=i
      . subst hue;rw [uS];simp [bY,hia]
      . rw [uN (by omega)];exact ns u (by omega)⟩)
  (lo:=0) (hi:=p2) (st:=s2) (Nat.zero_le _) (by omega) hi2 hp2
  (by rw [hr2 R_ONE Z Z Z,hstd.one])
  ⟨fun _ _ _ => rfl,fun _ _ => by rw [hm2],fun u hu => by omega⟩
 obtain ⟨s3,t3,he3,ht3,_,_,_,m8,sP,mb⟩:=gu
 refine ⟨s3,t3,he3,?_,?_,?_,?_,sP,mb,?_⟩
 . simp only [Finset.sum_const,Nat.card_Ico,Nat.sub_zero,smul_eq_mul] at ht3;omega
 .
  intro r hr
  rw [m8 r (by omega) (by dsimp only [ay];omega),
   hr2 r (by dsimp only [bP];omega) (by dsimp only [aE];omega) (by dsimp only [ay];omega)]
 . rw [m8 bP Z Z,hh2]
 . rw [m8 aE Z Z,hp2]
 .
  intro u hu
  rw [mb u hu]
  unfold bY
  split_ifs with hua
  . exact gX _ (List.getElem_mem hua)
  . omega
def cv : EStmt :=
 bA [
  .basic d2,
  .basic (aC b5 0),
  .basic (aC ax 1),
  .whileLT b5 bP (bA [
   .basic (aC b3 0),
   .whileLT b3 aE (bA [
    .basic (ag [
     ab aH (aa (aa (a0 aV) (aw (a0 b5) (a0 aE))) (a0 b3)),
     ab aT (a0 ax),
     ab aI (aa (a0 aH) (a0 ax)),
     ab b0 (a0 ax),
     ab aQ (aa (a0 aH) (a0 aE))
    ]),
    .call false,
    .basic (ab b3 (aa (a0 b3) (aw (ad 2) (a0 ax))))
   ]),
   .basic (bN b5 b5 R_ONE),
   .basic (bN ax ax ax)
  ])
 ]
set_option maxHeartbeats 800000 in
lemma cN {eng : BigIntEngine} {prog : List Instr} {M B sb ptBase srcPtr base : ℕ}
  {A : List ℕ} {st : State}
  (hB : 32 ≤ B) (hM4 : B ^ 4+1000 < M) (hstd : StdRegs B st)
  (hsb : st.reg az=sb)
  (hpt : st.reg aV=ptBase) (hsrc : st.reg a8=srcPtr) (hlen : st.reg am=A.length)
  (jg : aX st.mem srcPtr A)
  (gX : ∀ a ∈ A,a < B)
  (vz : srcPtr+A.length ≤ ptBase∨ptBase+2 ^ a6 A.length ≤ srcPtr)
  (hdisjSb : sb+(40*3 ^ pow3CeilExp (2 ^ a6 A.length)+220) ≤ ptBase ∨
   ptBase+(a6 A.length+1)*2 ^ a6 A.length ≤ sb)
  (sm : ptBase+(a6 A.length+1)*2 ^ a6 A.length+100 < M)
  (xM : srcPtr+A.length+100 < M)
  (rv : sb+(40*3 ^ pow3CeilExp (2 ^ a6 A.length)+220)+100 < M) :
  let h:=a6 A.length
  let p2:=2 ^ h
  let sz:=40*3 ^ pow3CeilExp p2+220
  af eng prog M base cv st ((6*eng.C+150)*(h+1)*5 ^ pow3CeilExp p2) fun st' =>
   a5 42 st st' ∧
   st'.reg bP=h ∧
   st'.reg aE=p2 ∧
   (∀ x,(x < ptBase∨ptBase+(h+1)*p2 ≤ x)->(x < sb∨sb+sz ≤ x)->st'.mem x=st.mem x) ∧
   bC B st'.mem ptBase A h:=by
 set h:=a6 A.length
 set p2:=2 ^ h
 set sz:=40*3 ^ pow3CeilExp p2+220
 have kU : 1 ≤ p2:=oP h 2 Z
 have vf : h ≤ p2:=by have:=be h;omega
 have hp2_le_5 : p2 ≤ 5 ^ pow3CeilExp p2 :=
  le_trans (bS p2) (pL Z _)
 have h5_pos : 1 ≤ 5 ^ pow3CeilExp p2:=oP _ 5 Z
 have htot : (16*p2+4*h+20)+(1+(1+(h*((6*eng.C+120)*5 ^ pow3CeilExp p2)+2))) ≤
   (6*eng.C+150)*(h+1)*5 ^ pow3CeilExp p2:=by
  have h1 : 16*p2+4*h+24 ≤ 150*5 ^ pow3CeilExp p2:=by omega
  have h1' : 150*5 ^ pow3CeilExp p2 ≤ (6*eng.C+150)*5 ^ pow3CeilExp p2 :=
   mR _ (by omega)
  have h2 : (6*eng.C+150)*(h+1)*5 ^ pow3CeilExp p2 =
    h*((6*eng.C+150)*5 ^ pow3CeilExp p2)+(6*eng.C+150)*5 ^ pow3CeilExp p2:=by ring
  have h3 : h*((6*eng.C+120)*5 ^ pow3CeilExp p2) ≤ h*((6*eng.C+150)*5 ^ pow3CeilExp p2) :=
   mL h (mR _ (by omega))
  omega
 dsimp only [cv,bA]
 refine af.weaken ?_ htot (fun _ h' => h')
 refine af.seq (af.ofBasic (dY hB hstd hpt hsrc hlen jg gX vz
  (by
   change max (ptBase+p2) (srcPtr+A.length)+10 < M
   have h1 : 1*p2 ≤ (h+1)*p2:=mR p2 (by omega)
   omega))) ?_
 intro s1 ⟨hr01,hh1,hp1,ua,u5,zS⟩
 refine af.seq (eB (M:=M) (dst:=b5) (v:=0) (by omega)) ?_
 intro s2 ⟨hm12,kg,hr12⟩
 refine af.seq (eB (M:=M) (dst:=ax) (v:=1) (by omega)) ?_
 intro s3 ⟨hm23,jS,hr23⟩
 have hr03 : a5 42 st s3:=fun r hr => by
  rw [hr23 r (by dsimp only [ax];omega),hr12 r (by dsimp only [b5];omega),hr01 r hr]
 have hh3 : s3.reg bP=h:=by rw [hr23 bP Z,hr12 bP Z,hh1]
 have hp3 : s3.reg aE=p2:=by rw [hr23 aE Z,hr12 aE Z,hp1]
 have mG : s3.reg b5=0:=by rw [hr23 b5 Z,kg]
 have me : ∀ x,(x < ptBase∨ptBase+(h+1)*p2 ≤ x)->(x < sb∨sb+sz ≤ x)->s3.mem x=st.mem x :=
  fun x hx _ => by
   rw [hm23,hm12]
   have h1 : 1*p2 ≤ (h+1)*p2:=mR p2 (by omega)
   exact ua x (by change x < ptBase∨ptBase+p2 ≤ x;omega)
 have zL : ∀ l' ≤ 0,∀ u < 2 ^ (h - l'),
   aN B s3.mem (ptBase+l'*p2+u*2 ^ l') (2 ^ l') ∧
   aS B s3.mem (ptBase+l'*p2+u*2 ^ l') (2 ^ l')=aY A l' u:=by
  intro l' hl' u hu
  have hl0 : l'=0:=by omega
  subst hl0
  simp only [Nat.sub_zero,zero_mul,Nat.add_zero,pow_zero,mul_one] at hu ⊢
  rw [hm23,hm12]
  exact ⟨fun i hi => by rw [show i=0 by omega,Nat.add_zero];exact zS u hu,
   by simp [aS,aY,u5 u hu]⟩
 suffices jL : ∀ (rem l : ℕ) (s : State),
   l+rem=h->a5 42 st s->s.reg bP=h->s.reg aE=p2 →
   s.reg b5=l->s.reg ax=2 ^ l →
   (∀ x,(x < ptBase∨ptBase+(h+1)*p2 ≤ x)->(x < sb∨sb+sz ≤ x)->s.mem x=st.mem x) →
   (∀ l' ≤ l,∀ u < 2 ^ (h - l'),
    aN B s.mem (ptBase+l'*p2+u*2 ^ l') (2 ^ l') ∧
    aS B s.mem (ptBase+l'*p2+u*2 ^ l') (2 ^ l')=aY A l' u) →
   af eng prog M _ (.whileLT b5 bP (bA [
    .basic (aC b3 0),
    .whileLT b3 aE (bA [
     .basic (ag [
      ab aH (aa (aa (a0 aV) (aw (a0 b5) (a0 aE))) (a0 b3)),
      ab aT (a0 ax),
      ab aI (aa (a0 aH) (a0 ax)),
      ab b0 (a0 ax),
      ab aQ (aa (a0 aH) (a0 aE))
     ]),
     .call false,
     .basic (ab b3 (aa (a0 b3) (aw (ad 2) (a0 ax))))
    ]),
    .basic (bN b5 b5 R_ONE),
    .basic (bN ax ax ax)
   ])) s (rem*((6*eng.C+120)*5 ^ pow3CeilExp p2)+2) fun st' =>
    a5 42 st st'∧st'.reg bP=h∧st'.reg aE=p2 ∧
    (∀ x,(x < ptBase∨ptBase+(h+1)*p2 ≤ x)->(x < sb∨sb+sz ≤ x)->st'.mem x=st.mem x) ∧
    bC B st'.mem ptBase A h by
  exact jL h 0 s3 (by omega) hr03 hh3 hp3 mG (by simpa using jS) me zL
 intro rem
 induction rem with
 | zero =>
   intro l s hl hr0 hh_s hp_s fX _ fC gK
   have hle : l=h:=by omega
   subst hle
   simp only [zero_mul,Nat.zero_add]
   refine af.whileLT_done (by rw [fX,hh_s]) ⟨hr0,hh_s,hp_s,fC,gK⟩
 | succ rem ih_out =>
   intro l s hl hr0 hh_s hp_s fX jH fC gK
   set step:=2 ^ l
   set ncount:=2 ^ (h - (l+1))
   have gh : 1 ≤ step:=oP l 2 Z
   have mE : step ≤ p2:=pR Z (by omega)
   have j8 : ncount*(2*step)=p2:=by
    dsimp only [ncount,step,p2]
    rw [← pow_succ',← pow_add,Nat.sub_add_cancel (by omega)]
   have jO : ncount ≤ p2 / step:=by
    have h1 : ncount*step ≤ p2:=by rw [← j8];exact mL ncount (by omega)
    exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
   have jM : ncount*5 ^ pow3CeilExp step ≤ 3*5 ^ pow3CeilExp p2 :=
    le_trans (mR _ jO) (bF p2 step gh)
   have gG : 40*3 ^ pow3CeilExp step+220 ≤ sz:=by
    have:=b6 mE
    have:=pR (Z : 1 ≤ 3) this
    dsimp only [sz];omega
   have hdisjSb_s : sb+(40*3 ^ pow3CeilExp step+220) ≤ ptBase∨ptBase+(h+1)*p2 ≤ sb :=
    hdisjSb.elim (fun h' => Or.inl (le_trans (Nat.add_le_add_left gG sb) h')) Or.inr
   have p5 : sb+(40*3 ^ pow3CeilExp step+220)+100 < M :=
    lt_of_le_of_lt (aR (Nat.add_le_add_left gG sb) 100) rv
   have fP : 2*step=2 ^ (l+1):=by dsimp only [step];rw [pow_succ']
   have hstep_add_eq : step+step=2 ^ (l+1):=by omega
   have wv : (l+2)*p2 ≤ (h+1)*p2:=mR p2 (by omega)
   have sO : p2 ≤ (h+1)*p2:=Nat.le_mul_of_pos_left p2 (by omega)
   have wg : (l+1)*p2=l*p2+p2:=by ring
   have vZ : (l+2)*p2=(l+1)*p2+p2:=by ring
   have px : 1+((ncount*((2*eng.C+36)*5 ^ pow3CeilExp step)+2)+(1+1))+2 ≤
     (6*eng.C+120)*5 ^ pow3CeilExp p2:=by
    have h1 : ncount*((2*eng.C+36)*5 ^ pow3CeilExp step) =
      (2*eng.C+36)*(ncount*5 ^ pow3CeilExp step):=by ring
    have h2 : (2*eng.C+36)*(ncount*5 ^ pow3CeilExp step) ≤ (2*eng.C+36)*(3*5 ^ pow3CeilExp p2) :=
     mL _ jM
    have h3 : (2*eng.C+36)*(3*5 ^ pow3CeilExp p2)=(6*eng.C+108)*5 ^ pow3CeilExp p2:=by ring
    have h4 : (6*eng.C+108)*5 ^ pow3CeilExp p2+12*5 ^ pow3CeilExp p2 =
      (6*eng.C+120)*5 ^ pow3CeilExp p2:=by ring
    omega
   refine af.weaken (T:=(1+((ncount*((2*eng.C+36)*5 ^ pow3CeilExp step)+2)+(1+1)))+2 +
     (rem*((6*eng.C+120)*5 ^ pow3CeilExp p2)+2)) ?_
    (by
     have : (rem+1)*((6*eng.C+120)*5 ^ pow3CeilExp p2) =
       (6*eng.C+120)*5 ^ pow3CeilExp p2+rem*((6*eng.C+120)*5 ^ pow3CeilExp p2):=by ring
     omega) (fun _ h' => h')
   refine af.whileLT_step (P:=fun si3 =>
    a5 42 st si3∧si3.reg bP=h∧si3.reg aE=p2 ∧
    si3.reg b5=l+1∧si3.reg ax=2 ^ (l+1) ∧
    (∀ x,(x < ptBase∨ptBase+(h+1)*p2 ≤ x)->(x < sb∨sb+sz ≤ x)->si3.mem x=st.mem x) ∧
    (∀ l' ≤ l+1,∀ u < 2 ^ (h - l'),
     aN B si3.mem (ptBase+l'*p2+u*2 ^ l') (2 ^ l') ∧
     aS B si3.mem (ptBase+l'*p2+u*2 ^ l') (2 ^ l')=aY A l' u))
    (by rw [fX,hh_s];omega) ?_ ?_
   .
    refine af.seq (eB (M:=M) (dst:=b3) (v:=0) (by omega)) ?_
    intro si0 ⟨hmi0,a0d,hri0⟩
    have p6 : a5 46 s si0:=fun r hr => hri0 r (by dsimp only [b3];omega)
    have gr : ∀ (b_in irem u : ℕ) (si : State),
      u+irem=ncount->a5 46 s si->si.reg b3=u*(2*step) →
      (∀ x,(x < ptBase+(l+1)*p2∨ptBase+(l+1)*p2+u*(2*step) ≤ x) →
       (x < sb∨sb+sz ≤ x)->si.mem x=s.mem x) →
      (∀ v < u,aN B si.mem (ptBase+(l+1)*p2+v*2 ^ (l+1)) (2 ^ (l+1)) ∧
       aS B si.mem (ptBase+(l+1)*p2+v*2 ^ (l+1)) (2 ^ (l+1))=aY A (l+1) v) →
      af eng prog M b_in (.whileLT b3 aE (bA [
       .basic (ag [
        ab aH (aa (aa (a0 aV) (aw (a0 b5) (a0 aE))) (a0 b3)),
        ab aT (a0 ax),
        ab aI (aa (a0 aH) (a0 ax)),
        ab b0 (a0 ax),
        ab aQ (aa (a0 aH) (a0 aE))
       ]),
       .call false,
       .basic (ab b3 (aa (a0 b3) (aw (ad 2) (a0 ax))))
      ])) si (irem*((2*eng.C+36)*5 ^ pow3CeilExp step)+2) fun si' =>
       a5 46 s si' ∧
       (∀ x,(x < ptBase+(l+1)*p2∨ptBase+(l+2)*p2 ≤ x) →
        (x < sb∨sb+sz ≤ x)->si'.mem x=s.mem x) ∧
       (∀ v < ncount,aN B si'.mem (ptBase+(l+1)*p2+v*2 ^ (l+1)) (2 ^ (l+1)) ∧
        aS B si'.mem (ptBase+(l+1)*p2+v*2 ^ (l+1)) (2 ^ (l+1))=aY A (l+1) v):=by
     intro b_in irem
     induction irem with
     | zero =>
       intro u si hu hreg_i gg hm_i gT
       have hueq : u=ncount:=by omega
       subst hueq
       simp only [zero_mul,Nat.zero_add]
       refine af.whileLT_done (by rw [gg,hreg_i aE Z,hp_s,j8])
        ⟨hreg_i,fun x hx hxs => hm_i x (by
         have : (l+2)*p2=(l+1)*p2+p2:=by ring
         rw [j8];omega) hxs,gT⟩
     | succ irem ih_in =>
       intro u si hu hreg_i gg hm_i gT
       set off:=u*(2*step)
       have wx : off+2*step ≤ p2:=by
        have h1 : (u+1)*(2*step) ≤ ncount*(2*step):=mR _ (by omega)
        have h2 : (u+1)*(2*step)=off+2*step:=by dsimp only [off];ring
        omega
       have hstd_i : StdRegs B si:=(hr0.trans (a5.mono Z hreg_i)).std Z hstd
       have nh : si.reg aV=ptBase:=by rw [hreg_i aV Z,hr0 aV Z,hpt]
       have hJ : si.reg b5=l:=by rw [hreg_i b5 Z,fX]
       have gx : si.reg aE=p2:=by rw [hreg_i aE Z,hp_s]
       have fN : si.reg ax=step:=by rw [hreg_i ax Z,jH]
       have pG : si.reg az=sb:=by rw [hreg_i az Z,hr0 az Z,hsb]
       set aAddr:=ptBase+l*p2+off
       set bAddr:=aAddr+step
       set oAddr:=aAddr+p2
       have sM : oAddr=ptBase+(l+1)*p2+off:=by dsimp only [oAddr,aAddr];ring
       have nn : aAddr=ptBase+l*p2+(2*u)*2 ^ l:=by dsimp only [aAddr,off,step];ring
       have nk : bAddr=ptBase+l*p2+(2*u+1)*2 ^ l:=by dsimp only [bAddr,aAddr,off,step];ring
       have hlt_a : l*p2+off+2*step ≤ (l+1)*p2:=by
        have : (l+1)*p2=l*p2+p2:=by ring
        omega
       have hlt_o : (l+1)*p2+off+2*step ≤ (l+2)*p2:=by
        have : (l+2)*p2=(l+1)*p2+p2:=by ring
        omega
       have ju : (26+(eng.C*2*5 ^ pow3CeilExp step+7))+2 +
         (irem*((2*eng.C+36)*5 ^ pow3CeilExp step)+2) ≤
         (irem+1)*((2*eng.C+36)*5 ^ pow3CeilExp step)+2:=by
        have h5s : 1 ≤ 5 ^ pow3CeilExp step:=oP _ 5 Z
        have : (irem+1)*((2*eng.C+36)*5 ^ pow3CeilExp step) =
          (2*eng.C+36)*5 ^ pow3CeilExp step+irem*((2*eng.C+36)*5 ^ pow3CeilExp step):=by ring
        have : (2*eng.C+36)*5 ^ pow3CeilExp step =
          eng.C*2*5 ^ pow3CeilExp step+36*5 ^ pow3CeilExp step:=by ring
        omega
       refine af.weaken (T:=(26+(eng.C*2*5 ^ pow3CeilExp step+7))+2 +
         (irem*((2*eng.C+36)*5 ^ pow3CeilExp step)+2)) ?_ ju (fun _ h' => h')
       refine af.whileLT_step (P:=fun se =>
        a5 46 s se∧se.reg b3=(u+1)*(2*step) ∧
        (∀ x,(x < ptBase+(l+1)*p2∨ptBase+(l+1)*p2+(u+1)*(2*step) ≤ x) →
         (x < sb∨sb+sz ≤ x)->se.mem x=s.mem x) ∧
        (∀ v < u+1,aN B se.mem (ptBase+(l+1)*p2+v*2 ^ (l+1)) (2 ^ (l+1)) ∧
         aS B se.mem (ptBase+(l+1)*p2+v*2 ^ (l+1)) (2 ^ (l+1))=aY A (l+1) v))
        (by rw [gg,gx];omega) ?_ ?_
       .
        have yx : ac M (ag [
          ab aH (aa (aa (a0 aV) (aw (a0 b5) (a0 aE))) (a0 b3)),
          ab aT (a0 ax),
          ab aI (aa (a0 aH) (a0 ax)),
          ab b0 (a0 ax),
          ab aQ (aa (a0 aH) (a0 aE))
         ]) si 26 fun sc =>
          sc.mem=si.mem∧a5 47 si sc ∧
          sc.reg aH=aAddr∧sc.reg aT=step ∧
          sc.reg aI=bAddr∧sc.reg b0=step∧sc.reg aQ=oAddr:=by
         dsimp only [ag]
         refine ac.weaken (T:=8+(2+(4+(2+4)))) ?_ (by omega) (fun _ h' => h')
         refine ac.seq (a9 (M:=M) (dst:=aH) (v:=aAddr) Z Z hstd_i.z
          (by simp [nh,hJ,gx,gg];repeat' apply And.intro <;> omega)
          (by simp [nh,hJ,gx,gg,aAddr,off]) (by omega)) ?_
         intro c1 ⟨hmc1,hca1,hrc1⟩
         have hr0c1 : a5 47 si c1:=fun r hr => hrc1 r (by omega) (by dsimp only [aH];omega)
         refine ac.seq (a9 (M:=M) (dst:=aT) (v:=step) Z Z
          (by rw [hr0c1 R_ZERO Z,hstd_i.z])
          (by simp [hr0c1 ax Z,fN];omega)
          (by simp [hr0c1 ax Z,fN]) (by omega)) ?_
         intro c2 ⟨hmc2,vm,hrc2⟩
         have hr0c2 : a5 47 si c2:=hr0c1.trans (fun r hr => hrc2 r (by omega) (by dsimp only [aT];omega))
         have hca2 : c2.reg aH=aAddr:=by rw [hrc2 aH Z Z,hca1]
         refine ac.seq (a9 (M:=M) (dst:=aI) (v:=bAddr) Z Z
          (by rw [hr0c2 R_ZERO Z,hstd_i.z])
          (by simp [hca2,hr0c2 ax Z,fN];repeat' apply And.intro <;> omega)
          (by simp [hca2,hr0c2 ax Z,fN,bAddr]) (by omega)) ?_
         intro c3 ⟨hmc3,hcb3,hrc3⟩
         have hr0c3 : a5 47 si c3:=hr0c2.trans (fun r hr => hrc3 r (by omega) (by dsimp only [aI];omega))
         have hca3 : c3.reg aH=aAddr:=by rw [hrc3 aH Z Z,hca2]
         have up : c3.reg aT=step:=by rw [hrc3 aT Z Z,vm]
         refine ac.seq (a9 (M:=M) (dst:=b0) (v:=step) Z Z
          (by rw [hr0c3 R_ZERO Z,hstd_i.z])
          (by simp [hr0c3 ax Z,fN];omega)
          (by simp [hr0c3 ax Z,fN]) (by omega)) ?_
         intro c4 ⟨hmc4,q5,hrc4⟩
         have hr0c4 : a5 47 si c4:=hr0c3.trans (fun r hr => hrc4 r (by omega) (by dsimp only [b0];omega))
         have hca4 : c4.reg aH=aAddr:=by rw [hrc4 aH Z Z,hca3]
         have ux : c4.reg aT=step:=by rw [hrc4 aT Z Z,up]
         have hcb4 : c4.reg aI=bAddr:=by rw [hrc4 aI Z Z,hcb3]
         refine ac.weaken (a9 (M:=M) (dst:=aQ) (v:=oAddr) Z Z
          (by rw [hr0c4 R_ZERO Z,hstd_i.z])
          (by simp [hca4,hr0c4 aE Z,gx];repeat' apply And.intro <;> omega)
          (by simp [hca4,hr0c4 aE Z,gx,oAddr]) (by omega)) (le_refl _) ?_
         intro c5 ⟨hmc5,hco5,hrc5⟩
         exact ⟨by rw [hmc5,hmc4,hmc3,hmc2,hmc1],
          hr0c4.trans (fun r hr => hrc5 r (by omega) (by dsimp only [aQ];omega)),
          by rw [hrc5 aH Z Z,hca4],
          by rw [hrc5 aT Z Z,ux],
          by rw [hrc5 aI Z Z,hcb4],
          by rw [hrc5 b0 Z Z,q5],hco5⟩
        refine af.seq (af.ofBasic yx) ?_
        intro sc ⟨hmc,hrc,hca,hcla,hcb,hclb,hco⟩
        have qj : 2*u < 2 ^ (h - l):=by
         have : 2 ^ (h - l)=2*ncount:=by dsimp only [ncount];rw [← pow_succ',show h - (l+1)+1=h - l by omega]
         omega
        have nS : 2*u+1 < 2 ^ (h - l):=by
         have : 2 ^ (h - l)=2*ncount:=by dsimp only [ncount];rw [← pow_succ',show h - (l+1)+1=h - l by omega]
         omega
        have hptA_s:=gK l (le_refl l) (2*u) qj
        have hptB_s:=gK l (le_refl l) (2*u+1) nS
        have gJ : ∀ x,ptBase ≤ x->x < ptBase+(h+1)*p2->x < sb∨sb+sz ≤ x :=
         fun x h1 h2 => hdisjSb.elim (fun h' => Or.inr (by omega)) (fun h' => Or.inl (by omega))
        have jh : ∀ j < step,sc.mem (aAddr+j)=s.mem (aAddr+j):=fun j hj => by
         rw [hmc];exact hm_i _ (Or.inl (by omega)) (gJ _ (by omega) (by omega))
        have v8 : ∀ j < step,sc.mem (bAddr+j)=s.mem (bAddr+j):=fun j hj => by
         rw [hmc];exact hm_i _ (Or.inl (by omega)) (gJ _ (by omega) (by omega))
        have a1Q : aN B sc.mem aAddr step:=fun j hj => by
         rw [jh j hj,nn];exact hptA_s.1 j hj
        have a1k : aN B sc.mem bAddr step:=fun j hj => by
         rw [v8 j hj,nk];exact hptB_s.1 j hj
        have yH : aS B sc.mem aAddr step=aY A l (2*u):=by
         rw [aZ jh,nn];exact hptA_s.2
        have ze : aS B sc.mem bAddr step=aY A l (2*u+1):=by
         rw [aZ v8,nk];exact hptB_s.2
        have sA : (u+1)*(2*step)=off+2*step:=by dsimp only [off];ring
        refine af.seq (by
         simpa only [max_self] using (fd (eng:=eng) (prog:=prog) (M:=M) (B:=B) (sb:=sb)
          (a:=aAddr) (la:=step) (b:=bAddr) (lb:=step) (o:=oAddr) (st:=sc)
          hB hM4 (hrc.std Z hstd_i)
          (by rw [hrc az Z,pG]) hca hcla hcb hclb hco
          a1Q a1k
          (by simp only [max_self];exact hdisjSb_s.elim (fun h' => Or.inl (le_trans h' (by omega))) (fun h' => Or.inr (le_trans (by omega) h')))
          (by simp only [max_self];exact hdisjSb_s.elim (fun h' => Or.inl (le_trans h' (by omega))) (fun h' => Or.inr (le_trans (by omega) h')))
          (by simp only [max_self];exact hdisjSb_s.elim (fun h' => Or.inl (le_trans h' (by omega))) (fun h' => Or.inr (le_trans (by omega) h')))
          (by omega) (by omega) (by omega)
          (by simp only [max_self];exact p5))) ?_
        intro sd ⟨hrd,hmd,hv_o,zB⟩
        have hr_id : a5 47 si sd:=hrc.trans (a5.mono Z hrd)
        refine af.weaken (eF (M:=M) (dst:=b3) (v:=(u+1)*(2*step)) Z Z
         (by rw [hr_id R_ZERO Z,hstd_i.z])
         (by simp [hr_id b3 Z,gg,hr_id ax Z,fN];repeat' apply And.intro <;> omega)
         (by simp [hr_id b3 Z,gg,hr_id ax Z,fN,off];ring)
         (by omega)) Z ?_
        intro se ⟨hme,mu,hre⟩
        refine ⟨hreg_i.trans (hr_id.mono Z |>.trans (fun r hr => hre r (by omega) (by dsimp only [b3];omega))),
         mu,?_,?_⟩
        .
         intro x hx hxs
         have hxs' : x < sb∨sb+(40*3 ^ pow3CeilExp step+220) ≤ x :=
          hxs.elim Or.inl (fun h' => Or.inr (le_trans (Nat.add_le_add_left gG sb) h'))
         rw [hme,hmd x (by omega) hxs',hmc]
         exact hm_i x (by omega) hxs
        .
         intro v hv
         by_cases hvu : v=u
         .
          subst hvu
          rw [hme,← fP,show 2*step=step+step by omega]
          have mX : ptBase+(l+1)*p2+v*(step+step)=oAddr:=by rw [sM];dsimp only [off];ring
          rw [mX]
          exact ⟨hv_o,by rw [zB,yH,ze];rfl⟩
         .
          have q4 : v < u:=by omega
          have hseg : ∀ j < 2 ^ (l+1),se.mem (ptBase+(l+1)*p2+v*2 ^ (l+1)+j) =
            si.mem (ptBase+(l+1)*p2+v*2 ^ (l+1)+j):=by
           intro j hj
           have hj' : j < 2*step:=by rw [fP];exact hj
           have hv2 : v*2 ^ (l+1)=v*(2*step):=by rw [fP]
           have gj : v*(2*step)+2*step ≤ u*(2*step):=by
            have : (v+1)*(2*step) ≤ u*(2*step):=mR _ (by omega)
            linarith
           have hdsb : ptBase+(l+1)*p2+v*2 ^ (l+1)+j < sb ∨
             sb+(40*3 ^ pow3CeilExp step+220) ≤ ptBase+(l+1)*p2+v*2 ^ (l+1)+j :=
            hdisjSb_s.elim (fun h' => Or.inr (le_trans h' (by omega)))
             (fun h' => Or.inl (lt_of_lt_of_le (by omega) h'))
           rw [hme,hmd _ (Or.inl (by omega)) hdsb,hmc]
          exact ⟨fun j hj => by rw [hseg j hj];exact (gT v q4).1 j hj,
           (aZ hseg).trans (gT v q4).2⟩
       .
        intro se ⟨hrse,mu,hmse,nF⟩
        exact ih_in (u+1) se (by omega) hrse mu hmse nF
    refine af.seq (gr _ ncount 0 si0 (by omega) p6 (by simpa using a0d)
     (fun x _ _ => by rw [hmi0]) (fun v hv => by omega)) ?_
    intro si1 ⟨hri1,hmi1,rc⟩
    have k7 : a5 46 s si1:=hri1
    have hstd_i1:=(hr0.trans (a5.mono Z k7)).std Z hstd
    refine af.seq (eE (M:=M) (dst:=b5) (a:=b5) (b:=R_ONE)
     (va:=l) (vb:=1) (by rw [k7 b5 Z,fX]) hstd_i1.one (by omega)) ?_
    intro si2 ⟨hmi2,kg',hri2⟩
    refine af.weaken (eE (M:=M) (dst:=ax) (a:=ax) (b:=ax)
     (va:=step) (vb:=step)
     (by rw [hri2 ax Z,k7 ax Z,jH])
     (by rw [hri2 ax Z,k7 ax Z,jH]) (by omega)) (le_refl _) ?_
    intro si3 ⟨hmi3,jS',hri3⟩
    have pd : a5 44 s si3:=fun r hr => by
     rw [hri3 r (by dsimp only [ax];omega),hri2 r (by dsimp only [b5];omega),k7 r (by omega)]
    refine ⟨hr0.trans (a5.mono Z pd),
     by rw [pd bP Z,hh_s],
     by rw [pd aE Z,hp_s],
     by rw [hri3 b5 Z,kg'],
     by rw [jS',← fP];omega,
     fun x hx hxs => by
      rw [hmi3,hmi2,hmi1 x (by
       rcases hx with hx1 | hx2
       . exact Or.inl (by omega)
       . exact Or.inr (by omega)) hxs]
      exact fC x hx hxs,
     fun l' hl' u hu => ?_⟩
    by_cases hleq : l'=l+1
    .
     subst hleq
     rw [hmi3,hmi2]
     exact rc u hu
    .
     have tG : l' ≤ l:=by omega
     have hseg : ∀ j < 2 ^ l',si3.mem (ptBase+l'*p2+u*2 ^ l'+j) =
       s.mem (ptBase+l'*p2+u*2 ^ l'+j):=by
      intro j hj
      have gj : u*2 ^ l'+2 ^ l' ≤ p2:=by
       have hpow : 2 ^ (h - l')*2 ^ l'=p2:=by dsimp only [p2];rw [← pow_add,Nat.sub_add_cancel (by omega)]
       calc u*2 ^ l'+2 ^ l'=(u+1)*2 ^ l':=by ring
        _ ≤ 2 ^ (h - l')*2 ^ l':=mR _ (by omega)
        _ = p2:=hpow
      have hle_lp : (l'+1)*p2 ≤ (l+1)*p2:=mR p2 (by omega)
      have hl'1 : l'*p2+p2=(l'+1)*p2:=by ring
      have hdsb : ptBase+l'*p2+u*2 ^ l'+j < sb∨sb+sz ≤ ptBase+l'*p2+u*2 ^ l'+j :=
       hdisjSb.elim (fun h' => Or.inr (by omega)) (fun h' => Or.inl (by omega))
      rw [hmi3,hmi2,hmi1 _ (Or.inl (by omega)) hdsb]
     exact ⟨fun j hj => by rw [hseg j hj];exact (gK l' tG u hu).1 j hj,
      (aZ hseg).trans (gK l' tG u hu).2⟩
   .
    intro si3 ⟨hr03',hh3',hp3',mG',jS',wn',hpt3'⟩
    exact ih_out (l+1) si3 (by omega) hr03' hh3' hp3' mG' jS' wn' hpt3'
def ce : EStmt :=
 bA [
  .basic (ag [
   ab aH (a0 a8),
   ab aT (a0 am),
   ab aI (aa (a0 aV) (aw (a0 bP) (a0 aE))),
   ab b0 (a0 aE),
   ab aQ (aa (a0 bW) (aw (a0 bP) (a0 aE)))
  ]),
  .call true,
  .basic (ab b5 (a0 bP)),
  .basic (ab ax (a0 aE)),
  .whileLT R_ZERO b5 (bA [
   .basic (ag [
    ab b5 (ff (a0 b5) (ad 1)),
    ab ax (f1 (a0 ax) (ad 2)),
    aC b3 0
   ]),
   .whileLT b3 aE (bA [
    .basic (ag [
     ab aI (aa (aa (a0 aV) (aw (a0 b5) (a0 aE))) (a0 b3)),
     ab b0 (a0 ax),
     ab aQ (aa (aa (a0 bW) (aw (a0 b5) (a0 aE))) (a0 b3)),
     ab aH (aa (a0 aQ) (a0 aE)),
     ab aT (aw (ad 2) (a0 ax))
    ]),
    .call true,
    .basic (ag [
     ab aI (aa (a0 aI) (a0 ax)),
     ab aQ (aa (a0 aQ) (a0 ax))
    ]),
    .call true,
    .basic (ab b3 (aa (a0 b3) (aw (ad 2) (a0 ax))))
   ])
  ])
 ]
set_option maxHeartbeats 1600000 in
lemma cX {eng : BigIntEngine} {prog : List Instr} {M B sb ptBase rtBase xPtr xLen h base : ℕ}
  {A : List ℕ} {st : State}
  (hB : 32 ≤ B) (hM4 : B ^ 4+1000 < M) (hstd : StdRegs B st)
  (hsb : st.reg az=sb)
  (nU : st.reg aV=ptBase) (nZ : st.reg bW=rtBase)
  (kt : st.reg bP=h) (gC : st.reg aE=2 ^ h)
  (vu : st.reg a8=xPtr) (rq : st.reg am=xLen)
  (gB : ∀ a ∈ A,0 < a)
  (hPT : bC B st.mem ptBase A h)
  (hvX : aN B st.mem xPtr xLen)
  (hdisjPR : ptBase+(h+1)*2 ^ h ≤ rtBase∨rtBase+(h+1)*2 ^ h ≤ ptBase)
  (vF : sb+(160*3 ^ pow3CeilExp (2 ^ h)+220) ≤ xPtr∨xPtr+xLen ≤ sb)
  (hdisjSbP : sb+(160*3 ^ pow3CeilExp (2 ^ h)+220) ≤ ptBase∨ptBase+(h+1)*2 ^ h ≤ sb)
  (hdisjSbR : sb+(160*3 ^ pow3CeilExp (2 ^ h)+220) ≤ rtBase∨rtBase+(h+1)*2 ^ h ≤ sb)
  (hM_x : xPtr+xLen+100 < M)
  (sm : ptBase+(h+1)*2 ^ h+100 < M)
  (vJ : rtBase+(h+1)*2 ^ h+100 < M)
  (rv : sb+(160*3 ^ pow3CeilExp (2 ^ h)+220)+100 < M) :
  let p2:=2 ^ h
  let sz:=160*3 ^ pow3CeilExp p2+220
  let X:=aS B st.mem xPtr xLen
  af eng prog M base ce st
   ((6*eng.C+200)*((h+1)*(h+4)*5 ^ pow3CeilExp p2+5 ^ pow3CeilExp xLen)) fun st' =>
   a5 44 st st' ∧
   (∀ x,(x < rtBase∨rtBase+(h+1)*p2 ≤ x)->(x < sb∨sb+sz ≤ x)->st'.mem x=st.mem x) ∧
   f8 B st'.mem rtBase A h X:=by
 set p2:=2 ^ h
 set sz:=160*3 ^ pow3CeilExp p2+220
 set X:=aS B st.mem xPtr xLen
 have kU : 1 ≤ p2:=oP h 2 Z
 have vf : h ≤ p2:=by have:=be h;omega
 have h5_p2_pos : 1 ≤ 5 ^ pow3CeilExp p2:=oP _ 5 Z
 have h5_x_pos : 1 ≤ 5 ^ pow3CeilExp xLen:=oP _ 5 Z
 have we : p2.log2=h:=Nat.log2_two_pow
 have qQ : eng.C*(xLen / p2+p2.log2+2)*5 ^ pow3CeilExp p2 ≤
   3*eng.C*5 ^ pow3CeilExp xLen+eng.C*(h+2)*5 ^ pow3CeilExp p2:=by
  rw [we]
  have hdiv:=bF xLen p2 kU
  calc eng.C*(xLen / p2+h+2)*5 ^ pow3CeilExp p2
    = eng.C*((xLen / p2)*5 ^ pow3CeilExp p2)+eng.C*(h+2)*5 ^ pow3CeilExp p2:=by ring
   _ ≤ eng.C*(3*5 ^ pow3CeilExp xLen)+eng.C*(h+2)*5 ^ pow3CeilExp p2:=by
        gcongr
   _ = 3*eng.C*5 ^ pow3CeilExp xLen+eng.C*(h+2)*5 ^ pow3CeilExp p2:=by ring
 have htot : 22+(eng.C*(xLen / p2+p2.log2+2)*5 ^ pow3CeilExp p2 +
   (2+(2+(h*((6*eng.C+180)*(h+4)*5 ^ pow3CeilExp p2)+2)))) ≤
   (6*eng.C+200)*((h+1)*(h+4)*5 ^ pow3CeilExp p2+5 ^ pow3CeilExp xLen):=by
  have h1 : h*((6*eng.C+180)*(h+4)*5 ^ pow3CeilExp p2) ≤
    h*((6*eng.C+200)*(h+4)*5 ^ pow3CeilExp p2) :=
   mL h (mR _ (mR _ (by omega)))
  have h2 : (6*eng.C+200)*((h+1)*(h+4)*5 ^ pow3CeilExp p2+5 ^ pow3CeilExp xLen) =
    h*((6*eng.C+200)*(h+4)*5 ^ pow3CeilExp p2) +
    (6*eng.C+200)*(h+4)*5 ^ pow3CeilExp p2+(6*eng.C+200)*5 ^ pow3CeilExp xLen:=by ring
  have h3 : eng.C*(h+2)*5 ^ pow3CeilExp p2+28 ≤ (6*eng.C+200)*(h+4)*5 ^ pow3CeilExp p2:=by
   have h3a : eng.C*(h+2)+28 ≤ (6*eng.C+200)*(h+4):=by nlinarith
   have h3b:=mR (5 ^ pow3CeilExp p2) h3a
   rw [add_mul] at h3b
   omega
  have h4 : 3*eng.C*5 ^ pow3CeilExp xLen ≤ (6*eng.C+200)*5 ^ pow3CeilExp xLen :=
   mR _ (by omega)
  omega
 dsimp only [ce,bA]
 refine af.weaken ?_ htot (fun _ h' => h')
 clear htot qQ
 have pI : ac M (ag [
   ab aH (a0 a8),
   ab aT (a0 am),
   ab aI (aa (a0 aV) (aw (a0 bP) (a0 aE))),
   ab b0 (a0 aE),
   ab aQ (aa (a0 bW) (aw (a0 bP) (a0 aE)))
  ]) st 22 fun sc =>
   sc.mem=st.mem∧a5 47 st sc ∧
   sc.reg aH=xPtr∧sc.reg aT=xLen ∧
   sc.reg aI=ptBase+h*p2∧sc.reg b0=p2∧sc.reg aQ=rtBase+h*p2:=by
  have hhp2_le : h*p2+p2=(h+1)*p2:=by ring
  dsimp only [ag]
  refine ac.weaken (T:=2+(2+(6+(2+6)))) ?_ (by omega) (fun _ h' => h')
  refine ac.seq (a9 (M:=M) (dst:=aH) (v:=xPtr) Z Z hstd.z
   (by simp [vu];omega) (by simp [vu]) (by omega)) ?_
  intro c1 ⟨hmc1,hca1,hrc1⟩
  have hr0c1 : a5 47 st c1:=fun r hr => hrc1 r (by omega) (by dsimp only [aH];omega)
  refine ac.seq (a9 (M:=M) (dst:=aT) (v:=xLen) Z Z
   (by rw [hr0c1 R_ZERO Z,hstd.z])
   (by simp [hrc1 am Z Z,rq];omega)
   (by simp [hrc1 am Z Z,rq]) (by omega)) ?_
  intro c2 ⟨hmc2,vm,hrc2⟩
  have hr0c2 : a5 47 st c2:=hr0c1.trans (fun r hr => hrc2 r (by omega) (by dsimp only [aT];omega))
  have hca2 : c2.reg aH=xPtr:=by rw [hrc2 aH Z Z,hca1]
  refine ac.seq (a9 (M:=M) (dst:=aI) (v:=ptBase+h*p2) Z Z
   (by rw [hr0c2 R_ZERO Z,hstd.z])
   (by simp [hr0c2 aV Z,nU,hr0c2 bP Z,kt,hr0c2 aE Z,gC];repeat' apply And.intro <;> omega)
   (by simp [hr0c2 aV Z,nU,hr0c2 bP Z,kt,hr0c2 aE Z,gC,p2]) (by omega)) ?_
  intro c3 ⟨hmc3,hcb3,hrc3⟩
  have hr0c3 : a5 47 st c3:=hr0c2.trans (fun r hr => hrc3 r (by omega) (by dsimp only [aI];omega))
  have hca3 : c3.reg aH=xPtr:=by rw [hrc3 aH Z Z,hca2]
  have up : c3.reg aT=xLen:=by rw [hrc3 aT Z Z,vm]
  refine ac.seq (a9 (M:=M) (dst:=b0) (v:=p2) Z Z
   (by rw [hr0c3 R_ZERO Z,hstd.z])
   (by simp [hr0c3 aE Z,gC];omega)
   (by simp [hr0c3 aE Z,gC,p2]) (by omega)) ?_
  intro c4 ⟨hmc4,q5,hrc4⟩
  have hr0c4 : a5 47 st c4:=hr0c3.trans (fun r hr => hrc4 r (by omega) (by dsimp only [b0];omega))
  have hca4 : c4.reg aH=xPtr:=by rw [hrc4 aH Z Z,hca3]
  have ux : c4.reg aT=xLen:=by rw [hrc4 aT Z Z,up]
  have hcb4 : c4.reg aI=ptBase+h*p2:=by rw [hrc4 aI Z Z,hcb3]
  refine ac.weaken (a9 (M:=M) (dst:=aQ) (v:=rtBase+h*p2) Z Z
   (by rw [hr0c4 R_ZERO Z,hstd.z])
   (by simp [hr0c4 bW Z,nZ,hr0c4 bP Z,kt,hr0c4 aE Z,gC];repeat' apply And.intro <;> omega)
   (by simp [hr0c4 bW Z,nZ,hr0c4 bP Z,kt,hr0c4 aE Z,gC,p2]) (by omega))
   (le_refl _) ?_
  intro c5 ⟨hmc5,hco5,hrc5⟩
  exact ⟨by rw [hmc5,hmc4,hmc3,hmc2,hmc1],
   hr0c4.trans (fun r hr => hrc5 r (by omega) (by dsimp only [aQ];omega)),
   by rw [hrc5 aH Z Z,hca4],
   by rw [hrc5 aT Z Z,ux],
   by rw [hrc5 aI Z Z,hcb4],
   by rw [hrc5 b0 Z Z,q5],hco5⟩
 refine af.seq (af.ofBasic pI) ?_
 intro sc ⟨hmc,hrc,hca,hcla,hcb,hclb,hco⟩
 have hPT_root:=hPT h (le_refl h) 0 (by simp)
 simp only [zero_mul,Nat.add_zero] at hPT_root
 have hhp2_eq : h*p2+p2=(h+1)*p2:=by ring
 refine af.seq (e8 (eng:=eng) (prog:=prog) (M:=M) (B:=B) (sb:=sb)
  (a:=xPtr) (la:=xLen) (b:=ptBase+h*p2) (lb:=p2) (o:=rtBase+h*p2) (st:=sc)
  hB hM4 (hrc.std Z hstd) (by rw [hrc az Z,hsb]) hca hcla hcb hclb hco
  ⟨kU,by rw [hmc,hPT_root.2];exact f2 gB h 0⟩
  (by rw [hmc];exact hvX) (by rw [hmc];exact hPT_root.1)
  vF
  (by rcases hdisjSbP with h' | h' <;> [exact Or.inl (by omega);exact Or.inr (by omega)])
  (by rcases hdisjSbR with h' | h' <;> [exact Or.inl (by omega);exact Or.inr (by omega)])
  hM_x (by omega) (by omega) rv) ?_
 intro s1 ⟨hr1,hm1,hvR1,v5⟩
 rw [hmc,hPT_root.2] at v5
 have hr01 : a5 47 st s1:=hrc.trans (a5.mono Z hr1)
 have hstd1:=hr01.std Z hstd
 refine af.seq (eF (M:=M) (dst:=b5) (v:=h) Z Z hstd1.z
  (by simp [hr01 bP Z,kt];omega) (by simp [hr01 bP Z,kt]) (by omega)) ?_
 intro s2 ⟨hm12,kg,hr12⟩
 have hr02 : a5 44 st s2:=hr01.mono Z |>.trans (fun r hr => hr12 r (by omega) (by dsimp only [b5];omega))
 refine af.seq (eF (M:=M) (dst:=ax) (v:=p2) Z Z
  (by rw [hr02 R_ZERO Z,hstd.z])
  (by simp [hr02 aE Z,gC];omega) (by simp [hr02 aE Z,gC,p2]) (by omega)) ?_
 intro s3 ⟨hm23,jS,hr23⟩
 have hr03 : a5 44 st s3:=hr02.trans (fun r hr => hr23 r (by omega) (by dsimp only [ax];omega))
 have mG : s3.reg b5=h:=by rw [hr23 b5 Z Z,kg]
 have me : ∀ x,(x < rtBase∨rtBase+(h+1)*p2 ≤ x)->(x < sb∨sb+sz ≤ x)->s3.mem x=st.mem x :=
  fun x hxr hxs => by
   rw [hm23,hm12,hm1 x (by rcases hxr with h' | h' <;> [exact Or.inl (by omega);exact Or.inr (by omega)]) hxs,hmc]
 have hRT3 : ∀ l,h ≤ l->l ≤ h->∀ u < 2 ^ (h - l),
   aN B s3.mem (rtBase+l*p2+u*2 ^ l) (2 ^ l) ∧
   aS B s3.mem (rtBase+l*p2+u*2 ^ l) (2 ^ l)=X % aY A l u:=by
  intro l hl1 hl2 u hu
  have hle : l=h:=by omega
  subst hle
  have hu0 : u=0:=by simp at hu;omega
  subst hu0
  simp only [zero_mul,Nat.add_zero]
  rw [hm23,hm12]
  exact ⟨hvR1,v5⟩
 suffices jL : ∀ (lvl : ℕ) (s : State),
   lvl ≤ h->a5 44 st s->s.reg b5=lvl->s.reg ax=2 ^ lvl →
   (∀ x,(x < rtBase∨rtBase+(h+1)*p2 ≤ x)->(x < sb∨sb+sz ≤ x)->s.mem x=st.mem x) →
   (∀ l,lvl ≤ l->l ≤ h->∀ u < 2 ^ (h - l),
    aN B s.mem (rtBase+l*p2+u*2 ^ l) (2 ^ l) ∧
    aS B s.mem (rtBase+l*p2+u*2 ^ l) (2 ^ l)=X % aY A l u) →
   af eng prog M _ (.whileLT R_ZERO b5 (bA [
    .basic (ag [
     ab b5 (ff (a0 b5) (ad 1)),
     ab ax (f1 (a0 ax) (ad 2)),
     aC b3 0
    ]),
    .whileLT b3 aE (bA [
     .basic (ag [
      ab aI (aa (aa (a0 aV) (aw (a0 b5) (a0 aE))) (a0 b3)),
      ab b0 (a0 ax),
      ab aQ (aa (aa (a0 bW) (aw (a0 b5) (a0 aE))) (a0 b3)),
      ab aH (aa (a0 aQ) (a0 aE)),
      ab aT (aw (ad 2) (a0 ax))
     ]),
     .call true,
     .basic (ag [
      ab aI (aa (a0 aI) (a0 ax)),
      ab aQ (aa (a0 aQ) (a0 ax))
     ]),
     .call true,
     .basic (ab b3 (aa (a0 b3) (aw (ad 2) (a0 ax))))
    ])
   ])) s (lvl*((6*eng.C+180)*(h+4)*5 ^ pow3CeilExp p2)+2) fun st' =>
    a5 44 st st' ∧
    (∀ x,(x < rtBase∨rtBase+(h+1)*p2 ≤ x)->(x < sb∨sb+sz ≤ x)->st'.mem x=st.mem x) ∧
    f8 B st'.mem rtBase A h X by
  exact jL h s3 (le_refl h) hr03 mG jS me hRT3
 intro lvl
 induction lvl with
 | zero =>
   intro s _ hr0 fX _ fC q9
   simp only [zero_mul,Nat.zero_add]
   refine af.whileLT_done (by rw [hr0 R_ZERO Z,hstd.z,fX])
    ⟨hr0,fC,fun l hl u hu => q9 l (Nat.zero_le l) hl u hu⟩
 | succ l ih_out =>
   intro s a2j hr0 fX jH fC q9
   set step:=2 ^ l
   set ncount:=2 ^ (h - (l+1))
   have gh : 1 ≤ step:=oP l 2 Z
   have mE : step ≤ p2:=pR Z (by omega)
   have fP : 2*step=2 ^ (l+1):=by dsimp only [step];rw [pow_succ']
   have j8 : ncount*(2*step)=p2:=by
    dsimp only [ncount,step,p2]
    rw [← pow_succ',← pow_add,Nat.sub_add_cancel (by omega)]
   have jO : ncount ≤ p2 / step:=by
    have h1 : ncount*step ≤ p2:=by rw [← j8];exact mL ncount (by omega)
    exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
   have jM : ncount*5 ^ pow3CeilExp step ≤ 3*5 ^ pow3CeilExp p2 :=
    le_trans (mR _ jO) (bF p2 step gh)
   have gG : 160*3 ^ pow3CeilExp step+220 ≤ sz:=by
    have:=b6 mE
    have:=pR (Z : 1 ≤ 3) this
    dsimp only [sz];omega
   have hdisjSbP_s : sb+(160*3 ^ pow3CeilExp step+220) ≤ ptBase∨ptBase+(h+1)*p2 ≤ sb :=
    hdisjSbP.elim (fun h' => Or.inl (le_trans (Nat.add_le_add_left gG sb) h')) Or.inr
   have hdisjSbR_s : sb+(160*3 ^ pow3CeilExp step+220) ≤ rtBase∨rtBase+(h+1)*p2 ≤ sb :=
    hdisjSbR.elim (fun h' => Or.inl (le_trans (Nat.add_le_add_left gG sb) h')) Or.inr
   have p5 : sb+(160*3 ^ pow3CeilExp step+220)+100 < M :=
    lt_of_le_of_lt (aR (Nat.add_le_add_left gG sb) 100) rv
   have wv : (l+2)*p2 ≤ (h+1)*p2:=mR p2 (by omega)
   have sO : p2 ≤ (h+1)*p2:=Nat.le_mul_of_pos_left p2 (by omega)
   have wg : (l+1)*p2=l*p2+p2:=by ring
   have vZ : (l+2)*p2=(l+1)*p2+p2:=by ring
   have x4 : bC B s.mem ptBase A h:=hPT.of_mem fun a h1 h2 => by
    have h2' : a < ptBase+(h+1)*p2:=h2
    exact fC a (hdisjPR.elim (fun h' => Or.inl (by omega)) (fun h' => Or.inr (by omega)))
     (hdisjSbP.elim (fun h' => Or.inr (by omega)) (fun h' => Or.inl (by omega)))
   have px : 10+(ncount*((2*eng.C+55)*(h+4)*5 ^ pow3CeilExp step)+2)+2 ≤
     (6*eng.C+180)*(h+4)*5 ^ pow3CeilExp p2:=by
    have h1 : ncount*((2*eng.C+55)*(h+4)*5 ^ pow3CeilExp step) =
      (2*eng.C+55)*(h+4)*(ncount*5 ^ pow3CeilExp step):=by ring
    have h2 : (2*eng.C+55)*(h+4)*(ncount*5 ^ pow3CeilExp step) ≤
      (2*eng.C+55)*(h+4)*(3*5 ^ pow3CeilExp p2) :=
     mL _ jM
    have h3 : (2*eng.C+55)*(h+4)*(3*5 ^ pow3CeilExp p2) =
      (6*eng.C+165)*(h+4)*5 ^ pow3CeilExp p2:=by ring
    have h4 : (6*eng.C+165)*(h+4)*5 ^ pow3CeilExp p2+15*(h+4)*5 ^ pow3CeilExp p2 =
      (6*eng.C+180)*(h+4)*5 ^ pow3CeilExp p2:=by ring
    have h5 : 14 ≤ 15*(h+4)*5 ^ pow3CeilExp p2:=by
     have : 15 ≤ 15*(h+4):=Nat.le_mul_of_pos_right 15 (by omega)
     have : 15 ≤ 15*(h+4)*5 ^ pow3CeilExp p2:=le_trans this (Nat.le_mul_of_pos_right _ (by omega))
     omega
    omega
   refine af.weaken (T:=(10+(ncount*((2*eng.C+55)*(h+4)*5 ^ pow3CeilExp step)+2))+2 +
     (l*((6*eng.C+180)*(h+4)*5 ^ pow3CeilExp p2)+2)) ?_
    (by
     have : (l+1)*((6*eng.C+180)*(h+4)*5 ^ pow3CeilExp p2) =
       (6*eng.C+180)*(h+4)*5 ^ pow3CeilExp p2 +
       l*((6*eng.C+180)*(h+4)*5 ^ pow3CeilExp p2):=by ring
     omega) (fun _ h' => h')
   refine af.whileLT_step (P:=fun si1 =>
    a5 44 st si1∧si1.reg b5=l∧si1.reg ax=step ∧
    (∀ x,(x < rtBase∨rtBase+(h+1)*p2 ≤ x)->(x < sb∨sb+sz ≤ x)->si1.mem x=st.mem x) ∧
    (∀ l',l ≤ l'->l' ≤ h->∀ u < 2 ^ (h - l'),
     aN B si1.mem (rtBase+l'*p2+u*2 ^ l') (2 ^ l') ∧
     aS B si1.mem (rtBase+l'*p2+u*2 ^ l') (2 ^ l')=X % aY A l' u))
    (by rw [hr0 R_ZERO Z,hstd.z,fX];omega) ?_ ?_
   .
    have un : ac M (ag [
      ab b5 (ff (a0 b5) (ad 1)),
      ab ax (f1 (a0 ax) (ad 2)),
      aC b3 0
     ]) s 10 fun si0 =>
      si0.mem=s.mem∧a5 44 s si0 ∧
      si0.reg b5=l∧si0.reg ax=step∧si0.reg b3=0:=by
     dsimp only [ag]
     have hstd_s:=hr0.std Z hstd
     refine ac.weaken (T:=4+(4+1)) ?_ (by omega) (fun _ h' => h')
     refine ac.seq (a9 (M:=M) (dst:=b5) (v:=l) Z Z hstd_s.z
      (by simp [fX];repeat' apply And.intro <;> omega) (by simp [fX]) (by omega)) ?_
     intro p1 ⟨hmp1,uC,hrp1⟩
     have hr0p1 : a5 44 s p1:=fun r hr => hrp1 r (by omega) (by dsimp only [b5];omega)
     refine ac.seq (a9 (M:=M) (dst:=ax) (v:=step) Z Z
      (by rw [hr0p1 R_ZERO Z,hstd_s.z])
      (by simp [hrp1 ax Z Z,jH];repeat' apply And.intro <;> omega)
      (by simp [hrp1 ax Z Z,jH,← fP]) (by omega)) ?_
     intro p2' ⟨hmp2,mB,hrp2⟩
     have hr0p2 : a5 44 s p2':=hr0p1.trans (fun r hr => hrp2 r (by omega) (by dsimp only [ax];omega))
     refine ⟨{ p2' with reg:=update p2'.reg b3 (0 % M) },1,Eval.const b3 0 p2',le_refl _,
      by rw [hmp2,hmp1],
      hr0p2.trans (fun r hr => by simp [uN (show r≠b3 by dsimp only [b3];omega)]),
      by simp [uN (Z : b5≠b3),hrp2 b5 Z Z,uC],
      by simp [uN (Z : ax≠b3),mB],
      by simp [mLt (by omega : 0 < M)]⟩
    refine af.seq (af.ofBasic un) ?_
    intro si0 ⟨hmi0,hri0,uq,rz,z7⟩
    have p6 : a5 46 si0 si0:=fun _ _ => rfl
    have gr : ∀ (b_in irem u : ℕ) (si : State),
      u+irem=ncount->a5 46 si0 si->si.reg b3=u*(2*step) →
      (∀ x,(x < rtBase+l*p2∨rtBase+l*p2+u*(2*step) ≤ x) →
       (x < sb∨sb+sz ≤ x)->si.mem x=s.mem x) →
      (∀ v < 2*u,aN B si.mem (rtBase+l*p2+v*step) step ∧
       aS B si.mem (rtBase+l*p2+v*step) step=X % aY A l v) →
      af eng prog M b_in (.whileLT b3 aE (bA [
       .basic (ag [
        ab aI (aa (aa (a0 aV) (aw (a0 b5) (a0 aE))) (a0 b3)),
        ab b0 (a0 ax),
        ab aQ (aa (aa (a0 bW) (aw (a0 b5) (a0 aE))) (a0 b3)),
        ab aH (aa (a0 aQ) (a0 aE)),
        ab aT (aw (ad 2) (a0 ax))
       ]),
       .call true,
       .basic (ag [
        ab aI (aa (a0 aI) (a0 ax)),
        ab aQ (aa (a0 aQ) (a0 ax))
       ]),
       .call true,
       .basic (ab b3 (aa (a0 b3) (aw (ad 2) (a0 ax))))
      ])) si (irem*((2*eng.C+55)*(h+4)*5 ^ pow3CeilExp step)+2) fun si' =>
       a5 46 si0 si' ∧
       (∀ x,(x < rtBase+l*p2∨rtBase+(l+1)*p2 ≤ x) →
        (x < sb∨sb+sz ≤ x)->si'.mem x=s.mem x) ∧
       (∀ v < 2*ncount,aN B si'.mem (rtBase+l*p2+v*step) step ∧
        aS B si'.mem (rtBase+l*p2+v*step) step=X % aY A l v):=by
     intro b_in irem
     induction irem with
     | zero =>
       intro u si hu hreg_i gg hm_i gT
       have hueq : u=ncount:=by omega
       subst hueq
       have gx : si.reg aE=p2:=by rw [hreg_i aE Z,hri0 aE Z,hr0 aE Z,gC]
       simp only [zero_mul,Nat.zero_add]
       refine af.whileLT_done (by rw [gg,gx,j8])
        ⟨hreg_i,fun x hx hxs => hm_i x (by
         have : (l+1)*p2=l*p2+p2:=by ring
         rw [j8];omega) hxs,gT⟩
     | succ irem ih_in =>
       intro u si hu hreg_i gg hm_i gT
       set off:=u*(2*step)
       have wx : off+2*step ≤ p2:=by
        have h1 : (u+1)*(2*step) ≤ ncount*(2*step):=mR _ (by omega)
        have h2 : (u+1)*(2*step)=off+2*step:=by dsimp only [off];ring
        omega
       have hreg_st_i : a5 44 st si:=(hr0.trans hri0).trans (a5.mono Z hreg_i)
       have hstd_i:=hreg_st_i.std Z hstd
       have nh : si.reg aV=ptBase:=by rw [hreg_st_i aV Z,nU]
       have xw : si.reg bW=rtBase:=by rw [hreg_st_i bW Z,nZ]
       have gx : si.reg aE=p2:=by rw [hreg_st_i aE Z,gC]
       have pG : si.reg az=sb:=by rw [hreg_st_i az Z,hsb]
       have hJ : si.reg b5=l:=by rw [hreg_i b5 Z,uq]
       have fN : si.reg ax=step:=by rw [hreg_i ax Z,rz]
       set bL:=ptBase+l*p2+off
       set bR:=bL+step
       set oL:=rtBase+l*p2+off
       set oR:=oL+step
       set aP:=oL+p2
       have nD : aP=rtBase+(l+1)*p2+u*2 ^ (l+1):=by dsimp only [aP,oL,off,step];rw [pow_succ'];ring
       have ug : bL=ptBase+l*p2+(2*u)*step:=by dsimp only [bL,off];ring
       have u0 : bR=ptBase+l*p2+(2*u+1)*step:=by dsimp only [bR,bL,off];ring
       have y8 : oL=rtBase+l*p2+(2*u)*step:=by dsimp only [oL,off];ring
       have zp : oR=rtBase+l*p2+(2*u+1)*step:=by dsimp only [oR,oL,off];ring
       have hlt_l : l*p2+off+2*step ≤ (l+1)*p2:=by omega
       have hlt_l1 : (l+1)*p2+off+2*step ≤ (l+2)*p2:=by omega
       have uD : rtBase ≤ aP:=by omega
       have qf : aP+2*step ≤ rtBase+(h+1)*p2:=by omega
       have y5 : ptBase ≤ bL:=by omega
       have vK : bL+step ≤ ptBase+(h+1)*p2:=by omega
       have yI : ptBase ≤ bR:=by omega
       have tJ : bR+step ≤ ptBase+(h+1)*p2:=by omega
       have uu : rtBase ≤ oL:=by omega
       have pa : oL+step ≤ rtBase+(h+1)*p2:=by omega
       have zA : rtBase ≤ oR:=by omega
       have uf : oR+step ≤ rtBase+(h+1)*p2:=by omega
       have hMaP : aP+2*step+100 < M:=lt_of_le_of_lt (aR qf 100) vJ
       have hMbL : bL+step+100 < M:=lt_of_le_of_lt (aR vK 100) sm
       have hMbR : bR+step+100 < M:=lt_of_le_of_lt (aR tJ 100) sm
       have hMoL : oL+step+100 < M:=lt_of_le_of_lt (aR pa 100) vJ
       have hMoR : oR+step+100 < M:=lt_of_le_of_lt (aR uf 100) vJ
       have sE : step.log2=l:=Nat.log2_two_pow
       have sH : 2*step / step=2:=by rw [Nat.mul_div_cancel _ (by omega)]
       have hcall_cost : eng.C*(2*step / step+step.log2+2)*5 ^ pow3CeilExp step ≤
         eng.C*(h+4)*5 ^ pow3CeilExp step:=by
        rw [sH,sE]
        exact mR _ (mL _ (by omega))
       have ju : (32+(eng.C*(2*step / step+step.log2+2)*5 ^ pow3CeilExp step +
         (8+(eng.C*(2*step / step+step.log2+2)*5 ^ pow3CeilExp step+7))))+2 +
         (irem*((2*eng.C+55)*(h+4)*5 ^ pow3CeilExp step)+2) ≤
         (irem+1)*((2*eng.C+55)*(h+4)*5 ^ pow3CeilExp step)+2:=by
        have h5s : 1 ≤ 5 ^ pow3CeilExp step:=oP _ 5 Z
        have h1 : (irem+1)*((2*eng.C+55)*(h+4)*5 ^ pow3CeilExp step) =
          (2*eng.C+55)*(h+4)*5 ^ pow3CeilExp step +
          irem*((2*eng.C+55)*(h+4)*5 ^ pow3CeilExp step):=by ring
        have h2 : (2*eng.C+55)*(h+4)*5 ^ pow3CeilExp step =
          2*(eng.C*(h+4)*5 ^ pow3CeilExp step)+55*(h+4)*5 ^ pow3CeilExp step:=by ring
        have h3 : 49 ≤ 55*(h+4)*5 ^ pow3CeilExp step:=by
         have : 55 ≤ 55*(h+4):=Nat.le_mul_of_pos_right 55 (by omega)
         have : 55 ≤ 55*(h+4)*5 ^ pow3CeilExp step:=le_trans this (Nat.le_mul_of_pos_right _ (by omega))
         omega
        omega
       refine af.weaken (T:=(32+(eng.C*(2*step / step+step.log2+2)*5 ^ pow3CeilExp step +
         (8+(eng.C*(2*step / step+step.log2+2)*5 ^ pow3CeilExp step+7))))+2 +
         (irem*((2*eng.C+55)*(h+4)*5 ^ pow3CeilExp step)+2)) ?_ ju (fun _ h' => h')
       refine af.whileLT_step (P:=fun se =>
        a5 46 si0 se∧se.reg b3=(u+1)*(2*step) ∧
        (∀ x,(x < rtBase+l*p2∨rtBase+l*p2+(u+1)*(2*step) ≤ x) →
         (x < sb∨sb+sz ≤ x)->se.mem x=s.mem x) ∧
        (∀ v < 2*(u+1),aN B se.mem (rtBase+l*p2+v*step) step ∧
         aS B se.mem (rtBase+l*p2+v*step) step=X % aY A l v))
        (by rw [gg,gx];omega) ?_ ?_
       .
        have wd : ac M (ag [
          ab aI (aa (aa (a0 aV) (aw (a0 b5) (a0 aE))) (a0 b3)),
          ab b0 (a0 ax),
          ab aQ (aa (aa (a0 bW) (aw (a0 b5) (a0 aE))) (a0 b3)),
          ab aH (aa (a0 aQ) (a0 aE)),
          ab aT (aw (ad 2) (a0 ax))
         ]) si 32 fun cL =>
          cL.mem=si.mem∧a5 47 si cL ∧
          cL.reg aH=aP∧cL.reg aT=2*step ∧
          cL.reg aI=bL∧cL.reg b0=step∧cL.reg aQ=oL:=by
         dsimp only [ag]
         refine ac.weaken (T:=8+(2+(8+(4+4)))) ?_ (by omega) (fun _ h' => h')
         refine ac.seq (a9 (M:=M) (dst:=aI) (v:=bL) Z Z hstd_i.z
          (by simp [nh,hJ,gx,gg];repeat' apply And.intro <;> omega)
          (by simp [nh,hJ,gx,gg,bL,off]) (by omega)) ?_
         intro c1 ⟨hmc1,hcb1,hrc1⟩
         have hr0c1 : a5 47 si c1:=fun r hr => hrc1 r (by omega) (by dsimp only [aI];omega)
         refine ac.seq (a9 (M:=M) (dst:=b0) (v:=step) Z Z
          (by rw [hr0c1 R_ZERO Z,hstd_i.z])
          (by simp [hr0c1 ax Z,fN];omega)
          (by simp [hr0c1 ax Z,fN]) (by omega)) ?_
         intro c2 ⟨hmc2,a2a,hrc2⟩
         have hr0c2 : a5 47 si c2:=hr0c1.trans (fun r hr => hrc2 r (by omega) (by dsimp only [b0];omega))
         have hcb2 : c2.reg aI=bL:=by rw [hrc2 aI Z Z,hcb1]
         refine ac.seq (a9 (M:=M) (dst:=aQ) (v:=oL) Z Z
          (by rw [hr0c2 R_ZERO Z,hstd_i.z])
          (by simp [hr0c2 bW Z,xw,hr0c2 b5 Z,hJ,hr0c2 aE Z,gx,hr0c2 b3 Z,gg];repeat' apply And.intro <;> omega)
          (by simp [hr0c2 bW Z,xw,hr0c2 b5 Z,hJ,hr0c2 aE Z,gx,hr0c2 b3 Z,gg,oL,off]) (by omega)) ?_
         intro c3 ⟨hmc3,hco3,hrc3⟩
         have hr0c3 : a5 47 si c3:=hr0c2.trans (fun r hr => hrc3 r (by omega) (by dsimp only [aQ];omega))
         have hcb3 : c3.reg aI=bL:=by rw [hrc3 aI Z Z,hcb2]
         have a1u : c3.reg b0=step:=by rw [hrc3 b0 Z Z,a2a]
         refine ac.seq (a9 (M:=M) (dst:=aH) (v:=aP) Z Z
          (by rw [hr0c3 R_ZERO Z,hstd_i.z])
          (by simp [hco3,hr0c3 aE Z,gx];repeat' apply And.intro <;> omega)
          (by simp [hco3,hr0c3 aE Z,gx,aP]) (by omega)) ?_
         intro c4 ⟨hmc4,hca4,hrc4⟩
         have hr0c4 : a5 47 si c4:=hr0c3.trans (fun r hr => hrc4 r (by omega) (by dsimp only [aH];omega))
         have hcb4 : c4.reg aI=bL:=by rw [hrc4 aI Z Z,hcb3]
         have q5 : c4.reg b0=step:=by rw [hrc4 b0 Z Z,a1u]
         have hco4 : c4.reg aQ=oL:=by rw [hrc4 aQ Z Z,hco3]
         refine ac.weaken (a9 (M:=M) (dst:=aT) (v:=2*step) Z Z
          (by rw [hr0c4 R_ZERO Z,hstd_i.z])
          (by simp [hr0c4 ax Z,fN];repeat' apply And.intro <;> omega)
          (by simp [hr0c4 ax Z,fN]) (by omega)) (le_refl _) ?_
         intro c5 ⟨hmc5,a1c,hrc5⟩
         exact ⟨by rw [hmc5,hmc4,hmc3,hmc2,hmc1],
          hr0c4.trans (fun r hr => hrc5 r (by omega) (by dsimp only [aT];omega)),
          by rw [hrc5 aH Z Z,hca4],a1c,
          by rw [hrc5 aI Z Z,hcb4],
          by rw [hrc5 b0 Z Z,q5],
          by rw [hrc5 aQ Z Z,hco4]⟩
        refine af.seq (af.ofBasic wd) ?_
        intro cL ⟨hmcL,hrcL,hcaL,xh,hcbL,xe,hcoL⟩
        have qj : 2*u < 2 ^ (h - l):=by
         have : 2 ^ (h - l)=2*ncount:=by dsimp only [ncount];rw [← pow_succ',show h - (l+1)+1=h - l by omega]
         omega
        have nS : 2*u+1 < 2 ^ (h - l):=by
         have : 2 ^ (h - l)=2*ncount:=by dsimp only [ncount];rw [← pow_succ',show h - (l+1)+1=h - l by omega]
         omega
        have hRT_par:=q9 (l+1) (le_refl _) a2j u (by omega)
        have hPT_L:=x4 l (by omega) (2*u) qj
        have hPT_R:=x4 l (by omega) (2*u+1) nS
        have gJ : ∀ x,ptBase ≤ x->x < ptBase+(h+1)*p2->x < sb∨sb+sz ≤ x :=
         fun x h1 h2 => hdisjSbP.elim (fun h' => Or.inr (le_trans h' h1)) (fun h' => Or.inl (lt_of_lt_of_le h2 h'))
        have pQ : ∀ x,rtBase ≤ x->x < rtBase+(h+1)*p2->x < sb∨sb+sz ≤ x :=
         fun x h1 h2 => hdisjSbR.elim (fun h' => Or.inr (le_trans h' h1)) (fun h' => Or.inl (lt_of_lt_of_le h2 h'))
        have n7 : ∀ x,ptBase ≤ x->x < ptBase+(h+1)*p2 →
          x < sb∨sb+(160*3 ^ pow3CeilExp step+220) ≤ x :=
         fun x h1 h2 => hdisjSbP_s.elim (fun h' => Or.inr (le_trans h' h1)) (fun h' => Or.inl (lt_of_lt_of_le h2 h'))
        have gD : ∀ x,rtBase ≤ x->x < rtBase+(h+1)*p2 →
          x < sb∨sb+(160*3 ^ pow3CeilExp step+220) ≤ x :=
         fun x h1 h2 => hdisjSbR_s.elim (fun h' => Or.inr (le_trans h' h1)) (fun h' => Or.inl (lt_of_lt_of_le h2 h'))
        have ky : ∀ j < 2*step,cL.mem (aP+j)=s.mem (aP+j):=fun j hj => by
         rw [hmcL];exact hm_i _ (Or.inr (by omega)) (pQ _ (by omega) (by omega))
        have rr : ∀ j < step,cL.mem (bL+j)=s.mem (bL+j):=fun j hj => by
         rw [hmcL]
         exact hm_i _ (hdisjPR.elim (fun h' => Or.inl (by omega)) (fun h' => Or.inr (by omega)))
          (gJ _ (by omega) (by omega))
        have a1H : aN B cL.mem aP (2*step):=fun j hj => by
         rw [ky j hj,nD];exact hRT_par.1 j (by rw [← fP];exact hj)
        have vY : aS B cL.mem aP (2*step)=X % aY A (l+1) u:=by
         rw [aZ ky,nD,fP];exact hRT_par.2
        have a1v : aN B cL.mem bL step:=fun j hj => by
         rw [rr j hj,ug];exact hPT_L.1 j hj
        have rG : aS B cL.mem bL step=aY A l (2*u):=by
         rw [aZ rr,ug];exact hPT_L.2
        refine af.seq (e8 (eng:=eng) (prog:=prog) (M:=M) (B:=B) (sb:=sb)
         (a:=aP) (la:=2*step) (b:=bL) (lb:=step) (o:=oL) (st:=cL)
         hB hM4 (hrcL.std Z hstd_i) (by rw [hrcL az Z,pG])
         hcaL xh hcbL xe hcoL
         ⟨gh,by rw [rG];exact f2 gB l (2*u)⟩
         a1H a1v
         (hdisjSbR_s.elim (fun h' => Or.inl (le_trans h' uD)) (fun h' => Or.inr (le_trans qf h')))
         (hdisjSbP_s.elim (fun h' => Or.inl (le_trans h' y5)) (fun h' => Or.inr (le_trans vK h')))
         (hdisjSbR_s.elim (fun h' => Or.inl (le_trans h' uu)) (fun h' => Or.inr (le_trans pa h')))
         hMaP hMbL hMoL p5) ?_
        intro dL ⟨hrdL,hmdL,a18,wZ⟩
        have hr_i_dL : a5 47 si dL:=hrcL.trans (a5.mono Z hrdL)
        have wC : ac M (ag [
          ab aI (aa (a0 aI) (a0 ax)),
          ab aQ (aa (a0 aQ) (a0 ax))
         ]) dL 8 fun cR =>
          cR.mem=dL.mem∧a5 47 dL cR ∧
          cR.reg aH=aP∧cR.reg aT=2*step ∧
          cR.reg aI=bR∧cR.reg b0=step∧cR.reg aQ=oR:=by
         dsimp only [ag]
         have hstd_dL:=hr_i_dL.std Z hstd_i
         refine ac.weaken (T:=4+4) ?_ (by omega) (fun _ h' => h')
         refine ac.seq (a9 (M:=M) (dst:=aI) (v:=bR) Z Z hstd_dL.z
          (by simp [hrdL aI Z,hcbL,hr_i_dL ax Z,fN];repeat' apply And.intro <;> omega)
          (by simp [hrdL aI Z,hcbL,hr_i_dL ax Z,fN,bR]) (by omega)) ?_
         intro c1 ⟨hmc1,hcb1,hrc1⟩
         have hr0c1 : a5 47 dL c1:=fun r hr => hrc1 r (by omega) (by dsimp only [aI];omega)
         refine ac.weaken (a9 (M:=M) (dst:=aQ) (v:=oR) Z Z
          (by rw [hr0c1 R_ZERO Z,hstd_dL.z])
          (by simp [hrc1 aQ Z Z,hrdL aQ Z,hcoL,hr0c1 ax Z,hr_i_dL ax Z,fN];repeat' apply And.intro <;> omega)
          (by simp [hrc1 aQ Z Z,hrdL aQ Z,hcoL,hr0c1 ax Z,hr_i_dL ax Z,fN,oR]) (by omega))
          (le_refl _) ?_
         intro c2 ⟨hmc2,hco2,hrc2⟩
         exact ⟨by rw [hmc2,hmc1],
          hr0c1.trans (fun r hr => hrc2 r (by omega) (by dsimp only [aQ];omega)),
          by rw [hrc2 aH Z Z,hrc1 aH Z Z,hrdL aH Z,hcaL],
          by rw [hrc2 aT Z Z,hrc1 aT Z Z,hrdL aT Z,xh],
          by rw [hrc2 aI Z Z,hcb1],
          by rw [hrc2 b0 Z Z,hrc1 b0 Z Z,hrdL b0 Z,xe],hco2⟩
        refine af.seq (af.ofBasic wC) ?_
        intro cR ⟨hmcR,hrcR,hcaR,zU,hcbR,a29,hcoR⟩
        have hr_i_cR : a5 47 si cR:=hr_i_dL.trans hrcR
        have nr : ∀ j < 2*step,cR.mem (aP+j)=s.mem (aP+j):=fun j hj => by
         rw [hmcR,hmdL _ (Or.inr (by omega)) (gD _ (by omega) (by omega)),ky j hj]
        have rA : ∀ j < step,cR.mem (bR+j)=s.mem (bR+j):=fun j hj => by
         rw [hmcR,hmdL _ (hdisjPR.elim (fun h' => Or.inl (by omega)) (fun h' => Or.inr (by omega)))
          (n7 _ (by omega) (by omega)),hmcL]
         exact hm_i _ (hdisjPR.elim (fun h' => Or.inl (by omega)) (fun h' => Or.inr (by omega)))
          (gJ _ (by omega) (by omega))
        have a0W : aN B cR.mem aP (2*step):=fun j hj => by
         rw [nr j hj,nD];exact hRT_par.1 j (by rw [← fP];exact hj)
        have w1 : aS B cR.mem aP (2*step)=X % aY A (l+1) u:=by
         rw [aZ nr,nD,fP];exact hRT_par.2
        have a0T : aN B cR.mem bR step:=fun j hj => by
         rw [rA j hj,u0];exact hPT_R.1 j hj
        have sC : aS B cR.mem bR step=aY A l (2*u+1):=by
         rw [aZ rA,u0];exact hPT_R.2
        have sA : (u+1)*(2*step)=off+2*step:=by dsimp only [off];ring
        refine af.seq (e8 (eng:=eng) (prog:=prog) (M:=M) (B:=B) (sb:=sb)
         (a:=aP) (la:=2*step) (b:=bR) (lb:=step) (o:=oR) (st:=cR)
         hB hM4 (hr_i_cR.std Z hstd_i) (by rw [hr_i_cR az Z,pG])
         hcaR zU hcbR a29 hcoR
         ⟨gh,by rw [sC];exact f2 gB l (2*u+1)⟩
         a0W a0T
         (hdisjSbR_s.elim (fun h' => Or.inl (le_trans h' uD)) (fun h' => Or.inr (le_trans qf h')))
         (hdisjSbP_s.elim (fun h' => Or.inl (le_trans h' yI)) (fun h' => Or.inr (le_trans tJ h')))
         (hdisjSbR_s.elim (fun h' => Or.inl (le_trans h' zA)) (fun h' => Or.inr (le_trans uf h')))
         hMaP hMbR hMoR p5) ?_
        intro dR ⟨hrdR,hmdR,a0p,w3⟩
        have hr_i_dR : a5 47 si dR:=hr_i_cR.trans (a5.mono Z hrdR)
        refine af.weaken (eF (M:=M) (dst:=b3) (v:=(u+1)*(2*step)) Z Z
         (by rw [hr_i_dR R_ZERO Z,hstd_i.z])
         (by simp [hr_i_dR b3 Z,gg,hr_i_dR ax Z,fN];repeat' apply And.intro <;> omega)
         (by simp [hr_i_dR b3 Z,gg,hr_i_dR ax Z,fN,off];ring)
         (by omega)) Z ?_
        intro se ⟨hme,mu,hre⟩
        refine ⟨hreg_i.trans (hr_i_dR.mono Z |>.trans (fun r hr => hre r (by omega) (by dsimp only [b3];omega))),
         mu,?_,?_⟩
        .
         intro x hx hxs
         have hxoR : x < oR∨oR+step ≤ x :=
          hx.elim (fun h' => Or.inl (lt_of_lt_of_le h' (by dsimp only [oR,oL];omega)))
           (fun h' => Or.inr (le_trans (by dsimp only [oR,oL];omega) h'))
         have hxoL : x < oL∨oL+step ≤ x :=
          hx.elim (fun h' => Or.inl (lt_of_lt_of_le h' (by dsimp only [oL];omega)))
           (fun h' => Or.inr (le_trans (by dsimp only [oL];omega) h'))
         have hxi : x < rtBase+l*p2∨rtBase+l*p2+u*(2*step) ≤ x :=
          hx.elim Or.inl (fun h' => Or.inr (le_trans (by dsimp only [off] at sA;omega) h'))
         have hxs' : x < sb∨sb+(160*3 ^ pow3CeilExp step+220) ≤ x :=
          hxs.elim Or.inl (fun h' => Or.inr (le_trans (Nat.add_le_add_left gG sb) h'))
         rw [hme,hmdR x hxoR hxs',hmcR,hmdL x hxoL hxs',hmcL]
         exact hm_i x hxi hxs
        .
         intro v hv
         by_cases hvL : v=2*u
         .
          subst hvL
          have hseg : ∀ j < step,se.mem (oL+j)=dL.mem (oL+j):=fun j hj => by
           have h1 : rtBase ≤ oL+j:=le_trans uu (Nat.le_add_right _ _)
           have h2 : oL+j < rtBase+(h+1)*p2:=lt_of_lt_of_le (Nat.add_lt_add_left hj oL) pa
           have h3 : oL+j < oR:=by dsimp only [oR];exact Nat.add_lt_add_left hj oL
           rw [hme,hmdR _ (Or.inl h3) (gD _ h1 h2),hmcR]
          rw [← y8]
          refine ⟨fun j hj => by rw [hseg j hj];exact a18 j hj,?_⟩
          rw [aZ hseg,wZ,vY,rG,aY]
          exact Nat.mod_mul_right_mod X (aY A l (2*u)) (aY A l (2*u+1))
         .
          by_cases hvR : v=2*u+1
          .
           subst hvR
           rw [hme,← zp]
           refine ⟨a0p,?_⟩
           rw [w3,w1,sC,aY]
           exact Nat.mod_mul_left_mod X (aY A l (2*u)) (aY A l (2*u+1))
          .
           have q4 : v < 2*u:=by omega
           have hseg : ∀ j < step,se.mem (rtBase+l*p2+v*step+j) =
             si.mem (rtBase+l*p2+v*step+j):=fun j hj => by
            have gj : v*step+step ≤ off:=by
             have h1 : (v+1)*step ≤ (2*u)*step:=mR _ (by omega)
             have h2 : (v+1)*step=v*step+step:=by ring
             have h3 : (2*u)*step=off:=by dsimp only [off];ring
             exact le_trans (h2 ▸ h1) (le_of_eq h3)
            have hltL : rtBase+l*p2+v*step+j < oL:=by
             dsimp only [oL]
             have h1 : v*step+j < v*step+step:=Nat.add_lt_add_left hj _
             have h2 : v*step+j < off:=lt_of_lt_of_le h1 gj
             rw [Nat.add_assoc (rtBase+l*p2)]
             exact Nat.add_lt_add_left h2 _
            have hltR : rtBase+l*p2+v*step+j < oR:=lt_of_lt_of_le hltL (Nat.le_add_right _ _)
            have h1 : rtBase ≤ rtBase+l*p2+v*step+j :=
             le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
            have h2 : rtBase+l*p2+v*step+j < rtBase+(h+1)*p2 :=
             lt_trans hltL (lt_of_lt_of_le (Nat.lt_add_of_pos_right gh) pa)
            rw [hme,hmdR _ (Or.inl hltR) (gD _ h1 h2),hmcR,
             hmdL _ (Or.inl hltL) (gD _ h1 h2),hmcL]
           exact ⟨fun j hj => by rw [hseg j hj];exact (gT v q4).1 j hj,
            (aZ hseg).trans (gT v q4).2⟩
       .
        intro se ⟨hrse,mu,hmse,nF⟩
        exact ih_in (u+1) se (by omega) hrse mu hmse nF
    refine af.weaken (gr _ ncount 0 si0 (by omega) p6 (by simpa using z7)
     (fun x _ _ => by rw [hmi0]) (fun v hv => by omega)) (le_refl _) ?_
    intro si1 ⟨hri1,hmi1,rc⟩
    have qy : a5 44 st si1:=(hr0.trans hri0).trans (a5.mono Z hri1)
    refine ⟨qy,by rw [hri1 b5 Z,uq],by rw [hri1 ax Z,rz],?_,?_⟩
    .
     intro x hx hxs
     rw [hmi1 x (by rcases hx with h' | h' <;> [exact Or.inl (by omega);exact Or.inr (by omega)]) hxs]
     exact fC x hx hxs
    .
     intro l' hl'1 hl'2 u hu
     by_cases heq : l'=l
     .
      subst heq
      have hu2 : u < 2*ncount:=by
       have : 2 ^ (h - l')=2*ncount:=by dsimp only [ncount];rw [← pow_succ',show h - (l'+1)+1=h - l' by omega]
       omega
      exact rc u hu2
     .
      have ra : l+1 ≤ l':=by omega
      have hseg : ∀ j < 2 ^ l',si1.mem (rtBase+l'*p2+u*2 ^ l'+j) =
        s.mem (rtBase+l'*p2+u*2 ^ l'+j):=fun j hj => by
       have gj : u*2 ^ l'+2 ^ l' ≤ p2:=by
        have hpow : 2 ^ (h - l')*2 ^ l'=p2:=by dsimp only [p2];rw [← pow_add,Nat.sub_add_cancel hl'2]
        calc u*2 ^ l'+2 ^ l'=(u+1)*2 ^ l':=by ring
         _ ≤ 2 ^ (h - l')*2 ^ l':=mR _ (by omega)
         _ = p2:=hpow
       have hge_lp : (l+1)*p2 ≤ l'*p2:=mR p2 ra
       have hle_hp : (l'+1)*p2 ≤ (h+1)*p2:=mR p2 (by omega)
       have hl'1' : l'*p2+p2=(l'+1)*p2:=by ring
       have hdsb : rtBase+l'*p2+u*2 ^ l'+j < sb∨sb+sz ≤ rtBase+l'*p2+u*2 ^ l'+j :=
        hdisjSbR.elim (fun h' => Or.inr (by omega)) (fun h' => Or.inl (by omega))
       exact hmi1 _ (Or.inr (by omega)) hdsb
      exact ⟨fun j hj => by rw [hseg j hj];exact (q9 l' ra hl'2 u hu).1 j hj,
       (aZ hseg).trans (q9 l' ra hl'2 u hu).2⟩
   .
    intro si1 ⟨qy,yM,wU,n4,a0m⟩
    exact ih_out si1 (by omega) qy yM wU n4 a0m
lemma cB (hits : List (ℕ × ℕ)) {k : ℕ} (hk : k < hits.length) (j : ℕ) :
  a7 (hits.take (k+1)) j =
   a7 (hits.take k) j ++ if (hits.getD k (0,0)).1=j then [(hits.getD k (0,0)).2] else []:=by
 have mO : hits.take (k+1)=hits.take k ++ [hits[k]'hk]:=List.take_add_one (i:=k) (l:=hits) ▸ by
  simp [List.getElem?_eq_getElem hk]
 have hget : hits.getD k (0,0)=hits[k]'hk:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,Option.getD_some]
 rw [mO,hget]
 unfold a7
 rw [List.filter_append,List.map_append]
 congr 1
 simp only [List.filter_cons,List.filter_nil]
 by_cases heq : (hits[k]'hk).1=j
 . simp [heq]
 . simp [heq]
lemma cW (hits : List (ℕ × ℕ)) (mQ : ℕ) (gj : ∀ p ∈ hits,p.1 < mQ) :
  ((List.range mQ).map (fun j => (a7 hits j).length)).sum=hits.length:=by
 induction hits with
 | nil => simp [a7]
 | cons p rest ih =>
   have hp : p.1 < mQ:=gj p (by simp)
   have hrest:=ih (fun q hq => gj q (by simp [hq]))
   have pD : ∀ j,(a7 (p :: rest) j).length =
     (a7 rest j).length+if p.1=j then 1 else 0:=by
    intro j
    unfold a7
    simp only [List.filter_cons]
    by_cases heq : p.1=j
    . simp [heq]
    . simp [heq]
   have hmap : ((List.range mQ).map (fun j => (a7 (p :: rest) j).length)).sum =
     ((List.range mQ).map (fun j => (a7 rest j).length)).sum +
     ((List.range mQ).map (fun j => if p.1=j then 1 else 0)).sum:=by
    have haux : ∀ (L : List ℕ) (f g : ℕ->ℕ),
      (L.map (fun x => f x+g x)).sum=(L.map f).sum+(L.map g).sum:=by
     intro L f g
     induction L with
     | nil => simp
     | cons x xs ihL => simp [ihL];omega
    simpa [pD] using haux (List.range mQ) (fun j => (a7 rest j).length) (fun j => if p.1=j then 1 else 0)
   have h1 : ((List.range mQ).map (fun j => if p.1=j then 1 else 0)).sum=1:=by
    have gq : List.range mQ=List.range p.1 ++ [p.1] ++ (List.range (mQ - (p.1+1))).map (fun t => p.1+1+t):=by
     have hlen : mQ=(p.1+1)+(mQ - (p.1+1)):=by omega
     conv_lhs => rw [hlen,List.range_add,List.range_succ]
    rw [gq,List.map_append,List.map_append,List.sum_append,List.sum_append]
    have hL : ((List.range p.1).map (fun j => if p.1=j then 1 else 0)).sum=0:=by
     apply List.sum_eq_zero;intro x hx
     simp only [List.mem_map,List.mem_range] at hx
     rcases hx with ⟨j,hj,rfl⟩;simp [show p.1≠j by omega]
    have hR : (((List.range (mQ - (p.1+1))).map (fun t => p.1+1+t)).map (fun j => if p.1=j then 1 else 0)).sum=0:=by
     apply List.sum_eq_zero;intro x hx
     simp only [List.mem_map,List.mem_range] at hx
     rcases hx with ⟨j,⟨t,_,rfl⟩,rfl⟩;simp [show p.1≠p.1+1+t by omega]
    rw [hL,hR];simp
   rw [hmap,hrest,h1];simp
lemma dT {mem : ℕ->ℕ} {outPtr mQ : ℕ} {f : ℕ->List ℕ}
  (h : ∀ j < mQ,aX mem (outPtr+((List.range j).map (fun k => (f k).length)).sum) (f j)) :
  aX mem outPtr ((List.range mQ).flatMap f):=by
 induction mQ with
 | zero => intro i hi;simp at hi
 | succ m ih =>
   intro i hi
   rw [List.range_succ,List.flatMap_append,List.flatMap_singleton] at hi ⊢
   set pref:=(List.range m).flatMap f
   have gW : pref.length=((List.range m).map (fun k => (f k).length)).sum:=by
    simp [pref,List.length_flatMap]
   by_cases hip : i < pref.length
   .
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_left hip]
    have hih:=ih (fun j hj => h j (by omega)) i hip
    rwa [List.getD_eq_getElem?_getD] at hih
   .
    have hi' : i - pref.length < (f m).length:=by rw [List.length_append] at hi;omega
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega)]
    have hm:=h m (by omega) (i - pref.length) hi'
    rw [List.getD_eq_getElem?_getD] at hm
    have mX : outPtr+((List.range m).map (fun k => (f k).length)).sum+(i - pref.length)=outPtr+i:=by
     rw [← gW];omega
    rwa [mX] at hm
def d0 : Stmt :=
 ag [
  eP aW ay,
  aC bE 0,
  cn bE am R_ONE (ag [
   ab bO (b8 (aa (a0 a8) (aw (ad 2) (a0 bE)))),
   aO (aa (a0 aW) (a0 bO)) (aa (b8 (aa (a0 aW) (a0 bO))) (ad 1))
  ]),
  aC bO 0,
  aC bE 0,
  cn bE ay R_ONE (ag [
   aO (aa (a0 bz) (a0 bE)) (a0 bO),
   aO (aa (a0 bp) (a0 bE)) (a0 bO),
   ab bO (aa (a0 bO) (b8 (aa (a0 aW) (a0 bE))))
  ]),
  aC bE 0,
  cn bE am R_ONE (ag [
   ab bO (b8 (aa (a0 a8) (aw (ad 2) (a0 bE)))),
   ab fe (b8 (aa (aa (a0 a8) (aw (ad 2) (a0 bE))) (ad 1))),
   ab ed (b8 (aa (a0 bp) (a0 bO))),
   aO (aa (a0 ef) (a0 ed)) (a0 fe),
   aO (aa (a0 bp) (a0 bO)) (aa (a0 ed) (ad 1))
  ])
 ]
set_option maxHeartbeats 800000 in
lemma dr {M B fZ mQ cntPtr offPtr curPtr outPtr : ℕ}
  {hits : List (ℕ × ℕ)} {st : State}
  (hstd : StdRegs B st)
  (hhit : st.reg a8=fZ) (hnh : st.reg am=hits.length) (hmq : st.reg ay=mQ)
  (hcnt : st.reg aW=cntPtr) (hoff : st.reg bz=offPtr)
  (hcur : st.reg bp=curPtr) (hout : st.reg ef=outPtr)
  (ve : bG st.mem fZ hits)
  (gH : ∀ p ∈ hits,p.1 < mQ∧p.2 < B)
  (n6 : fZ+2*hits.length ≤ cntPtr∨cntPtr+mQ ≤ fZ)
  (pK : fZ+2*hits.length ≤ offPtr∨offPtr+mQ ≤ fZ)
  (k0 : fZ+2*hits.length ≤ curPtr∨curPtr+mQ ≤ fZ)
  (n5 : fZ+2*hits.length ≤ outPtr∨outPtr+hits.length ≤ fZ)
  (n3 : cntPtr+mQ ≤ offPtr∨offPtr+mQ ≤ cntPtr)
  (kf : cntPtr+mQ ≤ curPtr∨curPtr+mQ ≤ cntPtr)
  (r4 : cntPtr+mQ ≤ outPtr∨outPtr+hits.length ≤ cntPtr)
  (jr : offPtr+mQ ≤ curPtr∨curPtr+mQ ≤ offPtr)
  (mS : offPtr+mQ ≤ outPtr∨outPtr+hits.length ≤ offPtr)
  (mz : curPtr+mQ ≤ outPtr∨outPtr+hits.length ≤ curPtr)
  (hM_hit : fZ+2*hits.length+10 < M)
  (hM_cnt : cntPtr+mQ+10 < M) (hM_off : offPtr+mQ+10 < M)
  (hM_cur : curPtr+mQ+10 < M) (yE : outPtr+hits.length+10 < M)
  (hM_B : B+10 < M) :
  ac M d0 st (65*(mQ+hits.length)+40) fun st' =>
   a5 52 st st' ∧
   (∀ x,(x < cntPtr∨cntPtr+mQ ≤ x)->(x < offPtr∨offPtr+mQ ≤ x) →
    (x < curPtr∨curPtr+mQ ≤ x)->(x < outPtr∨outPtr+hits.length ≤ x) →
    st'.mem x=st.mem x) ∧
   (∀ j < mQ,st'.mem (cntPtr+j)=(a7 hits j).length) ∧
   (∀ j < mQ,st'.mem (offPtr+j)=((List.range j).map (fun k => (a7 hits k).length)).sum) ∧
   (∀ j < mQ,aX st'.mem (outPtr+st'.mem (offPtr+j)) (a7 hits j)) ∧
   aX st'.mem outPtr ((List.range mQ).flatMap (a7 hits)):=by
 have vk : ((List.range mQ).map (fun j => (a7 hits j).length)).sum=hits.length :=
  cW hits mQ (fun p hp => (gH p hp).1)
 have k4 : ∀ j ≤ mQ,((List.range j).map (fun k => (a7 hits k).length)).sum ≤ hits.length:=by
  intro j hj
  have gq : List.range mQ=List.range j ++ (List.range (mQ - j)).map (fun t => j+t):=by
   have : mQ=j+(mQ - j):=by omega
   conv_lhs => rw [this,List.range_add]
  rw [← vk,gq,List.map_append,List.sum_append]
  omega
 dsimp only [d0,ag]
 refine ac.weaken (T:=(8*mQ+4)+(1+((2+hits.length*20) +
  (1+(1+((2+mQ*20)+(1+(2+hits.length*39)))))))) ?_ (by omega) (fun _ h' => h')
 have hp1 : ac M (eP aW ay) st (8*mQ+4) fun s1 =>
   a5 85 st s1∧(∀ a,s1.mem a=if cntPtr ≤ a∧a < cntPtr+mQ then 0 else st.mem a):=by
  obtain ⟨s1,t1,he1,ht1,hr1,hm1⟩:=f5 (M:=M) (ptrReg:=aW) (lenReg:=ay)
   Z Z hstd.z hstd.one hcnt hmq (by omega)
  exact ⟨s1,t1,he1,ht1,hr1,hm1⟩
 refine ac.seq hp1 ?_
 intro s1 ⟨hr01,hm1⟩
 have hc2 : ac M (aC bE 0) s1 1 fun s2 =>
   s2.mem=s1.mem∧s2.reg bE=0∧a5 59 st s2 :=
  ⟨{ s1 with reg:=update s1.reg bE (0 % M) },1,Eval.const bE 0 s1,le_refl _,rfl,
   by simp [mLt (by omega : 0 < M)],
   fun r hr => by simp [uN (show r≠bE by dsimp only [bE];omega),hr01 r (by omega)]⟩
 refine ac.seq hc2 ?_
 intro s2 ⟨hm12,hi2,hr02⟩
 have xO:=bH (M:=M) (idx:=bE) (stop:=am) (rOne:=R_ONE)
  (body:=ag [
   ab bO (b8 (aa (a0 a8) (aw (ad 2) (a0 bE)))),
   aO (aa (a0 aW) (a0 bO)) (aa (b8 (aa (a0 aW) (a0 bO))) (ad 1))
  ])
  (Inv:=fun k s =>
   a5 59 st s ∧
   bs cntPtr (cntPtr+mQ) st s ∧
   (∀ j < mQ,s.mem (cntPtr+j)=(a7 (hits.take k) j).length))
  (bound:=fun _ => 17) Z Z
  (by
   intro k s ⟨hreg,fC,mV⟩ hk fE hlt _
   have fF : k < hits.length:=by rw [hreg am Z,hnh] at hlt;exact hlt
   have hz_s : s.reg R_ZERO=0:=by rw [hreg R_ZERO Z,hstd.z]
   have hI : s.reg a8=fZ:=by rw [hreg a8 Z,hhit]
   have mk : s.reg aW=cntPtr:=by rw [hreg aW Z,hcnt]
   set jv:=(hits.getD k (0,0)).1
   have qP : jv < mQ:=by
    have hget : hits.getD k (0,0)=hits[k]'fF:=by
     rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem fF,Option.getD_some]
    exact (gH _ (hget ▸ List.getElem_mem fF)).1
   have py : s.mem (fZ+2*k)=jv:=by
    rw [fC (fZ+2*k) (by rcases n6 with h' | h' <;> omega)]
    exact (ve k fF).1
   have hcnt_lt : s.mem (cntPtr+jv) ≤ k:=by
    rw [mV jv qP]
    calc (a7 (hits.take k) jv).length ≤ (hits.take k).length:=by
          unfold a7;rw [List.length_map];exact List.length_filter_le _ _
     _ ≤ k:=List.length_take_le k hits
   obtain ⟨sa,ha1,hma,hda,hra⟩:=bv (M:=M) (dst:=bO)
    (e:=b8 (aa (a0 a8) (aw (ad 2) (a0 bE)))) (st:=s)
    Z Z hz_s
    (by simp [hI,hk];repeat' apply And.intro <;> omega)
    (by simp [hI,hk,py];omega)
   have hda' : sa.reg bO=jv:=by rw [hda];simp [hI,hk,py]
   have kS : sa.reg aW=cntPtr:=by rw [hra aW Z Z,mk]
   obtain ⟨sb',hb1,hmb,hrb⟩:=bx (M:=M)
    (addr:=aa (a0 aW) (a0 bO))
    (val:=aa (b8 (aa (a0 aW) (a0 bO))) (ad 1)) (st:=sa)
    Z Z (by rw [hra R_ZERO Z Z,hz_s])
    (by simp [kS,hda'];repeat' apply And.intro <;> omega)
    (by simp [kS,hda',hma];repeat' apply And.intro <;> omega)
   refine ⟨sb',_,Eval.seq ha1 hb1,by decide,
    by rw [hrb bE Z,hra bE Z Z,hk],
    by rw [hrb am Z,hra am Z Z],
    by rw [hrb R_ONE Z,hra R_ONE Z Z,fE],
    fun r hr => by
     dsimp only
     rw [uN (show r≠bE by dsimp only [bE];omega),
       hrb r (by omega),hra r (by omega) (show r≠bO by dsimp only [bO];omega),hreg r hr],
    fun x hx => by
     rw [hmb];simp only [eAdd_eval,eReg_eval,eMem_eval,eLit_eval,kS,hda',hma]
     rw [uN (by omega)];exact fC x hx,
    fun j hj => by
     rw [hmb];simp only [eAdd_eval,eReg_eval,eMem_eval,eLit_eval,kS,hda',hma]
     rw [cB hits fF j,List.length_append]
     by_cases hje : j=jv
     . subst hje;rw [uS,mV jv hj];simp [jv]
     . rw [uN (by omega),mV j hj];dsimp only [jv] at hje;rw [if_neg (Ne.symm hje)];simp⟩)
  (lo:=0) (hi:=hits.length) (st:=s2) (Nat.zero_le _) (by omega) hi2
  (by rw [hr02 am Z,hnh]) (by rw [hr02 R_ONE Z,hstd.one])
  ⟨hr02,fun x hx => by rw [hm12,hm1 x,if_neg (by omega)],
   fun j hj => by rw [hm12,hm1 (cntPtr+j),if_pos (by omega)];simp [a7]⟩
 obtain ⟨s3,t3,he3,ht3,_,_,_,hr03,gw,mF⟩:=xO
 simp only [List.take_length] at mF
 have ht3' : t3 ≤ 2+hits.length*20:=by
  simp only [Finset.sum_const,Nat.card_Ico,Nat.sub_zero,smul_eq_mul] at ht3;exact ht3
 refine ac.seq (⟨s3,t3,he3,ht3',rfl⟩ : ac M _ s2 (2+hits.length*20) (fun s => s=s3)) ?_
 intro s3' hs3';rw [hs3']
 have hc3a : ac M (aC bO 0) s3 1 fun s4 =>
   s4.mem=s3.mem∧s4.reg bO=0∧a5 59 st s4 :=
  ⟨{ s3 with reg:=update s3.reg bO (0 % M) },1,Eval.const bO 0 s3,le_refl _,rfl,
   by simp [mLt (by omega : 0 < M)],
   fun r hr => by simp [uN (show r≠bO by dsimp only [bO];omega),hr03 r hr]⟩
 refine ac.seq hc3a ?_
 intro s4 ⟨hm34,a1B,hr04⟩
 have hc3b : ac M (aC bE 0) s4 1 fun s5 =>
   s5.mem=s3.mem∧s5.reg bE=0∧s5.reg bO=0∧a5 59 st s5 :=
  ⟨{ s4 with reg:=update s4.reg bE (0 % M) },1,Eval.const bE 0 s4,le_refl _,hm34,
   by simp [mLt (by omega : 0 < M)],
   by simp [uN (Z : bO≠bE),a1B],
   fun r hr => by simp [uN (show r≠bE by dsimp only [bE];omega),hr04 r hr]⟩
 refine ac.seq hc3b ?_
 intro s5 ⟨hm35,hi5,a1p,hr05⟩
 have yj:=bH (M:=M) (idx:=bE) (stop:=ay) (rOne:=R_ONE)
  (body:=ag [
   aO (aa (a0 bz) (a0 bE)) (a0 bO),
   aO (aa (a0 bp) (a0 bE)) (a0 bO),
   ab bO (aa (a0 bO) (b8 (aa (a0 aW) (a0 bE))))
  ])
  (Inv:=fun k s =>
   a5 59 st s ∧
   s.reg bO=((List.range k).map (fun j => (a7 hits j).length)).sum ∧
   (∀ x,(x < offPtr∨offPtr+k ≤ x)->(x < curPtr∨curPtr+k ≤ x)->s.mem x=s3.mem x) ∧
   (∀ j < k,s.mem (offPtr+j)=((List.range j).map (fun t => (a7 hits t).length)).sum ∧
    s.mem (curPtr+j)=((List.range j).map (fun t => (a7 hits t).length)).sum))
  (bound:=fun _ => 17) Z Z
  (by
   intro k s ⟨hreg,jW,x8,rO⟩ hk fE hlt _
   have fF : k < mQ:=by rw [hreg ay Z,hmq] at hlt;exact hlt
   have hz_s : s.reg R_ZERO=0:=by rw [hreg R_ZERO Z,hstd.z]
   have mk : s.reg aW=cntPtr:=by rw [hreg aW Z,hcnt]
   have kw : s.reg bz=offPtr:=by rw [hreg bz Z,hoff]
   have kB : s.reg bp=curPtr:=by rw [hreg bp Z,hcur]
   have hsum_le : ((List.range k).map (fun j => (a7 hits j).length)).sum ≤ hits.length:=k4 k (by omega)
   have hsum_next_le : ((List.range (k+1)).map (fun j => (a7 hits j).length)).sum ≤ hits.length :=
    k4 (k+1) (by omega)
   have ta : ((List.range (k+1)).map (fun j => (a7 hits j).length)).sum =
     ((List.range k).map (fun j => (a7 hits j).length)).sum+(a7 hits k).length:=by
    rw [List.range_succ,List.map_append,List.sum_append];simp
   obtain ⟨sa,ha1,hma,hra⟩:=bx (M:=M)
    (addr:=aa (a0 bz) (a0 bE)) (val:=a0 bO) (st:=s)
    Z Z hz_s
    (by simp [kw,hk];repeat' apply And.intro <;> omega)
    (by simp [jW];omega)
   obtain ⟨sb',hb1,hmb,hrb⟩:=bx (M:=M)
    (addr:=aa (a0 bp) (a0 bE)) (val:=a0 bO) (st:=sa)
    Z Z (by rw [hra R_ZERO Z,hz_s])
    (by simp [hra bp Z,kB,hra bE Z,hk];repeat' apply And.intro <;> omega)
    (by simp [hra bO Z,jW];omega)
   have jX : sb'.mem (cntPtr+k)=(a7 hits k).length:=by
    rw [hmb];simp only [eAdd_eval,eReg_eval,hra bp Z,kB,hra bE Z,hk]
    rw [uN (by rcases kf with h' | h' <;> omega),hma]
    simp only [eAdd_eval,eReg_eval,kw,hk]
    rw [uN (by rcases n3 with h' | h' <;> omega),
     x8 _ (by rcases n3 with h' | h' <;> omega) (by rcases kf with h' | h' <;> omega)]
    exact mF k fF
   obtain ⟨sc,hc1,hmc,hdc,hrc⟩:=bv (M:=M) (dst:=bO)
    (e:=aa (a0 bO) (b8 (aa (a0 aW) (a0 bE)))) (st:=sb')
    Z Z (by rw [hrb R_ZERO Z,hra R_ZERO Z,hz_s])
    (by simp [hrb bO Z,hra bO Z,jW,hrb aW Z,hra aW Z,mk,
         hrb bE Z,hra bE Z,hk,jX];repeat' apply And.intro <;> omega)
    (by simp [hrb bO Z,hra bO Z,jW,hrb aW Z,hra aW Z,mk,
         hrb bE Z,hra bE Z,hk,jX];omega)
   refine ⟨sc,_,Eval.seq ha1 (Eval.seq hb1 hc1),by decide,
    by rw [hrc bE Z Z,hrb bE Z,hra bE Z,hk],
    by rw [hrc ay Z Z,hrb ay Z,hra ay Z],
    by rw [hrc R_ONE Z Z,hrb R_ONE Z,hra R_ONE Z,fE],
    fun r hr => by
     dsimp only
     rw [uN (show r≠bE by dsimp only [bE];omega),
       hrc r (by omega) (show r≠bO by dsimp only [bO];omega),hrb r (by omega),hra r (by omega),hreg r hr],
    by
      dsimp only;rw [uN (Z : bO≠bE),hdc]
      simp [hrb bO Z,hra bO Z,jW,hrb aW Z,hra aW Z,mk,
        hrb bE Z,hra bE Z,hk,jX,ta],
    fun x hxo hxu => by
     rw [hmc,hmb];simp only [eAdd_eval,eReg_eval,hra bp Z,kB,hra bE Z,hk]
     rw [uN (by omega),hma];simp only [eAdd_eval,eReg_eval,kw,hk]
     rw [uN (by omega)];exact x8 x (by omega) (by omega),
    fun j hj => by
     rw [hmc,hmb];simp only [eAdd_eval,eReg_eval,hra bp Z,kB,hra bE Z,hk,
       hra bO Z,jW]
     by_cases hjk : j=k
     .
       subst hjk
       refine ⟨?_,by rw [uS]⟩
       rw [uN (by rcases jr with h' | h' <;> omega),hma]
       simp only [eAdd_eval,eReg_eval,kw,hk,jW,uS]
     .
       refine ⟨?_,?_⟩
       .
         rw [uN (by rcases jr with h' | h' <;> omega),hma]
         simp only [eAdd_eval,eReg_eval,kw,hk]
         rw [uN (by omega)];exact (rO j (by omega)).1
       .
         rw [uN (by omega),hma];simp only [eAdd_eval,eReg_eval,kw,hk]
         rw [uN (by rcases jr with h' | h' <;> omega)];exact (rO j (by omega)).2⟩)
  (lo:=0) (hi:=mQ) (st:=s5) (Nat.zero_le _) (by omega) hi5
  (by rw [hr05 ay Z,hmq]) (by rw [hr05 R_ONE Z,hstd.one])
  ⟨hr05,by simpa using a1p,fun x _ _ => by rw [hm35],fun j hj => by omega⟩
 obtain ⟨s6,t6,he6,ht6,_,_,_,hr06,_,pk,qJ⟩:=yj
 have ht6' : t6 ≤ 2+mQ*20:=by
  simp only [Finset.sum_const,Nat.card_Ico,Nat.sub_zero,smul_eq_mul] at ht6;exact ht6
 refine ac.seq (⟨s6,t6,he6,ht6',rfl⟩ : ac M _ s5 (2+mQ*20) (fun s => s=s6)) ?_
 intro s6' hs6';rw [hs6']
 have hc4 : ac M (aC bE 0) s6 1 fun s7 =>
   s7.mem=s6.mem∧s7.reg bE=0∧a5 59 st s7 :=
  ⟨{ s6 with reg:=update s6.reg bE (0 % M) },1,Eval.const bE 0 s6,le_refl _,rfl,
   by simp [mLt (by omega : 0 < M)],
   fun r hr => by simp [uN (show r≠bE by dsimp only [bE];omega),hr06 r hr]⟩
 refine ac.seq hc4 ?_
 intro s7 ⟨hm67,hi7,hr07⟩
 have xJ:=bH (M:=M) (idx:=bE) (stop:=am) (rOne:=R_ONE)
  (body:=ag [
   ab bO (b8 (aa (a0 a8) (aw (ad 2) (a0 bE)))),
   ab fe (b8 (aa (aa (a0 a8) (aw (ad 2) (a0 bE))) (ad 1))),
   ab ed (b8 (aa (a0 bp) (a0 bO))),
   aO (aa (a0 ef) (a0 ed)) (a0 fe),
   aO (aa (a0 bp) (a0 bO)) (aa (a0 ed) (ad 1))
  ])
  (Inv:=fun k s =>
   a5 59 st s ∧
   (∀ x,(x < curPtr∨curPtr+mQ ≤ x)->(x < outPtr∨outPtr+hits.length ≤ x)->s.mem x=s6.mem x) ∧
   (∀ j < mQ,s.mem (curPtr+j)=((List.range j).map (fun t => (a7 hits t).length)).sum +
    (a7 (hits.take k) j).length) ∧
   (∀ j < mQ,aX s.mem (outPtr+((List.range j).map (fun t => (a7 hits t).length)).sum)
    (a7 (hits.take k) j)))
  (bound:=fun _ => 36) Z Z
  (by
   intro k s ⟨hreg,tx,v2,ud⟩ hk fE hlt _
   have fF : k < hits.length:=by rw [hreg am Z,hnh] at hlt;exact hlt
   have hz_s : s.reg R_ZERO=0:=by rw [hreg R_ZERO Z,hstd.z]
   have hI : s.reg a8=fZ:=by rw [hreg a8 Z,hhit]
   have kB : s.reg bp=curPtr:=by rw [hreg bp Z,hcur]
   have pm : s.reg ef=outPtr:=by rw [hreg ef Z,hout]
   set jv:=(hits.getD k (0,0)).1
   set gv:=(hits.getD k (0,0)).2
   have hget : hits.getD k (0,0)=hits[k]'fF:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem fF,Option.getD_some]
   have qP : jv < mQ:=(gH _ (hget ▸ List.getElem_mem fF)).1
   have hgv_lt : gv < B:=(gH _ (hget ▸ List.getElem_mem fF)).2
   have jp : s.mem (fZ+2*k)=jv:=by
    rw [tx _ (by rcases k0 with h' | h' <;> omega) (by rcases n5 with h' | h' <;> omega),
     pk _ (by rcases pK with h' | h' <;> omega) (by rcases k0 with h' | h' <;> omega),
     gw _ (by rcases n6 with h' | h' <;> omega)]
    exact (ve k fF).1
   have tS : s.mem (fZ+2*k+1)=gv:=by
    rw [tx _ (by rcases k0 with h' | h' <;> omega) (by rcases n5 with h' | h' <;> omega),
     pk _ (by rcases pK with h' | h' <;> omega) (by rcases k0 with h' | h' <;> omega),
     gw _ (by rcases n6 with h' | h' <;> omega)]
    exact (ve k fF).2
   set pos:=s.mem (curPtr+jv)
   have j6 : pos=((List.range jv).map (fun t => (a7 hits t).length)).sum +
     (a7 (hits.take k) jv).length:=v2 jv qP
   have hlen_lt : (a7 (hits.take k) jv).length < (a7 hits jv).length:=by
    have h1 : (a7 (hits.take (k+1)) jv).length ≤ (a7 hits jv).length:=by
     have hsp : hits=hits.take (k+1) ++ hits.drop (k+1):=(List.take_append_drop _ _).symm
     conv_rhs => rw [hsp]
     unfold a7;rw [List.filter_append,List.map_append,List.length_append];omega
    rw [cB hits fF jv,List.length_append] at h1
    have hif : (if (hits.getD k (0,0)).1=jv then [(hits.getD k (0,0)).2] else []).length=1:=by simp [jv]
    rw [hif] at h1;omega
   have hpos_lt_hits : pos < hits.length:=by
    have h1 : ((List.range (jv+1)).map (fun t => (a7 hits t).length)).sum ≤ hits.length :=
     k4 (jv+1) (by omega)
    rw [List.range_succ,List.map_append,List.sum_append] at h1
    simp only [List.map_singleton,List.sum_singleton] at h1
    omega
   obtain ⟨sa,ha1,hma,hda,hra⟩:=bv (M:=M) (dst:=bO)
    (e:=b8 (aa (a0 a8) (aw (ad 2) (a0 bE)))) (st:=s)
    Z Z hz_s
    (by simp [hI,hk];repeat' apply And.intro <;> omega)
    (by simp [hI,hk,jp];omega)
   have hda' : sa.reg bO=jv:=by rw [hda];simp [hI,hk,jp]
   obtain ⟨sb',hb1,hmb,hdb,hrb⟩:=bv (M:=M) (dst:=fe)
    (e:=b8 (aa (aa (a0 a8) (aw (ad 2) (a0 bE))) (ad 1))) (st:=sa)
    Z Z (by rw [hra R_ZERO Z Z,hz_s])
    (by simp [hra a8 Z Z,hI,hra bE Z Z,hk];repeat' apply And.intro <;> omega)
    (by simp [hra a8 Z Z,hI,hra bE Z Z,hk,hma,tS];omega)
   have hdb' : sb'.reg fe=gv:=by
    rw [hdb];simp [hra a8 Z Z,hI,hra bE Z Z,hk,hma,tS]
   have rx : sb'.reg bO=jv:=by rw [hrb bO Z Z,hda']
   have ph : sb'.reg bp=curPtr:=by rw [hrb bp Z Z,hra bp Z Z,kB]
   obtain ⟨sc,hc1,hmc,hdc,hrc⟩:=bv (M:=M) (dst:=ed)
    (e:=b8 (aa (a0 bp) (a0 bO))) (st:=sb')
    Z Z (by rw [hrb R_ZERO Z Z,hra R_ZERO Z Z,hz_s])
    (by simp [ph,rx];repeat' apply And.intro <;> omega)
    (by simp [ph,rx,hmb,hma];omega)
   have hdc' : sc.reg ed=pos:=by rw [hdc];simp [ph,rx,hmb,hma,pos]
   have pj : sc.reg ef=outPtr:=by
    rw [hrc ef Z Z,hrb ef Z Z,hra ef Z Z,pm]
   have xu : sc.reg fe=gv:=by rw [hrc fe Z Z,hdb']
   have rI : sc.reg bO=jv:=by rw [hrc bO Z Z,rx]
   have pg : sc.reg bp=curPtr:=by rw [hrc bp Z Z,ph]
   obtain ⟨sd,hd1,hmd,hrd⟩:=bx (M:=M)
    (addr:=aa (a0 ef) (a0 ed)) (val:=a0 fe) (st:=sc)
    Z Z (by rw [hrc R_ZERO Z Z,hrb R_ZERO Z Z,hra R_ZERO Z Z,hz_s])
    (by simp [pj,hdc'];repeat' apply And.intro <;> omega)
    (by simp [xu];omega)
   obtain ⟨se,he1',hme,hre⟩:=bx (M:=M)
    (addr:=aa (a0 bp) (a0 bO)) (val:=aa (a0 ed) (ad 1)) (st:=sd)
    Z Z (by rw [hrd R_ZERO Z,hrc R_ZERO Z Z,hrb R_ZERO Z Z,hra R_ZERO Z Z,hz_s])
    (by simp [hrd bp Z,pg,hrd bO Z,rI];repeat' apply And.intro <;> omega)
    (by simp [hrd ed Z,hdc'];repeat' apply And.intro <;> omega)
   have kV : ∀ r < 60,se.reg r=s.reg r:=fun r hr => by
    rw [hre r (by omega),hrd r (by omega),hrc r (by omega) (by dsimp only [ed];omega),
     hrb r (by omega) (by dsimp only [fe];omega),hra r (by omega) (by dsimp only [bO];omega)]
   refine ⟨se,_,Eval.seq ha1 (Eval.seq hb1 (Eval.seq hc1 (Eval.seq hd1 he1'))),by decide,
    by rw [kV bE Z,hk],
    by rw [kV am Z],
    by rw [kV R_ONE Z,fE],
    fun r hr => by
     dsimp only
     rw [uN (show r≠bE by dsimp only [bE];omega),kV r (by omega),hreg r hr],
    fun x hxu hxo => by
     rw [hme];simp only [eAdd_eval,eReg_eval,eLit_eval,hrd bp Z,pg,hrd bO Z,rI]
     rw [uN (by omega),hmd];simp only [eAdd_eval,eReg_eval,pj,hdc']
     rw [uN (by omega),hmc,hmb,hma];exact tx x hxu hxo,
    fun j hj => by
     rw [hme];simp only [eAdd_eval,eReg_eval,eLit_eval,hrd bp Z,pg,hrd bO Z,rI,
       hrd ed Z,hdc']
     rw [cB hits fF j,List.length_append]
     by_cases hje : j=jv
     .
       subst hje;rw [uS,j6]
       have hif : (if (hits.getD k (0,0)).1=jv then [(hits.getD k (0,0)).2] else []).length=1:=by simp [jv]
       rw [hif];omega
     .
       rw [uN (by omega),hmd];simp only [eAdd_eval,eReg_eval,pj,hdc']
       rw [uN (by rcases mz with h' | h' <;> omega),hmc,hmb,hma,v2 j hj]
       have qE : (hits.getD k (0,0)).1≠j:=Ne.symm hje
       rw [if_neg qE];simp,
    fun j hj i hi => by
     rw [hme];simp only [eAdd_eval,eReg_eval,eLit_eval,hrd bp Z,pg,hrd bO Z,rI]
     have haddr_lt_out : ((List.range j).map (fun t => (a7 hits t).length)).sum+i < hits.length:=by
       have h1 : (a7 (hits.take (k+1)) j).length ≤ (a7 hits j).length:=by
         have hsp : hits=hits.take (k+1) ++ hits.drop (k+1):=(List.take_append_drop _ _).symm
         conv_rhs => rw [hsp]
         unfold a7;rw [List.filter_append,List.map_append,List.length_append];omega
       have h2 : ((List.range (j+1)).map (fun t => (a7 hits t).length)).sum ≤ hits.length :=
         k4 (j+1) (by omega)
       rw [List.range_succ,List.map_append,List.sum_append] at h2
       simp only [List.map_singleton,List.sum_singleton] at h2
       omega
     rw [uN (by rcases mz with h' | h' <;> omega),hmd]
     simp only [eAdd_eval,eReg_eval,pj,hdc',xu]
     rw [cB hits fF j] at hi ⊢
     by_cases hje : j=jv
     .
       subst hje
       have hjeq : (hits.getD k (0,0)).1=jv:=rfl
       simp only [hjeq,↓reduceIte,List.length_append,List.length_singleton] at hi ⊢
       by_cases hit : i=(a7 (hits.take k) jv).length
       .
         subst hit
         have heqa : outPtr+((List.range jv).map (fun t => (a7 hits t).length)).sum +
           (a7 (hits.take k) jv).length=outPtr+pos:=by rw [j6];omega
         rw [heqa,uS,List.getD_eq_getElem?_getD,List.getElem?_append_right (le_refl _)]
         simp [gv]
       .
         have hilt : i < (a7 (hits.take k) jv).length:=by omega
         rw [uN (by rw [j6];omega),hmc,hmb,hma,
          List.getD_eq_getElem?_getD,List.getElem?_append_left hilt]
         have a04:=ud jv hj i hilt
         rwa [List.getD_eq_getElem?_getD] at a04
     .
       have qE : (hits.getD k (0,0)).1≠j:=Ne.symm hje
       simp only [qE,↓reduceIte,List.append_nil] at hi ⊢
       have wM : outPtr+((List.range j).map (fun t => (a7 hits t).length)).sum+i≠outPtr+pos:=by
         by_cases hltj : j < jv
         .
          have h1 : ((List.range (j+1)).map (fun t => (a7 hits t).length)).sum ≤
            ((List.range jv).map (fun t => (a7 hits t).length)).sum:=by
           have hsp : List.range jv=List.range (j+1) ++ (List.range (jv - (j+1))).map (fun t => j+1+t):=by
            have : jv=(j+1)+(jv - (j+1)):=by omega
            conv_lhs => rw [this,List.range_add]
           rw [hsp,List.map_append,List.sum_append];omega
          have h2 : (a7 (hits.take k) j).length ≤ (a7 hits j).length:=by
           have hsp : hits=hits.take k ++ hits.drop k:=(List.take_append_drop _ _).symm
           conv_rhs => rw [hsp]
           unfold a7;rw [List.filter_append,List.map_append,List.length_append];omega
          rw [List.range_succ,List.map_append,List.sum_append] at h1
          simp only [List.map_singleton,List.sum_singleton] at h1
          rw [j6];omega
         .
          have hltv : jv < j:=by omega
          have h1 : ((List.range (jv+1)).map (fun t => (a7 hits t).length)).sum ≤
            ((List.range j).map (fun t => (a7 hits t).length)).sum:=by
           have hsp : List.range j=List.range (jv+1) ++ (List.range (j - (jv+1))).map (fun t => jv+1+t):=by
            have : j=(jv+1)+(j - (jv+1)):=by omega
            conv_lhs => rw [this,List.range_add]
           rw [hsp,List.map_append,List.sum_append];omega
          rw [List.range_succ,List.map_append,List.sum_append] at h1
          simp only [List.map_singleton,List.sum_singleton] at h1
          rw [j6];omega
       rw [uN wM,hmc,hmb,hma]
       exact ud j hj i hi⟩)
  (lo:=0) (hi:=hits.length) (st:=s7) (Nat.zero_le _) (by omega) hi7
  (by rw [hr07 am Z,hnh]) (by rw [hr07 R_ONE Z,hstd.one])
  ⟨hr07,fun x _ _ => by rw [hm67],
   fun j hj => by rw [hm67,(qJ j hj).2];simp [a7],
   fun j hj i hi => by simp [a7] at hi⟩
 obtain ⟨s8,t8,he8,ht8,_,_,_,hr08,nI,_,uZ⟩:=xJ
 simp only [List.take_length] at uZ
 have ht8' : t8 ≤ 2+hits.length*39:=by
  simp only [Finset.sum_const,Nat.card_Ico,Nat.sub_zero,smul_eq_mul] at ht8;exact ht8
 refine ⟨s8,t8,he8,ht8',hr08.mono Z,?_,?_,?_,?_,?_⟩
 .
  intro x hxc hxo hxu a0H
  rw [nI x hxu a0H,pk x hxo hxu,gw x hxc]
 .
  intro j hj
  rw [nI _ (by rcases kf with h' | h' <;> omega) (by rcases r4 with h' | h' <;> omega),
   pk _ (by rcases n3 with h' | h' <;> omega) (by rcases kf with h' | h' <;> omega)]
  exact mF j hj
 .
  intro j hj
  rw [nI _ (by rcases jr with h' | h' <;> omega) (by rcases mS with h' | h' <;> omega)]
  exact (qJ j hj).1
 .
  intro j hj
  have wr : s8.mem (offPtr+j)=((List.range j).map (fun t => (a7 hits t).length)).sum:=by
   rw [nI _ (by rcases jr with h' | h' <;> omega) (by rcases mS with h' | h' <;> omega)]
   exact (qJ j hj).1
  rw [wr];exact uZ j hj
 . exact dT uZ
lemma fj (x q : ℕ) : Nat.gcd (x % q) q=Nat.gcd x q:=by
 rw [← Nat.gcd_rec q x,Nat.gcd_comm]
lemma cU {mem : ℕ->ℕ} {ptr : ℕ} {L1 L2 : List (ℕ × ℕ)}
  (h1 : bG mem ptr L1) (h2 : bG mem (ptr+2*L1.length) L2) :
  bG mem ptr (L1 ++ L2):=by
 intro i hi
 rw [List.length_append] at hi
 by_cases hlt : i < L1.length
 .
  have hget : (L1 ++ L2).getD i (0,0)=L1.getD i (0,0):=by
   simp [List.getD_eq_getElem?_getD,List.getElem?_append_left hlt]
  rw [hget];exact h1 i hlt
 .
  have hi' : i - L1.length < L2.length:=by omega
  have hget : (L1 ++ L2).getD i (0,0)=L2.getD (i - L1.length) (0,0):=by
   simp [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega : L1.length ≤ i)]
  have ha1 : ptr+2*i=ptr+2*L1.length+2*(i - L1.length):=by omega
  rw [hget,ha1];exact h2 (i - L1.length) hi'
def dM : Stmt :=
 ag [
  ab aq (aw (ad 9) (a0 ar)),
  ab aM (aw (ad 10) (a0 ar)),
  ab bj (a0 bn),
  ab bn (a0 bb),
  ab am (a0 au),
  aC au 0,
  aC a8 0,
  cn a8 am R_ONE (ag [
   ab ay (b8 (aa (a0 bt) (a0 a8))),
   .ifLT R_ONE ay (ag [
    aO (aa (a0 aq) (aw (ad 2) (a0 au))) (ad 0),
    aO (aa (aa (a0 aq) (aw (ad 2) (a0 au))) (ad 1)) (a0 a8),
    bN au au R_ONE
   ]) .nop
  ])
 ]
lemma eA {M B S ptA hA qPtr : ℕ} {A Q : List ℕ} {st : State}
  (hstd : StdRegs B st) (hS : st.reg ar=S)
  (hpt : st.reg bK=ptA) (hh : st.reg bn=hA) (hp2 : st.reg bb=2 ^ hA)
  (hqp : st.reg bt=qPtr) (hql : st.reg au=Q.length)
  (jU : aX st.mem qPtr Q)
  (jJ : ∀ q ∈ Q,q < B)
  (rh : qPtr+Q.length ≤ 9*S∨9*S+2*Q.length ≤ qPtr)
  (hM_q : qPtr+Q.length+10 < M)
  (hM_S : 20*S+100 < M)
  (hQ_S : 2*Q.length+10 < S)
  (hp2_M : 2 ^ hA+10 < M) (hB_M : B+10 < M) :
  ac M dM st (32*Q.length+30) fun st' =>
   a5 29 st st' ∧
   st'.reg bn=2 ^ hA∧st'.reg bb=2 ^ hA∧st'.reg bt=qPtr ∧
   st'.reg bj=hA∧st'.reg aq=9*S∧st'.reg aM=10*S ∧
   st'.reg au=(ap A Q hA hA).length ∧
   bs (9*S) (9*S+2*Q.length) st st' ∧
   bG st'.mem (9*S) (ap A Q hA hA):=by
 have a2t : hA < M:=by have:=be hA;omega
 dsimp only [dM,ag]
 refine ac.weaken (T:=4+(4+(2+(2+(2+(1+(1+(2+Q.length*29)))))))) ?_ (by omega) (fun _ h' => h')
 refine ac.seq (a9 (M:=M) (dst:=aq) (v:=9*S) Z Z hstd.z
  (by simp [hS];repeat' apply And.intro <;> omega) (by simp [hS]) (by omega)) ?_
 intro s1 ⟨hm1,hq1,hr1⟩
 have h01 : a5 33 st s1:=fun r hr => hr1 r (by omega) (by dsimp only [aq];omega)
 refine ac.seq (a9 (M:=M) (dst:=aM) (v:=10*S) Z Z (by rw [h01 R_ZERO Z,hstd.z])
  (by simp [h01 ar Z,hS];repeat' apply And.intro <;> omega) (by simp [h01 ar Z,hS]) (by omega)) ?_
 intro s2 ⟨hm2,hqn2,hr2⟩
 have h02 : a5 33 st s2:=h01.trans (fun r hr => hr2 r (by omega) (by dsimp only [aM];omega))
 refine ac.seq (a9 (M:=M) (dst:=bj) (v:=hA) Z Z (by rw [h02 R_ZERO Z,hstd.z])
  (by simp [h02 bn Z,hh];omega) (by simp [h02 bn Z,hh]) (by omega)) ?_
 intro s3 ⟨hm3,mG,hr3⟩
 have h03 : a5 32 st s3:=h02.mono Z |>.trans (fun r hr => hr3 r (by omega) (by dsimp only [bj];omega))
 refine ac.seq (a9 (M:=M) (dst:=bn) (v:=2 ^ hA) Z Z (by rw [h03 R_ZERO Z,hstd.z])
  (by simp [h03 bb Z,hp2];omega) (by simp [h03 bb Z,hp2]) (by omega)) ?_
 intro s4 ⟨hm4,hh4,hr4⟩
 have h04 : a5 29 st s4:=h03.mono Z |>.trans (fun r hr => hr4 r (by omega) (by dsimp only [bn];omega))
 have vH : s4.reg au=Q.length:=by
  rw [hr4 au Z Z,hr3 au Z Z,hr2 au Z Z,
   hr1 au Z Z,hql]
 refine ac.seq (a9 (M:=M) (dst:=am) (v:=Q.length) Z Z (by rw [h04 R_ZERO Z,hstd.z])
  (by simp [vH];omega) (by simp [vH]) (by omega)) ?_
 intro s5 ⟨hm5,a1T,hr5⟩
 have hc6 : ac M (aC au 0) s5 1 fun s6 =>
   s6.mem=st.mem∧a5 29 st s6∧s6.reg bn=2 ^ hA∧s6.reg bb=2 ^ hA∧s6.reg bt=qPtr ∧
   s6.reg bj=hA∧s6.reg aq=9*S∧s6.reg aM=10*S∧s6.reg au=0∧s6.reg am=Q.length :=
  ⟨{ s5 with reg:=update s5.reg au (0 % M) },1,Eval.const au 0 s5,le_refl _,
   by rw [hm5,hm4,hm3,hm2,hm1],
   fun r hr => by simp [uN (show r≠au by dsimp only [au];omega),hr5 r (by omega) (by dsimp only [am];omega),h04 r hr],
   by simp [uN (Z : bn≠au),hr5 bn Z Z,hh4],
   by simp [uN (Z : bb≠au),hr5 bb Z Z,hr4 bb Z Z,h03 bb Z,hp2],
   by simp [uN (Z : bt≠au),hr5 bt Z Z,hr4 bt Z Z,h03 bt Z,hqp],
   by simp [uN (Z : bj≠au),hr5 bj Z Z,hr4 bj Z Z,mG],
   by simp [uN (Z : aq≠au),hr5 aq Z Z,hr4 aq Z Z,hr3 aq Z Z,hr2 aq Z Z,hq1],
   by simp [uN (Z : aM≠au),hr5 aM Z Z,hr4 aM Z Z,hr3 aM Z Z,hqn2],
   by simp [mLt (by omega : 0 < M)],
   by simp [uN (Z : am≠au),a1T]⟩
 refine ac.seq hc6 ?_
 intro s6 ⟨hm6,h06,hh6,rK,hqp6,a07,hqc6,hqn6,zX,v1⟩
 have hc7 : ac M (aC a8 0) s6 1 fun s7 =>
   s7.mem=st.mem∧a5 29 st s7∧s7.reg bn=2 ^ hA∧s7.reg bb=2 ^ hA∧s7.reg bt=qPtr ∧
   s7.reg bj=hA∧s7.reg aq=9*S∧s7.reg aM=10*S∧s7.reg au=0∧s7.reg am=Q.length∧s7.reg a8=0 :=
  ⟨{ s6 with reg:=update s6.reg a8 (0 % M) },1,Eval.const a8 0 s6,le_refl _,hm6,
   fun r hr => by simp [uN (show r≠a8 by dsimp only [a8];omega),h06 r hr],
   by simp [uN (Z : bn≠a8),hh6],
   by simp [uN (Z : bb≠a8),rK],
   by simp [uN (Z : bt≠a8),hqp6],
   by simp [uN (Z : bj≠a8),a07],
   by simp [uN (Z : aq≠a8),hqc6],
   by simp [uN (Z : aM≠a8),hqn6],
   by simp [uN (Z : au≠a8),zX],
   by simp [uN (Z : am≠a8),v1],
   by simp [mLt (by omega : 0 < M)]⟩
 refine ac.seq hc7 ?_
 intro s7 ⟨hm7,h07,hh7,a2r,hqp7,a0q,hqc7,hqn7,a1m,xB,hi7⟩
 let pref:=fun k => ((List.range k).filter (fun j => decide (1 < Q.getD j 0))).map (fun j => (0,j))
 have gu:=bH (M:=M) (idx:=a8) (stop:=am) (rOne:=R_ONE)
  (body:=ag [
   ab ay (b8 (aa (a0 bt) (a0 a8))),
   .ifLT R_ONE ay (ag [
    aO (aa (a0 aq) (aw (ad 2) (a0 au))) (ad 0),
    aO (aa (aa (a0 aq) (aw (ad 2) (a0 au))) (ad 1)) (a0 a8),
    bN au au R_ONE
   ]) .nop
  ])
  (Inv:=fun k s =>
   a5 29 st s∧s.reg bn=2 ^ hA∧s.reg bb=2 ^ hA∧s.reg bt=qPtr ∧
   s.reg bj=hA∧s.reg aq=9*S∧s.reg aM=10*S∧s.reg am=Q.length ∧
   s.reg au=(pref k).length ∧
   bs (9*S) (9*S+2*(pref k).length) st s ∧
   bG s.mem (9*S) (pref k))
  (bound:=fun _ => 26) Z Z
  (by
   intro k s ⟨hreg,hh_s,rt,gR,fX,fR,kp,hN,gO,fC,gN⟩ hk fE hlt _
   have fF : k < Q.length:=by rw [hN] at hlt;exact hlt
   have ms : (pref k).length ≤ k:=by
    dsimp only [pref];rw [List.length_map];exact le_trans (List.length_filter_le _ _) (by simp)
   have hz_s : s.reg R_ZERO=0:=by rw [hreg R_ZERO Z,hstd.z]
   have jP : s.mem (qPtr+k)=Q.getD k 0:=by
    rw [fC (qPtr+k) (by rcases rh with h' | h' <;> omega)]
    exact jU k fF
   have hq_ltB : Q.getD k 0 < B:=by
    have hget : Q.getD k 0=Q[k]'fF:=by
     rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem fF,Option.getD_some]
    rw [hget];exact jJ _ (List.getElem_mem fF)
   obtain ⟨sa,ha1,hma,hda,hra⟩:=bv (M:=M) (dst:=ay)
    (e:=b8 (aa (a0 bt) (a0 a8))) (st:=s)
    Z Z hz_s
    (by simp [gR,hk];repeat' apply And.intro <;> omega)
    (by simp only [eMem_eval,eAdd_eval,eReg_eval,gR,hk,jP];omega)
   have hda' : sa.reg ay=Q.getD k 0:=by rw [hda];simp only [eMem_eval,eAdd_eval,eReg_eval,gR,hk,jP]
   have fD : pref (k+1)=pref k ++ if 1 < Q.getD k 0 then [(0,k)] else []:=by
    dsimp only [pref]
    rw [List.range_succ,List.filter_append,List.map_append]
    congr 1;simp only [List.filter_cons,List.filter_nil]
    by_cases hq1 : 1 < Q.getD k 0 <;> simp only [hq1,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,List.map_cons,List.map_nil]
   by_cases hq1 : 1 < Q.getD k 0
   .
    have m4 : sa.reg au=(pref k).length:=by rw [hra au Z Z,gO]
    have p4 : sa.reg aq=9*S:=by rw [hra aq Z Z,fR]
    have xv : sa.reg R_ZERO=0:=by rw [hra R_ZERO Z Z,hz_s]
    obtain ⟨sb',hb1,hmb,hrb⟩:=bx (M:=M)
     (addr:=aa (a0 aq) (aw (ad 2) (a0 au))) (val:=ad 0) (st:=sa)
     Z Z xv
     (by simp [p4,m4];repeat' apply And.intro <;> omega) (by simp;omega)
    obtain ⟨sc,hc1,hmc,hrc⟩:=bx (M:=M)
     (addr:=aa (aa (a0 aq) (aw (ad 2) (a0 au))) (ad 1)) (val:=a0 a8) (st:=sb')
     Z Z (by rw [hrb R_ZERO Z,xv])
     (by simp [hrb aq Z,p4,hrb au Z,m4];repeat' apply And.intro <;> omega)
     (by simp [hrb a8 Z,hra a8 Z Z,hk];omega)
    have hadd:=Eval.binop (M:=M) .add au au R_ONE sc
    set sd : State:={ sc with reg:=update sc.reg au (wordOp M .add (sc.reg au) (sc.reg R_ONE)) }
    have fB : ∀ r < 100,r≠ay->sc.reg r=s.reg r:=fun r hr hne => by
     rw [hrc r hr,hrb r hr,hra r hr hne]
    have fG : ∀ r < 100,r≠ay->r≠au->sd.reg r=s.reg r:=fun r hr h1 h2 => by
     dsimp only [sd];rw [uN h2,fB r hr h1]
    have wX : sd.reg au=(pref k).length+1:=by
     simp only [sd,uS,wordOp,fB au Z Z,gO,
      fB R_ONE Z Z,fE,mLt (by omega : (pref k).length+1 < M)]
    have kd : ∀ x,sd.mem x=if x=9*S+2*(pref k).length+1 then k
      else if x=9*S+2*(pref k).length then 0 else s.mem x:=fun x => by
     dsimp only [sd]
     rw [hmc];simp only [eAdd_eval,eMul_eval,eReg_eval,eLit_eval,
      hrb aq Z,p4,hrb au Z,m4,
      hrb a8 Z,hra a8 Z Z,hk]
     by_cases h1 : x=9*S+2*(pref k).length+1
     . subst h1;simp
     .
      rw [uN h1,if_neg h1,hmb]
      simp only [eAdd_eval,eMul_eval,eReg_eval,eLit_eval,p4,m4,hma]
      by_cases h2 : x=9*S+2*(pref k).length
      . subst h2;simp
      . rw [uN h2,if_neg h2]
    have fI : (pref (k+1)).length=(pref k).length+1:=by rw [fD,if_pos hq1,List.length_append];simp
    refine ⟨sd,_,Eval.seq ha1 (Eval.ifLT_true (by rw [hra R_ONE Z Z,fE,hda'];exact hq1)
     (Eval.seq hb1 (Eval.seq hc1 hadd))),by decide,
     by rw [fG a8 Z Z Z,hk],
     by rw [fG am Z Z Z],
     by rw [fG R_ONE Z Z Z,fE],
     fun r hr => by dsimp only;rw [uN (by dsimp only [a8];omega),fG r (by omega) (by dsimp only [ay];omega) (by dsimp only [au];omega),hreg r hr],
     by dsimp only;rw [uN Z,fG bn Z Z Z,hh_s],
     by dsimp only;rw [uN Z,fG bb Z Z Z,rt],
     by dsimp only;rw [uN Z,fG bt Z Z Z,gR],
     by dsimp only;rw [uN Z,fG bj Z Z Z,fX],
     by dsimp only;rw [uN Z,fG aq Z Z Z,fR],
     by dsimp only;rw [uN Z,fG aM Z Z Z,kp],
     by dsimp only;rw [uN Z,fG am Z Z Z,hN],
     by dsimp only;rw [uN Z,wX,fI],
     fun x hx => by
      dsimp only;rw [kd x,if_neg (by rw [fI] at hx;omega),if_neg (by rw [fI] at hx;omega)]
      exact fC x (by rw [fI] at hx;omega),
     by
       rw [fD,if_pos hq1]
       refine cU (fun i hi => ?_) (fun i hi => ?_)
       .
        dsimp only
        rw [kd _,if_neg (by omega),if_neg (by omega),kd _,if_neg (by omega),if_neg (by omega)]
        exact gN i hi
       .
        have hi0 : i=0:=by simp at hi;omega
        subst hi0;dsimp only
        rw [kd _,if_neg (by omega),if_pos (by omega),kd _,if_pos (by omega)];simp⟩
   .
    have fV : (pref (k+1)).length=(pref k).length:=by rw [fD,if_neg hq1,List.append_nil]
    refine ⟨sa,_,Eval.seq ha1 (Eval.ifLT_false (by rw [hra R_ONE Z Z,fE,hda'];exact hq1) (Eval.nop sa)),
     by decide,
     by rw [hra a8 Z Z,hk],
     by rw [hra am Z Z],
     by rw [hra R_ONE Z Z,fE],
     fun r hr => by dsimp only;rw [uN (by dsimp only [a8];omega),hra r (by omega) (by dsimp only [ay];omega),hreg r hr],
     by dsimp only;rw [uN Z,hra bn Z Z,hh_s],
     by dsimp only;rw [uN Z,hra bb Z Z,rt],
     by dsimp only;rw [uN Z,hra bt Z Z,gR],
     by dsimp only;rw [uN Z,hra bj Z Z,fX],
     by dsimp only;rw [uN Z,hra aq Z Z,fR],
     by dsimp only;rw [uN Z,hra aM Z Z,kp],
     by dsimp only;rw [uN Z,hra am Z Z,hN],
     by dsimp only;rw [uN Z,hra au Z Z,gO,fV],
     fun x hx => by dsimp only;rw [hma];exact fC x (by rw [fV] at hx;exact hx),
     by rw [fD,if_neg hq1,List.append_nil];dsimp only;rw [hma];exact gN⟩)
  (lo:=0) (hi:=Q.length) (st:=s7) (Nat.zero_le _) (by omega) hi7 xB
  (by rw [h07 R_ONE Z,hstd.one])
  ⟨h07,hh7,a2r,hqp7,a0q,hqc7,hqn7,xB,by simp [pref,a1m],
   fun x _ => by rw [hm7],fun i hi => by simp [pref] at hi⟩
 obtain ⟨s8,t8,he8,ht8,_,_,_,hr08,hh8,a2z,hqp8,a0c,hqc8,hqn8,_,a1P,hm8,wb⟩:=gu
 have k6 : pref Q.length=ap A Q hA hA:=(f0 A Q hA).symm
 have hlen_le_Q : (ap A Q hA hA).length ≤ Q.length:=by
  rw [← k6];dsimp only [pref];rw [List.length_map];exact le_trans (List.length_filter_le _ _) (by simp)
 have ht8' : t8 ≤ 2+Q.length*29:=by
  simp only [Finset.sum_const,Nat.card_Ico,Nat.sub_zero,smul_eq_mul] at ht8;exact ht8
 refine ⟨s8,t8,he8,ht8',hr08,hh8,a2z,hqp8,a0c,hqc8,hqn8,by rw [a1P,k6],
  fun x hx => hm8 x (by rw [k6];omega),by rwa [k6] at wb⟩
def bT : Stmt :=
 ag [
  ab cg (b8 (aa (a0 aq) (aw (ad 2) (a0 ba)))),
  aC aD 0,
  aC ay 1,
  .whileLT R_ZERO ay (ag [
   ab aW (aa (a0 ba) (a0 aD)),
   .ifLT aW au (ag [
    ab bz (b8 (aa (a0 aq) (aw (ad 2) (a0 aW)))),
    .ifLT bz cg (aC ay 0) (
     .ifLT cg bz (aC ay 0) (ag [
      ab bp (b8 (aa (aa (a0 aq) (aw (ad 2) (a0 aW))) (ad 1))),
      aO (aa (aw (ad 11) (a0 ar)) (a0 aD)) (b8 (aa (a0 bt) (a0 bp))),
      bN aD aD R_ONE
     ])
    )
   ]) (aC ay 0)
  ])
 ]
lemma dZ {M B S qCur qPtr pos u gcnt : ℕ}
  {act : List (ℕ × ℕ)} {Q : List ℕ} {st : State}
  (hstd : StdRegs B st) (hS : st.reg ar=S)
  (hqc : st.reg aq=qCur) (hact : st.reg au=act.length)
  (hpos : st.reg ba=pos) (hqp : st.reg bt=qPtr)
  (hAct : bG st.mem qCur act)
  (hQ : aX st.mem qPtr Q)
  (jJ : ∀ q ∈ Q,q < B)
  (hpos_lt : pos+gcnt ≤ act.length) (hgcnt_pos : 1 ≤ gcnt)
  (hgrp : ∀ t < gcnt,(act.getD (pos+t) (0,0)).1=u∧(act.getD (pos+t) (0,0)).2 < Q.length)
  (hend : pos+gcnt < act.length->(act.getD (pos+gcnt) (0,0)).1≠u)
  (hu_M : u < M) (wf : pos+gcnt < act.length->(act.getD (pos+gcnt) (0,0)).1 < M)
  (nW : qCur+2*act.length ≤ 11*S∨11*S+gcnt ≤ qCur)
  (ts : qPtr+Q.length ≤ 11*S∨11*S+gcnt ≤ qPtr)
  (x9 : qCur+2*act.length+10 < M) (a0P : qPtr+Q.length+10 < M)
  (hM_S : 20*S+100 < M) (hgcnt_S : gcnt+10 < S) (hB_M : B+10 < M) :
  ac M bT st (45*gcnt+35) fun st' =>
   a5 38 st st' ∧
   st'.reg cg=u∧st'.reg aD=gcnt ∧
   bs (11*S) (11*S+gcnt) st st' ∧
   (∀ t < gcnt,st'.mem (11*S+t)=Q.getD (act.getD (pos+t) (0,0)).2 0):=by
 dsimp only [bT,ag]
 refine ac.weaken (T:=7+(1+(1+(gcnt*42+25)))) ?_ (by omega) (fun _ h' => h')
 have wA : st.mem (qCur+2*pos)=u:=by
  have h0:=(hAct pos (by omega)).1
  have h1:=(hgrp 0 (by omega)).1
  simpa using h0.trans h1
 refine ac.seq (a9 (M:=M) (dst:=cg) (v:=u) Z Z hstd.z
  (by simp [hqc,hpos];repeat' apply And.intro <;> omega) (by simp [hqc,hpos,wA]) hu_M) ?_
 intro s1 ⟨hm1,hu1,hr1⟩
 have hc2 : ac M (aC aD 0) s1 1 fun s2 =>
   s2.mem=st.mem∧a5 38 st s2∧s2.reg cg=u∧s2.reg aD=0 :=
  ⟨{ s1 with reg:=update s1.reg aD (0 % M) },1,Eval.const aD 0 s1,le_refl _,hm1,
   fun r hr => by simp [uN (show r≠aD by dsimp only [aD];omega),hr1 r (by omega) (show r≠cg by dsimp only [cg];omega)],
   by simp [uN (Z : cg≠aD),hu1],
   by simp [mLt (by omega : 0 < M)]⟩
 refine ac.seq hc2 ?_
 intro s2 ⟨hm2,h02,hu2,hg2⟩
 have hc3 : ac M (aC ay 1) s2 1 fun s3 =>
   s3.mem=st.mem∧a5 38 st s3∧s3.reg cg=u∧s3.reg aD=0∧s3.reg ay=1 :=
  ⟨{ s2 with reg:=update s2.reg ay (1 % M) },1,Eval.const ay 1 s2,le_refl _,hm2,
   fun r hr => by simp [uN (show r≠ay by dsimp only [ay];omega),h02 r hr],
   by simp [uN (Z : cg≠ay),hu2],
   by simp [uN (Z : aD≠ay),hg2],
   by simp [mLt (by omega : 1 < M)]⟩
 refine ac.seq hc3 ?_
 intro s3 ⟨hm3,h03,hu3,hg3,hfl3⟩
 suffices gu : ∀ (rem t : ℕ) (s : State),
   t+rem=gcnt->a5 38 st s->s.reg cg=u->s.reg aD=t->s.reg ay=1 →
   bs (11*S) (11*S+t) st s →
   (∀ i < t,s.mem (11*S+i)=Q.getD (act.getD (pos+i) (0,0)).2 0) →
   ac M (.whileLT R_ZERO ay (ag [
    ab aW (aa (a0 ba) (a0 aD)),
    .ifLT aW au (ag [
     ab bz (b8 (aa (a0 aq) (aw (ad 2) (a0 aW)))),
     .ifLT bz cg (aC ay 0) (
      .ifLT cg bz (aC ay 0) (ag [
       ab bp (b8 (aa (aa (a0 aq) (aw (ad 2) (a0 aW))) (ad 1))),
       aO (aa (aw (ad 11) (a0 ar)) (a0 aD)) (b8 (aa (a0 bt) (a0 bp))),
       bN aD aD R_ONE
      ])
     )
    ]) (aC ay 0)
   ])) s (rem*42+25) fun st' =>
    a5 38 st st'∧st'.reg cg=u∧st'.reg aD=gcnt ∧
    bs (11*S) (11*S+gcnt) st st' ∧
    (∀ i < gcnt,st'.mem (11*S+i)=Q.getD (act.getD (pos+i) (0,0)).2 0) by
  exact gu gcnt 0 s3 (by omega) h03 hu3 hg3 hfl3 (fun _ _ => by rw [hm3]) (fun i hi => by omega)
 intro rem
 induction rem with
 | zero =>
   intro t s ht hreg hu_s hg_s pC fC j5
   have hteq : t=gcnt:=by omega
   rw [hteq] at hg_s fC j5
   have hstd_s:=hreg.std Z hstd
   have gY : s.reg ba=pos:=by rw [hreg ba Z,hpos]
   have gO : s.reg au=act.length:=by rw [hreg au Z,hact]
   have fR : s.reg aq=qCur:=by rw [hreg aq Z,hqc]
   obtain ⟨sa,ha1,hma,hda,hra⟩:=bv (M:=M) (dst:=aW)
    (e:=aa (a0 ba) (a0 aD)) (st:=s) Z Z hstd_s.z
    (by simp [gY,hg_s];repeat' apply And.intro <;> omega) (by simp [gY,hg_s];omega)
   have hda' : sa.reg aW=pos+gcnt:=by rw [hda];simp [gY,hg_s]
   by_cases hlt : pos+gcnt < act.length
   .
    have hne : (act.getD (pos+gcnt) (0,0)).1≠u:=hend hlt
    set u':=(act.getD (pos+gcnt) (0,0)).1
    have a2A : u' < M:=wf hlt
    have jm' : sa.mem (qCur+2*(pos+gcnt))=u':=by
     rw [hma,fC _ (by rcases nW with h' | h' <;> omega)]
     exact (hAct (pos+gcnt) hlt).1
    obtain ⟨sb',hb1,hmb,hdb,hrb⟩:=bv (M:=M) (dst:=bz)
     (e:=b8 (aa (a0 aq) (aw (ad 2) (a0 aW)))) (st:=sa) Z Z
     (by rw [hra R_ZERO Z Z,hstd_s.z])
     (by simp [hra aq Z Z,fR,hda'];repeat' apply And.intro <;> omega)
     (by simp [hra aq Z Z,fR,hda',jm'];exact a2A)
    have hdb' : sb'.reg bz=u':=by rw [hdb];simp [hra aq Z Z,fR,hda',jm']
    have fJ : ∀ r < 40,sb'.reg r=s.reg r:=fun r hr => by
     rw [hrb r (by omega) (by dsimp only [bz];omega),hra r (by omega) (by dsimp only [aW];omega)]
    set sc : State:={ sb' with reg:=update sb'.reg ay (0 % M) }
    have rV : Eval M (aC ay 0) sb' sc 1:=Eval.const ay 0 sb'
    have uc : sc.reg ay=0:=by simp [sc,mLt (by omega : 0 < M)]
    have gU : ∀ r < 40,sc.reg r=s.reg r:=fun r hr => by
     dsimp only [sc];rw [uN (by dsimp only [ay];omega),fJ r hr]
    have wm : ∃ t',Eval M (.ifLT bz cg (aC ay 0) (.ifLT cg bz (aC ay 0) (ag [
      ab bp (b8 (aa (aa (a0 aq) (aw (ad 2) (a0 aW))) (ad 1))),
      aO (aa (aw (ad 11) (a0 ar)) (a0 aD)) (b8 (aa (a0 bt) (a0 bp))),
      bN aD aD R_ONE
     ]))) sb' sc t'∧t' ≤ 4:=by
     by_cases hlt1 : u' < u
     . exact ⟨1+1,Eval.ifLT_true (by rw [hdb',fJ cg Z,hu_s];exact hlt1) rV,by omega⟩
     .
      have hlt2 : u < u':=by omega
      exact ⟨1+(1+1)+1,Eval.ifLT_false (by rw [hdb',fJ cg Z,hu_s];exact hlt1)
       (Eval.ifLT_true (by rw [hdb',fJ cg Z,hu_s];exact hlt2) rV),by omega⟩
    obtain ⟨t',hbr,ht'⟩:=wm
    have pO : Eval M (ag [
      ab aW (aa (a0 ba) (a0 aD)),
      .ifLT aW au (ag [
       ab bz (b8 (aa (a0 aq) (aw (ad 2) (a0 aW)))),
       .ifLT bz cg (aC ay 0) (
        .ifLT cg bz (aC ay 0) (ag [
         ab bp (b8 (aa (aa (a0 aq) (aw (ad 2) (a0 aW))) (ad 1))),
         aO (aa (aw (ad 11) (a0 ar)) (a0 aD)) (b8 (aa (a0 bt) (a0 bp))),
         bN aD aD R_ONE
        ])
       )
      ]) (aC ay 0)
     ]) s sc _ :=
     Eval.seq ha1 (Eval.ifLT_true (by rw [hda',hra au Z Z,gO];exact hlt) (Eval.seq hb1 hbr))
    refine ⟨sc,_,Eval.whileLT_true (by rw [hstd_s.z,pC];omega) pO
     (Eval.whileLT_false (by rw [gU R_ZERO Z,hstd_s.z,uc];omega)),
     by dsimp [Expr.cost,aa,aw,b8,a0,ad];omega,
     fun r hr => by rw [gU r (by omega),hreg r hr],
     by rw [gU cg Z,hu_s],
     by rw [gU aD Z,hg_s],
     by dsimp only [sc];rw [hmb,hma];exact fC,
     by dsimp only [sc];rw [hmb,hma];exact j5⟩
   .
    set sc : State:={ sa with reg:=update sa.reg ay (0 % M) }
    have rV : Eval M (aC ay 0) sa sc 1:=Eval.const ay 0 sa
    have uc : sc.reg ay=0:=by simp [sc,mLt (by omega : 0 < M)]
    have gU : ∀ r < 40,sc.reg r=s.reg r:=fun r hr => by
     dsimp only [sc];rw [uN (by dsimp only [ay];omega),hra r (by omega) (by dsimp only [aW];omega)]
    refine ⟨sc,_,Eval.whileLT_true (by rw [hstd_s.z,pC];omega)
     (Eval.seq ha1 (Eval.ifLT_false (by rw [hda',hra au Z Z,gO];exact hlt) rV))
     (Eval.whileLT_false (by rw [gU R_ZERO Z,hstd_s.z,uc];omega)),
     by dsimp [Expr.cost,aa,a0];omega,
     fun r hr => by rw [gU r (by omega),hreg r hr],
     by rw [gU cg Z,hu_s],
     by rw [gU aD Z,hg_s],
     by dsimp only [sc];rw [hma];exact fC,
     by dsimp only [sc];rw [hma];exact j5⟩
 | succ rem ih =>
   intro t s ht hreg hu_s hg_s pC fC j5
   have hstd_s:=hreg.std Z hstd
   have gY : s.reg ba=pos:=by rw [hreg ba Z,hpos]
   have gO : s.reg au=act.length:=by rw [hreg au Z,hact]
   have fR : s.reg aq=qCur:=by rw [hreg aq Z,hqc]
   have gR : s.reg bt=qPtr:=by rw [hreg bt Z,hqp]
   have hS_s : s.reg ar=S:=by rw [hreg ar Z,hS]
   have rX : t < gcnt:=by omega
   have rg : pos+t < act.length:=by omega
   have hu_t : (act.getD (pos+t) (0,0)).1=u:=(hgrp t rX).1
   set jt:=(act.getD (pos+t) (0,0)).2
   have zD : jt < Q.length:=(hgrp t rX).2
   have jm : s.mem (qCur+2*(pos+t))=u:=by
    rw [fC _ (by rcases nW with h' | h' <;> omega)];exact (hAct (pos+t) rg).1.trans hu_t
   have jp : s.mem (qCur+2*(pos+t)+1)=jt:=by
    rw [fC _ (by rcases nW with h' | h' <;> omega)];exact (hAct (pos+t) rg).2
   have jP : s.mem (qPtr+jt)=Q.getD jt 0:=by
    rw [fC _ (by rcases ts with h' | h' <;> omega)];exact hQ jt zD
   obtain ⟨sa,ha1,hma,hda,hra⟩:=bv (M:=M) (dst:=aW)
    (e:=aa (a0 ba) (a0 aD)) (st:=s) Z Z hstd_s.z
    (by simp [gY,hg_s];repeat' apply And.intro <;> omega) (by simp [gY,hg_s];omega)
   have hda' : sa.reg aW=pos+t:=by rw [hda];simp [gY,hg_s]
   obtain ⟨sb',hb1,hmb,hdb,hrb⟩:=bv (M:=M) (dst:=bz)
    (e:=b8 (aa (a0 aq) (aw (ad 2) (a0 aW)))) (st:=sa) Z Z
    (by rw [hra R_ZERO Z Z,hstd_s.z])
    (by simp [hra aq Z Z,fR,hda'];repeat' apply And.intro <;> omega)
    (by simp [hra aq Z Z,fR,hda',hma,jm];exact hu_M)
   have hdb' : sb'.reg bz=u:=by rw [hdb];simp [hra aq Z Z,fR,hda',hma,jm]
   have fJ : ∀ r < 55,sb'.reg r=s.reg r:=fun r hr => by
    rw [hrb r (by omega) (by dsimp only [bz];omega),hra r (by omega) (by dsimp only [aW];omega)]
   have tz : sb'.reg aW=pos+t:=by rw [hrb aW Z Z,hda']
   obtain ⟨sc,hc1,hmc,hdc,hrc⟩:=bv (M:=M) (dst:=bp)
    (e:=b8 (aa (aa (a0 aq) (aw (ad 2) (a0 aW))) (ad 1))) (st:=sb') Z Z
    (by rw [fJ R_ZERO Z,hstd_s.z])
    (by simp [fJ aq Z,fR,tz];repeat' apply And.intro <;> omega)
    (by simp [fJ aq Z,fR,tz,hmb,hma,jp];omega)
   have hdc' : sc.reg bp=jt:=by rw [hdc];simp [fJ aq Z,fR,tz,hmb,hma,jp]
   have fB : ∀ r < 55,sc.reg r=s.reg r:=fun r hr => by
    rw [hrc r (by omega) (by dsimp only [bp];omega),fJ r hr]
   obtain ⟨sd,hd1,hmd,hrd⟩:=bx (M:=M)
    (addr:=aa (aw (ad 11) (a0 ar)) (a0 aD))
    (val:=b8 (aa (a0 bt) (a0 bp))) (st:=sc) Z Z
    (by rw [fB R_ZERO Z,hstd_s.z])
    (by simp [fB ar Z,hS_s,fB aD Z,hg_s];repeat' apply And.intro <;> omega)
    (by simp [fB bt Z,gR,hdc'];repeat' apply And.intro <;> omega)
   have yW:=Eval.binop (M:=M) .add aD aD R_ONE sd
   set se : State:={ sd with reg:=update sd.reg aD (wordOp M .add (sd.reg aD) (sd.reg R_ONE)) }
   have fH : ∀ r < 55,r≠aD->se.reg r=s.reg r:=fun r hr hne => by
    dsimp only [se];rw [uN hne,hrd r (by omega),fB r hr]
   have a1R : se.reg aD=t+1:=by
    simp only [se,uS,wordOp,hrd aD Z,fB aD Z,hg_s,
     hrd R_ONE Z,fB R_ONE Z,hstd_s.one,mLt (by omega : t+1 < M)]
   have jG : se.mem=update s.mem (11*S+t) (Q.getD jt 0):=by
    dsimp only [se];rw [hmd]
    simp only [eAdd_eval,eMul_eval,eReg_eval,eLit_eval,eMem_eval,
     fB ar Z,hS_s,fB aD Z,hg_s,
     fB bt Z,gR,hdc',hmc,hmb,hma,jP]
   have pO : Eval M (ag [
     ab aW (aa (a0 ba) (a0 aD)),
     .ifLT aW au (ag [
      ab bz (b8 (aa (a0 aq) (aw (ad 2) (a0 aW)))),
      .ifLT bz cg (aC ay 0) (
       .ifLT cg bz (aC ay 0) (ag [
        ab bp (b8 (aa (aa (a0 aq) (aw (ad 2) (a0 aW))) (ad 1))),
        aO (aa (aw (ad 11) (a0 ar)) (a0 aD)) (b8 (aa (a0 bt) (a0 bp))),
        bN aD aD R_ONE
       ])
      )
     ]) (aC ay 0)
    ]) s se _ :=
    Eval.seq ha1 (Eval.ifLT_true (by rw [hda',hra au Z Z,gO];exact rg)
     (Eval.seq hb1 (Eval.ifLT_false (by rw [hdb',fJ cg Z,hu_s];omega)
      (Eval.ifLT_false (by rw [hdb',fJ cg Z,hu_s];omega)
       (Eval.seq hc1 (Eval.seq hd1 yW))))))
   have hrec:=ih (t+1) se (by omega)
    (fun r hr => by rw [fH r (by omega) (by dsimp only [aD];omega),hreg r hr])
    (by rw [fH cg Z Z,hu_s]) a1R
    (by rw [fH ay Z Z,pC])
    (fun x hx => by rw [jG,uN (by omega)];exact fC x (by omega))
    (fun i hi => by
     rw [jG]
     by_cases hit : i=t
     . subst hit;rw [uS]
     . rw [uN (by omega)];exact j5 i (by omega))
   obtain ⟨sf,tf,hef,htf,hrf⟩:=hrec
   refine ⟨sf,_,Eval.whileLT_true (by rw [hstd_s.z,pC];omega) pO hef,?_,hrf⟩
   dsimp [Expr.cost,aa,aw,b8,a0,ad];omega
def bM (parity : ℕ) : Stmt :=
 ag [
  aC a8 0,
  cn a8 aD R_ONE (ag [
   ab am (b8 (aa (aw (ad 13) (a0 ar)) (a0 a8))),
   ab ay (b8 (aa (aw (ad 11) (a0 ar)) (a0 a8))),
   e6 am ay aW,
   .ifLT R_ONE aW (ag [
    ab bz (b8 (aa (aa (a0 aq) (aw (ad 2) (aa (a0 ba) (a0 a8)))) (ad 1))),
    aO (aa (a0 aM) (aw (ad 2) (a0 ah))) (aa (aw (ad 2) (a0 cg)) (ad parity)),
    aO (aa (aa (a0 aM) (aw (ad 2) (a0 ah))) (ad 1)) (a0 bz),
    bN ah ah R_ONE
   ]) .nop
  ])
 ]
lemma ds {M B S qCur qNxt pos u gcnt nxtOld childVal parity : ℕ}
  {js : List ℕ} {Q : List ℕ} {st : State}
  (hstd : StdRegs B st) (hS : st.reg ar=S)
  (hqc : st.reg aq=qCur) (hqn : st.reg aM=qNxt)
  (hnxt : st.reg ah=nxtOld) (hpos : st.reg ba=pos)
  (hu : st.reg cg=u) (hg : st.reg aD=gcnt) (a0y : js.length=gcnt)
  (w4 : ∀ t < gcnt,st.mem (qCur+2*(pos+t)+1)=js.getD t 0)
  (sJ : ∀ t < gcnt,st.mem (11*S+t)=Q.getD (js.getD t 0) 0)
  (p8 : ∀ t < gcnt,st.mem (13*S+t)=childVal % Q.getD (js.getD t 0) 0)
  (a1M : ∀ t < gcnt,1 < Q.getD (js.getD t 0) 0∧Q.getD (js.getD t 0) 0 < B)
  (q1 : qCur+2*(pos+gcnt) ≤ qNxt+2*nxtOld∨qNxt+2*(nxtOld+gcnt) ≤ qCur)
  (pq : 11*S+gcnt ≤ qNxt+2*nxtOld∨qNxt+2*(nxtOld+gcnt) ≤ 11*S)
  (pS : 13*S+gcnt ≤ qNxt+2*nxtOld∨qNxt+2*(nxtOld+gcnt) ≤ 13*S)
  (x9 : qCur+2*(pos+gcnt)+10 < M)
  (hM_qn : qNxt+2*(nxtOld+gcnt)+10 < M)
  (hM_S : 20*S+100 < M) (hg_S : gcnt+10 < S)
  (hM_u : 2*u+parity+10 < M) (xF : ∀ t < gcnt,js.getD t 0 < M) (hB_M : 2*B+10 < M) :
  let emitted:=(js.filter (fun j => decide (1 < Nat.gcd childVal (Q.getD j 0)))).map (fun j => (2*u+parity,j))
  ac M (bM parity) st (gcnt*(10*((2*B).log2+1)+75)+10) fun st' =>
   (∀ r < 52,r≠ah->st'.reg r=st.reg r) ∧
   st'.reg ah=nxtOld+emitted.length ∧
   bs (qNxt+2*nxtOld) (qNxt+2*(nxtOld+emitted.length)) st st' ∧
   bG st'.mem (qNxt+2*nxtOld) emitted:=by
 let pref:=fun k => ((js.take k).filter (fun j => decide (1 < Nat.gcd childVal (Q.getD j 0)))).map (fun j => (2*u+parity,j))
 dsimp only [bM,ag]
 refine ac.weaken (T:=1+(2+gcnt*((10*((2*B).log2+1)+70)+3))) ?_
  (by
   have h1 : gcnt*((10*((2*B).log2+1)+70)+3) ≤ gcnt*(10*((2*B).log2+1)+75) :=
    mL gcnt (by omega)
   omega) (fun _ h' => h')
 have hc0 : ac M (aC a8 0) st 1 fun s1 =>
   s1.mem=st.mem∧s1.reg a8=0∧(∀ r < 52,s1.reg r=st.reg r) :=
  ⟨{ st with reg:=update st.reg a8 (0 % M) },1,Eval.const a8 0 st,le_refl _,rfl,
   by simp [mLt (by omega : 0 < M)],
   fun r hr => by simp [uN (show r≠a8 by dsimp only [a8];omega)]⟩
 refine ac.seq hc0 ?_
 intro s1 ⟨hm1,hi1,hr01⟩
 have gu:=bH (M:=M) (idx:=a8) (stop:=aD) (rOne:=R_ONE)
  (body:=ag [
   ab am (b8 (aa (aw (ad 13) (a0 ar)) (a0 a8))),
   ab ay (b8 (aa (aw (ad 11) (a0 ar)) (a0 a8))),
   e6 am ay aW,
   .ifLT R_ONE aW (ag [
    ab bz (b8 (aa (aa (a0 aq) (aw (ad 2) (aa (a0 ba) (a0 a8)))) (ad 1))),
    aO (aa (a0 aM) (aw (ad 2) (a0 ah))) (aa (aw (ad 2) (a0 cg)) (ad parity)),
    aO (aa (aa (a0 aM) (aw (ad 2) (a0 ah))) (ad 1)) (a0 bz),
    bN ah ah R_ONE
   ]) .nop
  ])
  (Inv:=fun k s =>
   (∀ r < 52,r≠ah->s.reg r=st.reg r) ∧
   s.reg ah=nxtOld+(pref k).length ∧
   bs (qNxt+2*nxtOld) (qNxt+2*(nxtOld+(pref k).length)) st s ∧
   bG s.mem (qNxt+2*nxtOld) (pref k))
  (bound:=fun _ => 10*((2*B).log2+1)+70) Z Z
  (by
   intro k s ⟨hreg,gz,fC,gN⟩ hk fE hlt _
   have fF : k < gcnt:=by rw [hreg aD Z Z,hg] at hlt;exact hlt
   have ms : (pref k).length ≤ k:=by
    dsimp only [pref];rw [List.length_map]
    exact le_trans (List.length_filter_le _ _) (List.length_take_le k js)
   have hz_s : s.reg R_ZERO=0:=by rw [hreg R_ZERO Z Z,hstd.z]
   have hS_s : s.reg ar=S:=by rw [hreg ar Z Z,hS]
   have fR : s.reg aq=qCur:=by rw [hreg aq Z Z,hqc]
   have kp : s.reg aM=qNxt:=by rw [hreg aM Z Z,hqn]
   have gY : s.reg ba=pos:=by rw [hreg ba Z Z,hpos]
   have hu_s : s.reg cg=u:=by rw [hreg cg Z Z,hu]
   set jk:=js.getD k 0
   set qk:=Q.getD jk 0
   set rk:=childVal % qk
   have hqk_bd : 1 < qk∧qk < B:=a1M k fF
   have zm : rk < B:=lt_trans (Nat.mod_lt _ (by omega)) hqk_bd.2
   have rH : s.mem (13*S+k)=rk:=by
    rw [fC _ (by rcases pS with h' | h' <;> omega)];exact p8 k fF
   have rs : s.mem (11*S+k)=qk:=by
    rw [fC _ (by rcases pq with h' | h' <;> omega)];exact sJ k fF
   have rC : s.mem (qCur+2*(pos+k)+1)=jk:=by
    rw [fC _ (by rcases q1 with h' | h' <;> omega)];exact w4 k fF
   obtain ⟨sa,ha1,hma,hda,hra⟩:=bv (M:=M) (dst:=am)
    (e:=b8 (aa (aw (ad 13) (a0 ar)) (a0 a8))) (st:=s) Z Z hz_s
    (by simp [hS_s,hk];repeat' apply And.intro <;> omega)
    (by simp only [eMem_eval,eAdd_eval,eMul_eval,eLit_eval,eReg_eval,hS_s,hk,rH];omega)
   have hda' : sa.reg am=rk:=by
    rw [hda];simp only [eMem_eval,eAdd_eval,eMul_eval,eLit_eval,eReg_eval,hS_s,hk,rH]
   obtain ⟨sb',hb1,hmb,hdb,hrb⟩:=bv (M:=M) (dst:=ay)
    (e:=b8 (aa (aw (ad 11) (a0 ar)) (a0 a8))) (st:=sa) Z Z
    (by rw [hra R_ZERO Z Z,hz_s])
    (by simp [hra ar Z Z,hS_s,hra a8 Z Z,hk];repeat' apply And.intro <;> omega)
    (by simp only [eMem_eval,eAdd_eval,eMul_eval,eLit_eval,eReg_eval,hra ar Z Z,hS_s,hra a8 Z Z,hk,hma,rs];omega)
   have hdb' : sb'.reg ay=qk:=by
    rw [hdb];simp only [eMem_eval,eAdd_eval,eMul_eval,eLit_eval,eReg_eval,hra ar Z Z,hS_s,hra a8 Z Z,hk,hma,rs]
   have fJ : ∀ r < 53,sb'.reg r=s.reg r:=fun r hr => by
    rw [hrb r (by omega) (by dsimp only [ay];omega),hra r (by omega) (by dsimp only [am];omega)]
   obtain ⟨sc,tc,hc1,htc,hmc,hrc,tD⟩:=dO (M:=M) (aReg:=am) (bReg:=ay) (outReg:=aW)
    (a:=rk) (b:=qk) (st:=sb') Z Z Z
    (by rw [fJ R_ZERO Z,hz_s]) (by rw [hrb am Z Z,hda']) hdb'
    (by omega) (by omega)
   have rD : Nat.gcd rk qk=Nat.gcd childVal qk:=fj childVal qk
   have wV : (rk+qk).log2 ≤ (2*B).log2:=by
    by_cases h0 : rk+qk=0
    . simp [h0]
    . exact (Nat.le_log2 (by omega)).mpr (le_trans (Nat.log2_self_le h0) (by omega))
   have fB : ∀ r < 53,sc.reg r=s.reg r:=fun r hr => by
    rw [hrc r (by omega) (by dsimp only [aW];omega),fJ r hr]
   have fD : pref (k+1)=pref k ++ if 1 < Nat.gcd childVal qk then [(2*u+parity,jk)] else []:=by
    dsimp only [pref]
    have mO : js.take (k+1)=js.take k ++ [js[k]'(by omega)] :=
     List.take_add_one (i:=k) (l:=js) ▸ by simp [List.getElem?_eq_getElem (by omega : k < js.length)]
    have hget : jk=js[k]'(by omega):=by
     dsimp only [jk];rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega : k < js.length),Option.getD_some]
    rw [mO,List.filter_append,List.map_append];congr 1
    simp only [List.filter_cons,List.filter_nil,← hget]
    change (if decide (1 < Nat.gcd childVal qk)=true then [jk] else []).map _ = _
    by_cases hg1 : 1 < Nat.gcd childVal qk <;> simp only [hg1,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,List.map_cons,List.map_nil]
   by_cases hg1 : 1 < Nat.gcd childVal qk
   .
    obtain ⟨sd,hd1,hmd,hdd,hrd⟩:=bv (M:=M) (dst:=bz)
     (e:=b8 (aa (aa (a0 aq) (aw (ad 2) (aa (a0 ba) (a0 a8)))) (ad 1))) (st:=sc)
     Z Z (by rw [fB R_ZERO Z,hz_s])
     (by simp [fB aq Z,fR,fB ba Z,gY,fB a8 Z,hk];repeat' apply And.intro <;> omega)
     (by simp only [eMem_eval,eAdd_eval,eMul_eval,eLit_eval,eReg_eval,fB aq Z,fR,fB ba Z,gY,fB a8 Z,hk,hmc,hmb,hma,rC];exact xF k fF)
    have hdd' : sd.reg bz=jk:=by
     rw [hdd];simp only [eMem_eval,eAdd_eval,eMul_eval,eLit_eval,eReg_eval,fB aq Z,fR,fB ba Z,gY,fB a8 Z,hk,hmc,hmb,hma,rC]
    have fG : ∀ r < 53,sd.reg r=s.reg r:=fun r hr => by
     rw [hrd r (by omega) (by dsimp only [bz];omega),fB r hr]
    obtain ⟨se,he1,hme,hre⟩:=bx (M:=M)
     (addr:=aa (a0 aM) (aw (ad 2) (a0 ah)))
     (val:=aa (aw (ad 2) (a0 cg)) (ad parity)) (st:=sd)
     Z (by simp [eAdd_uses,eMul_uses,eLit_uses,eReg_uses];decide) (by rw [fG R_ZERO Z,hz_s])
     (by simp [fG aM Z,kp,fG ah Z,gz];repeat' apply And.intro <;> omega)
     (by simp [fG cg Z,hu_s];repeat' apply And.intro <;> omega)
    obtain ⟨sf,hf1,hmf,hrf⟩:=bx (M:=M)
     (addr:=aa (aa (a0 aM) (aw (ad 2) (a0 ah))) (ad 1))
     (val:=a0 bz) (st:=se) Z Z (by rw [hre R_ZERO Z,fG R_ZERO Z,hz_s])
     (by simp [hre aM Z,fG aM Z,kp,hre ah Z,fG ah Z,gz];repeat' apply And.intro <;> omega)
     (by simp [hre bz Z,hdd'];exact xF k fF)
    have hinc:=Eval.binop (M:=M) .add ah ah R_ONE sf
    set sg : State:={ sf with reg:=update sf.reg ah (wordOp M .add (sf.reg ah) (sf.reg R_ONE)) }
    have nL : ∀ r < 53,sf.reg r=s.reg r:=fun r hr => by
     rw [hrf r (by omega),hre r (by omega),fG r hr]
    have hf : ∀ r < 53,r≠ah->sg.reg r=s.reg r:=fun r hr hne => by
     dsimp only [sg];rw [uN hne,nL r hr]
    have wL : sg.reg ah=nxtOld+(pref k).length+1:=by
     simp only [sg,uS,wordOp,nL ah Z,gz,
      nL R_ONE Z,fE,mLt (by omega : nxtOld+(pref k).length+1 < M)]
    have kh : ∀ x,sg.mem x=if x=qNxt+2*(nxtOld+(pref k).length)+1 then jk
      else if x=qNxt+2*(nxtOld+(pref k).length) then 2*u+parity else s.mem x:=fun x => by
     dsimp only [sg]
     rw [hmf];simp only [eAdd_eval,eMul_eval,eReg_eval,eLit_eval,
      hre aM Z,fG aM Z,kp,
      hre ah Z,fG ah Z,gz,hre bz Z,hdd']
     by_cases h1 : x=qNxt+2*(nxtOld+(pref k).length)+1
     . subst h1;simp
     .
      rw [uN h1,if_neg h1,hme]
      simp only [eAdd_eval,eMul_eval,eReg_eval,eLit_eval,
        fG aM Z,kp,fG ah Z,gz,fG cg Z,hu_s,
        hmd,hmc,hmb,hma]
      by_cases h2 : x=qNxt+2*(nxtOld+(pref k).length)
      . subst h2;simp
      . rw [uN h2,if_neg h2]
    have fI : (pref (k+1)).length=(pref k).length+1:=by rw [fD,if_pos hg1,List.length_append];simp
    refine ⟨sg,_,Eval.seq ha1 (Eval.seq hb1 (Eval.seq hc1
     (Eval.ifLT_true (by rw [fB R_ONE Z,fE,tD,rD];exact hg1)
      (Eval.seq hd1 (Eval.seq he1 (Eval.seq hf1 hinc)))))),
     by dsimp [Expr.cost,aa,aw,b8,a0,ad];omega,
     by rw [hf a8 Z Z,hk],
     by rw [hf aD Z Z],
     by rw [hf R_ONE Z Z,fE],
     fun r hr hne => by
      dsimp only;rw [uN (by dsimp only [a8];omega),hf r (by omega) hne,hreg r hr hne],
     by dsimp only;rw [uN Z,wL,fI];omega,
     fun x hx => by
      dsimp only
      rw [kh x,if_neg (by rw [fI] at hx;omega),if_neg (by rw [fI] at hx;omega)]
      exact fC x (by rw [fI] at hx;omega),
     by
       rw [fD,if_pos hg1]
       refine cU (fun i hi => ?_) (fun i hi => ?_)
       .
         dsimp only
         rw [kh _,if_neg (by omega),if_neg (by omega),kh _,if_neg (by omega),if_neg (by omega)]
         exact gN i hi
       .
         have hi0 : i=0:=by simp at hi;omega
         subst hi0;dsimp only
         rw [kh _,if_neg (by omega),if_pos (by omega),kh _,if_pos (by omega)];simp⟩
   .
    have fV : (pref (k+1)).length=(pref k).length:=by rw [fD,if_neg hg1,List.append_nil]
    refine ⟨sc,_,Eval.seq ha1 (Eval.seq hb1 (Eval.seq hc1
     (Eval.ifLT_false (by rw [fB R_ONE Z,fE,tD,rD];exact hg1) (Eval.nop sc)))),
     by dsimp [Expr.cost,aa,aw,b8,a0,ad];omega,
     by rw [fB a8 Z,hk],
     by rw [fB aD Z],
     by rw [fB R_ONE Z,fE],
     fun r hr hne => by dsimp only;rw [uN (by dsimp only [a8];omega),fB r (by omega),hreg r hr hne],
     by dsimp only;rw [uN Z,fB ah Z,gz,fV],
     fun x hx => by dsimp only;rw [hmc,hmb,hma];exact fC x (by rw [fV] at hx;exact hx),
     by rw [fD,if_neg hg1,List.append_nil];dsimp only;rw [hmc,hmb,hma];exact gN⟩)
  (lo:=0) (hi:=gcnt) (st:=s1) (Nat.zero_le _) (by omega) hi1
  (by rw [hr01 aD Z,hg]) (by rw [hr01 R_ONE Z,hstd.one])
  ⟨fun r hr _ => hr01 r hr,by rw [hr01 ah Z,hnxt];simp [pref],
   fun x _ => by rw [hm1],fun i hi => by simp [pref] at hi⟩
 obtain ⟨s2,t2,he2,ht2,_,_,_,hr02,tU,hm2,k3⟩:=gu
 have sT : js.take gcnt=js:=by rw [← a0y];exact List.take_length
 have fU : pref gcnt=(js.filter (fun j => decide (1 < Nat.gcd childVal (Q.getD j 0)))).map (fun j => (2*u+parity,j)):=by
  dsimp only [pref];rw [sT]
 have ht2' : t2 ≤ 2+gcnt*((10*((2*B).log2+1)+70)+3):=by
  simp only [Finset.sum_const,Nat.card_Ico,Nat.sub_zero,smul_eq_mul] at ht2;exact ht2
 exact ⟨s2,t2,he2,ht2',hr02,by rwa [fU] at tU,by rwa [fU] at hm2,by rwa [fU] at k3⟩
def dt : Stmt :=
 ag [
  aC ah 0,
  aC a8 0,
  cn a8 au R_ONE (ag [
   ab am (b8 (aa (a0 aq) (aw (ad 2) (a0 a8)))),
   ab ay (b8 (aa (aa (a0 aq) (aw (ad 2) (a0 a8))) (ad 1))),
   ab aW (b8 (aa (a0 bK) (a0 am))),
   ab bz (b8 (aa (a0 bt) (a0 ay))),
   e6 aW bz bp,
   .ifLT R_ONE bp (ag [
    aO (aa (aw (ad 14) (a0 ar)) (aw (ad 2) (a0 ah))) (a0 ay),
    aO (aa (aa (aw (ad 14) (a0 ar)) (aw (ad 2) (a0 ah))) (ad 1)) (a0 bp),
    bN ah ah R_ONE
   ]) .nop
  ])
 ]
lemma en {M B S ptA hA qPtr qCur : ℕ} {A Q : List ℕ} {st : State}
  (hstd : StdRegs B st) (hS : st.reg ar=S)
  (hpt : st.reg bK=ptA) (hqp : st.reg bt=qPtr)
  (hqc : st.reg aq=qCur) (hact : st.reg au=(ap A Q hA 0).length)
  (rF : A.length ≤ 2 ^ hA)
  (gX : ∀ a ∈ A,a < B) (jJ : ∀ q ∈ Q,q < B) (hB : 32 ≤ B)
  (uw : ∀ u < 2 ^ hA,st.mem (ptA+u)=bY A u)
  (jU : aX st.mem qPtr Q)
  (pN : bG st.mem qCur (ap A Q hA 0))
  (pA : ptA+2 ^ hA ≤ 14*S∨14*S+2*(ap A Q hA 0).length ≤ ptA)
  (pW : qPtr+Q.length ≤ 14*S∨14*S+2*(ap A Q hA 0).length ≤ qPtr)
  (kK : qCur+2*(ap A Q hA 0).length ≤ 14*S∨14*S+2*(ap A Q hA 0).length ≤ qCur)
  (sm : ptA+2 ^ hA+10 < M) (a0P : qPtr+Q.length+10 < M)
  (x9 : qCur+2*(ap A Q hA 0).length+10 < M)
  (hM_S : 20*S+100 < M) (hact_S : 2*(ap A Q hA 0).length+10 < S) (hB_M : 2*B+10 < M) :
  ac M dt st ((ap A Q hA 0).length*(10*((2*B).log2+1)+95)+10) fun st' =>
   a5 28 st st' ∧
   st'.reg ah=(an A Q).length ∧
   bs (14*S) (14*S+2*(an A Q).length) st st' ∧
   bG st'.mem (14*S) (an A Q):=by
 set act0:=ap A Q hA 0
 let pref:=fun k => ((act0.take k).filter (fun p => decide (1 < Nat.gcd (bY A p.1) (Q.getD p.2 0)))).map
  (fun p => (p.2,Nat.gcd (bY A p.1) (Q.getD p.2 0)))
 have qd : ∀ k < act0.length,(act0.getD k (0,0)).1 < 2 ^ hA∧(act0.getD k (0,0)).2 < Q.length:=by
  intro k hk
  have hmem : act0.getD k (0,0) ∈ act0:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,Option.getD_some]
   exact List.getElem_mem hk
  simp only [act0,ap,Nat.sub_zero,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range] at hmem
  rcases hmem with ⟨u,hu,j,⟨hj,_⟩,heq⟩
  dsimp only [act0,ap,Nat.sub_zero];rw [← heq];exact ⟨hu,hj⟩
 dsimp only [dt,ag]
 refine ac.weaken (T:=1+(1+(2+act0.length*((10*((2*B).log2+1)+88)+3)))) ?_
  (by
   have h1 : act0.length*((10*((2*B).log2+1)+88)+3) ≤ act0.length*(10*((2*B).log2+1)+95) :=
    mL _ (by omega)
   omega) (fun _ h' => h')
 have hc0 : ac M (aC ah 0) st 1 fun s1 =>
   s1.mem=st.mem∧s1.reg ah=0∧(∀ r < 36,s1.reg r=st.reg r) :=
  ⟨{ st with reg:=update st.reg ah (0 % M) },1,Eval.const ah 0 st,le_refl _,rfl,
   by simp [mLt (by omega : 0 < M)],
   fun r hr => by simp [uN (show r≠ah by dsimp only [ah];omega)]⟩
 refine ac.seq hc0 ?_
 intro s1 ⟨hm1,a1h,hr01⟩
 have hc1 : ac M (aC a8 0) s1 1 fun s2 =>
   s2.mem=st.mem∧s2.reg ah=0∧s2.reg a8=0∧(∀ r < 36,s2.reg r=st.reg r) :=
  ⟨{ s1 with reg:=update s1.reg a8 (0 % M) },1,Eval.const a8 0 s1,le_refl _,hm1,
   by simp [uN (Z : ah≠a8),a1h],
   by simp [mLt (by omega : 0 < M)],
   fun r hr => by simp [uN (show r≠a8 by dsimp only [a8];omega),hr01 r hr]⟩
 refine ac.seq hc1 ?_
 intro s2 ⟨hm2,tU,hi2,hr02⟩
 have gu:=bH (M:=M) (idx:=a8) (stop:=au) (rOne:=R_ONE)
  (body:=ag [
   ab am (b8 (aa (a0 aq) (aw (ad 2) (a0 a8)))),
   ab ay (b8 (aa (aa (a0 aq) (aw (ad 2) (a0 a8))) (ad 1))),
   ab aW (b8 (aa (a0 bK) (a0 am))),
   ab bz (b8 (aa (a0 bt) (a0 ay))),
   e6 aW bz bp,
   .ifLT R_ONE bp (ag [
    aO (aa (aw (ad 14) (a0 ar)) (aw (ad 2) (a0 ah))) (a0 ay),
    aO (aa (aa (aw (ad 14) (a0 ar)) (aw (ad 2) (a0 ah))) (ad 1)) (a0 bp),
    bN ah ah R_ONE
   ]) .nop
  ])
  (Inv:=fun k s =>
   a5 36 st s ∧
   s.reg ah=(pref k).length ∧
   bs (14*S) (14*S+2*(pref k).length) st s ∧
   bG s.mem (14*S) (pref k))
  (bound:=fun _ => 10*((2*B).log2+1)+88) Z Z
  (by
   intro k s ⟨hreg,gz,fC,gN⟩ hk fE hlt _
   have fF : k < act0.length:=by rw [hreg au Z,hact] at hlt;exact hlt
   have ms : (pref k).length ≤ k:=by
    dsimp only [pref];rw [List.length_map]
    exact le_trans (List.length_filter_le _ _) (List.length_take_le k act0)
   have hz_s : s.reg R_ZERO=0:=by rw [hreg R_ZERO Z,hstd.z]
   have hS_s : s.reg ar=S:=by rw [hreg ar Z,hS]
   have gK : s.reg bK=ptA:=by rw [hreg bK Z,hpt]
   have gR : s.reg bt=qPtr:=by rw [hreg bt Z,hqp]
   have fR : s.reg aq=qCur:=by rw [hreg aq Z,hqc]
   set uk:=(act0.getD k (0,0)).1
   set jk:=(act0.getD k (0,0)).2
   have yh : uk < 2 ^ hA:=(qd k fF).1
   have pf : jk < Q.length:=(qd k fF).2
   set ak:=bY A uk
   set qk:=Q.getD jk 0
   have zO : ak < B:=by
    dsimp only [ak,bY];split_ifs with h1
    . exact gX _ (List.getElem_mem h1)
    . omega
   have z4 : qk < B:=by
    have hget : qk=Q[jk]'pf:=by
     dsimp only [qk];rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem pf,Option.getD_some]
    rw [hget];exact jJ _ (List.getElem_mem pf)
   have jm : s.mem (qCur+2*k)=uk:=by
    rw [fC _ (by rcases kK with h' | h' <;> omega)];exact (pN k fF).1
   have jp : s.mem (qCur+2*k+1)=jk:=by
    rw [fC _ (by rcases kK with h' | h' <;> omega)];exact (pN k fF).2
   have jh : s.mem (ptA+uk)=ak:=by
    rw [fC _ (by rcases pA with h' | h' <;> omega)];exact uw uk yh
   have jP : s.mem (qPtr+jk)=qk:=by
    rw [fC _ (by rcases pW with h' | h' <;> omega)];exact jU jk pf
   obtain ⟨sa,ha1,hma,hda,hra⟩:=bv (M:=M) (dst:=am)
    (e:=b8 (aa (a0 aq) (aw (ad 2) (a0 a8)))) (st:=s) Z Z hz_s
    (by simp [fR,hk];repeat' apply And.intro <;> omega) (by simp [fR,hk,jm];omega)
   have hda' : sa.reg am=uk:=by rw [hda];simp [fR,hk,jm]
   obtain ⟨sb',hb1,hmb,hdb,hrb⟩:=bv (M:=M) (dst:=ay)
    (e:=b8 (aa (aa (a0 aq) (aw (ad 2) (a0 a8))) (ad 1))) (st:=sa) Z Z
    (by rw [hra R_ZERO Z Z,hz_s])
    (by simp [hra aq Z Z,fR,hra a8 Z Z,hk];repeat' apply And.intro <;> omega)
    (by simp [hra aq Z Z,fR,hra a8 Z Z,hk,hma,jp];omega)
   have hdb' : sb'.reg ay=jk:=by
    rw [hdb];simp [hra aq Z Z,fR,hra a8 Z Z,hk,hma,jp]
   have fJ : ∀ r < 53,sb'.reg r=s.reg r:=fun r hr => by
    rw [hrb r (by omega) (by dsimp only [ay];omega),hra r (by omega) (by dsimp only [am];omega)]
   obtain ⟨sc,hc1,hmc,hdc,hrc⟩:=bv (M:=M) (dst:=aW)
    (e:=b8 (aa (a0 bK) (a0 am))) (st:=sb') Z Z
    (by rw [fJ R_ZERO Z,hz_s])
    (by simp [fJ bK Z,gK,hrb am Z Z,hda'];repeat' apply And.intro <;> omega)
    (by simp [fJ bK Z,gK,hrb am Z Z,hda',hmb,hma,jh];omega)
   have hdc' : sc.reg aW=ak:=by
    rw [hdc];simp [fJ bK Z,gK,hrb am Z Z,hda',hmb,hma,jh]
   have fB : ∀ r < 53,sc.reg r=s.reg r:=fun r hr => by
    rw [hrc r (by omega) (by dsimp only [aW];omega),fJ r hr]
   have ru : sc.reg ay=jk:=by rw [hrc ay Z Z,hdb']
   obtain ⟨sd,hd1,hmd,hdd,hrd⟩:=bv (M:=M) (dst:=bz)
    (e:=b8 (aa (a0 bt) (a0 ay))) (st:=sc) Z Z
    (by rw [fB R_ZERO Z,hz_s])
    (by simp [fB bt Z,gR,ru];repeat' apply And.intro <;> omega)
    (by simp [fB bt Z,gR,ru,hmc,hmb,hma,jP];omega)
   have hdd' : sd.reg bz=qk:=by
    rw [hdd];simp [fB bt Z,gR,ru,hmc,hmb,hma,jP]
   have fG : ∀ r < 53,sd.reg r=s.reg r:=fun r hr => by
    rw [hrd r (by omega) (by dsimp only [bz];omega),fB r hr]
   have a0f : sd.reg ay=jk:=by rw [hrd ay Z Z,ru]
   have a0N : sd.reg aW=ak:=by rw [hrd aW Z Z,hdc']
   obtain ⟨se,te,he1,hte,hme,hre,nV⟩:=dO (M:=M) (aReg:=aW) (bReg:=bz) (outReg:=bp)
    (a:=ak) (b:=qk) (st:=sd) Z Z Z
    (by rw [fG R_ZERO Z,hz_s]) a0N hdd' (by omega) (by omega)
   have fH : ∀ r < 53,se.reg r=s.reg r:=fun r hr => by
    rw [hre r (by omega) (by dsimp only [bp];omega),fG r hr]
   have xG : se.reg ay=jk:=by rw [hre ay Z Z,a0f]
   have wV : (ak+qk).log2 ≤ (2*B).log2:=by
    by_cases h0 : ak+qk=0
    . simp [h0]
    . exact (Nat.le_log2 (by omega)).mpr (le_trans (Nat.log2_self_le h0) (by omega))
   have hgcd_lt : Nat.gcd ak qk < B:=by
    by_cases hq0 : qk=0
    . rw [hq0,Nat.gcd_zero_right];exact zO
    . exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right ak qk)) z4
   have fD : pref (k+1)=pref k ++ if 1 < Nat.gcd ak qk then [(jk,Nat.gcd ak qk)] else []:=by
    dsimp only [pref]
    have mO : act0.take (k+1)=act0.take k ++ [act0[k]'fF] :=
     List.take_add_one (i:=k) (l:=act0) ▸ by simp [List.getElem?_eq_getElem fF]
    have hget : act0.getD k (0,0)=act0[k]'fF:=by
     rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem fF,Option.getD_some]
    rw [mO,List.filter_append,List.map_append];congr 1
    simp only [List.filter_cons,List.filter_nil,← hget]
    change (if decide (1 < Nat.gcd ak qk)=true then [act0.getD k (0,0)] else []).map
     (fun p => (p.2,Nat.gcd (bY A p.1) (Q.getD p.2 0)))=_
    by_cases hg1 : 1 < Nat.gcd ak qk <;>
     simp only [hg1,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,List.map_cons,List.map_nil,ak,qk,uk,jk]
   by_cases hg1 : 1 < Nat.gcd ak qk
   .
    obtain ⟨sf,hf1,hmf,hrf⟩:=bx (M:=M)
     (addr:=aa (aw (ad 14) (a0 ar)) (aw (ad 2) (a0 ah)))
     (val:=a0 ay) (st:=se) Z Z (by rw [fH R_ZERO Z,hz_s])
     (by simp [fH ar Z,hS_s,fH ah Z,gz];repeat' apply And.intro <;> omega)
     (by simp [xG];omega)
    obtain ⟨sg,hg1',hmg,hrg⟩:=bx (M:=M)
     (addr:=aa (aa (aw (ad 14) (a0 ar)) (aw (ad 2) (a0 ah))) (ad 1))
     (val:=a0 bp) (st:=sf) Z Z (by rw [hrf R_ZERO Z,fH R_ZERO Z,hz_s])
     (by simp [hrf ar Z,fH ar Z,hS_s,hrf ah Z,fH ah Z,gz];repeat' apply And.intro <;> omega)
     (by simp [hrf bp Z,nV];omega)
    have hinc:=Eval.binop (M:=M) .add ah ah R_ONE sg
    set sh : State:={ sg with reg:=update sg.reg ah (wordOp M .add (sg.reg ah) (sg.reg R_ONE)) }
    have hf : ∀ r < 53,sg.reg r=s.reg r:=fun r hr => by
     rw [hrg r (by omega),hrf r (by omega),fH r hr]
    have m3 : ∀ r < 53,r≠ah->sh.reg r=s.reg r:=fun r hr hne => by
     dsimp only [sh];rw [uN hne,hf r hr]
    have wj : sh.reg ah=(pref k).length+1:=by
     simp only [sh,uS,wordOp,hf ah Z,gz,
      hf R_ONE Z,fE,mLt (by omega : (pref k).length+1 < M)]
    have kr : ∀ x,sh.mem x=if x=14*S+2*(pref k).length+1 then Nat.gcd ak qk
      else if x=14*S+2*(pref k).length then jk else s.mem x:=fun x => by
     dsimp only [sh]
     rw [hmg];simp only [eAdd_eval,eMul_eval,eReg_eval,eLit_eval,
      hrf ar Z,fH ar Z,hS_s,
      hrf ah Z,fH ah Z,gz,hrf bp Z,nV]
     by_cases h1 : x=14*S+2*(pref k).length+1
     . subst h1;simp
     .
      rw [uN h1,if_neg h1,hmf]
      simp only [eAdd_eval,eMul_eval,eReg_eval,eLit_eval,
        fH ar Z,hS_s,fH ah Z,gz,xG,hme,hmd,hmc,hmb,hma]
      by_cases h2 : x=14*S+2*(pref k).length
      . subst h2;simp
      . rw [uN h2,if_neg h2]
    have fI : (pref (k+1)).length=(pref k).length+1:=by rw [fD,if_pos hg1,List.length_append];simp
    refine ⟨sh,_,Eval.seq ha1 (Eval.seq hb1 (Eval.seq hc1 (Eval.seq hd1 (Eval.seq he1
     (Eval.ifLT_true (by rw [fH R_ONE Z,fE,nV];exact hg1)
      (Eval.seq hf1 (Eval.seq hg1' hinc))))))),
     by dsimp [Expr.cost,aa,aw,b8,a0,ad];omega,
     by rw [m3 a8 Z Z,hk],
     by rw [m3 au Z Z],
     by rw [m3 R_ONE Z Z,fE],
     fun r hr => by
      dsimp only;rw [uN (by dsimp only [a8];omega),m3 r (by omega) (by dsimp only [ah];omega),hreg r hr],
     by dsimp only;rw [uN Z,wj,fI],
     fun x hx => by
      dsimp only
      rw [kr x,if_neg (by rw [fI] at hx;omega),if_neg (by rw [fI] at hx;omega)]
      exact fC x (by rw [fI] at hx;omega),
     by
       rw [fD,if_pos hg1]
       refine cU (fun i hi => ?_) (fun i hi => ?_)
       .
         dsimp only
         rw [kr _,if_neg (by omega),if_neg (by omega),kr _,if_neg (by omega),if_neg (by omega)]
         exact gN i hi
       .
         have hi0 : i=0:=by simp at hi;omega
         subst hi0;dsimp only
         rw [kr _,if_neg (by omega),if_pos (by omega),kr _,if_pos (by omega)];simp⟩
   .
    have fV : (pref (k+1)).length=(pref k).length:=by rw [fD,if_neg hg1,List.append_nil]
    refine ⟨se,_,Eval.seq ha1 (Eval.seq hb1 (Eval.seq hc1 (Eval.seq hd1 (Eval.seq he1
     (Eval.ifLT_false (by rw [fH R_ONE Z,fE,nV];exact hg1) (Eval.nop se)))))),
     by dsimp [Expr.cost,aa,aw,b8,a0,ad];omega,
     by rw [fH a8 Z,hk],
     by rw [fH au Z],
     by rw [fH R_ONE Z,fE],
     fun r hr => by dsimp only;rw [uN (by dsimp only [a8];omega),fH r (by omega),hreg r hr],
     by dsimp only;rw [uN Z,fH ah Z,gz,fV],
     fun x hx => by dsimp only;rw [hme,hmd,hmc,hmb,hma];exact fC x (by rw [fV] at hx;exact hx),
     by rw [fD,if_neg hg1,List.append_nil];dsimp only;rw [hme,hmd,hmc,hmb,hma];exact gN⟩)
  (lo:=0) (hi:=act0.length) (st:=s2) (Nat.zero_le _) (by omega) hi2
  (by rw [hr02 au Z,hact]) (by rw [hr02 R_ONE Z,hstd.one])
  ⟨hr02,by simp [pref,tU],fun x _ => by rw [hm2],fun i hi => by simp [pref] at hi⟩
 obtain ⟨s3,t3,he3,ht3,_,_,_,hr03,uM,hm3,nN⟩:=gu
 have fU : pref act0.length=an A Q:=by
  dsimp only [pref];rw [List.take_length];exact bw rF
 have ht3' : t3 ≤ 2+act0.length*((10*((2*B).log2+1)+88)+3):=by
  simp only [Finset.sum_const,Nat.card_Ico,Nat.sub_zero,smul_eq_mul] at ht3;exact ht3
 exact ⟨s3,t3,he3,ht3',hr03.mono Z,by rwa [fU] at uM,
  by rwa [fU] at hm3,by rwa [fU] at nN⟩
lemma cE {a b : ℕ} (h : a ≤ b) : a6 a ≤ a6 b:=by
 unfold a6
 split_ifs with ha hb hb
 . exact le_refl 0
 . exact Nat.zero_le _
 . omega
 .
  have hlog : (a - 1).log2 ≤ (b - 1).log2:=by
   by_cases ha1 : a - 1=0
   . simp [ha1]
   . exact (Nat.le_log2 (by omega)).mpr (le_trans (Nat.log2_self_le ha1) (by omega))
  omega
def cs (A Q : List ℕ) (hA lvl u : ℕ) : List ℕ :=
 (List.range Q.length).filter fun j =>
  decide (1 < Q.getD j 0∧(lvl=hA∨1 < Nat.gcd (aY A lvl u) (Q.getD j 0)))
def bq (A Q : List ℕ) (hA lvl k : ℕ) : List (ℕ × ℕ) :=
 (List.range k).flatMap fun u => (cs A Q hA lvl u).map fun j => (u,j)
def fn (A Q : List ℕ) (hA lvl u : ℕ) : List (ℕ × ℕ) :=
 let grp:=cs A Q hA (lvl+1) u
 (grp.filter fun j => decide (1 < Nat.gcd (aY A lvl (2*u)) (Q.getD j 0))).map (fun j => (2*u,j)) ++
 (grp.filter fun j => decide (1 < Nat.gcd (aY A lvl (2*u+1)) (Q.getD j 0))).map (fun j => (2*u+1,j))
def bZ (A Q : List ℕ) (hA lvl k : ℕ) : List (ℕ × ℕ) :=
 (List.range k).flatMap (fn A Q hA lvl)
lemma ej (A Q : List ℕ) (hA lvl k : ℕ) :
  bq A Q hA lvl (k+1)=bq A Q hA lvl k ++ (cs A Q hA lvl k).map fun j => (k,j):=by
 unfold bq;rw [List.range_succ,List.flatMap_append];simp
lemma eS (A Q : List ℕ) (hA lvl k : ℕ) :
  bZ A Q hA lvl (k+1)=bZ A Q hA lvl k ++ fn A Q hA lvl k:=by
 unfold bZ;rw [List.range_succ,List.flatMap_append];simp
lemma cO {A Q : List ℕ} {hA lvl : ℕ} (hlvl : lvl < hA) :
  ap A Q hA lvl=bZ A Q hA lvl (2 ^ (hA - (lvl+1))) :=
 f3 hlvl
lemma eI (A Q : List ℕ) (hA lvl : ℕ) {k1 k2 : ℕ} (h : k1 ≤ k2) :
  (bq A Q hA lvl k1).length ≤ (bq A Q hA lvl k2).length:=by
 have hsp : List.range k2=List.range k1 ++ (List.range (k2 - k1)).map (fun i => k1+i):=by
  have : k2=k1+(k2 - k1):=by omega
  conv_lhs => rw [this,List.range_add]
 unfold bq;rw [hsp,List.flatMap_append,List.length_append];omega
lemma dN (A Q : List ℕ) (hA lvl : ℕ) {k1 k2 : ℕ} (h : k1 ≤ k2) :
  (bZ A Q hA lvl k1).length ≤ (bZ A Q hA lvl k2).length:=by
 have hsp : List.range k2=List.range k1 ++ (List.range (k2 - k1)).map (fun i => k1+i):=by
  have : k2=k1+(k2 - k1):=by omega
  conv_lhs => rw [this,List.range_add]
 unfold bZ;rw [hsp,List.flatMap_append,List.length_append];omega
lemma dy (A Q : List ℕ) (hA lvl N k t : ℕ) (hk : k < N)
  (ht : t < (cs A Q hA lvl k).length) :
  (bq A Q hA lvl N).getD ((bq A Q hA lvl k).length+t) (0,0) =
   (k,(cs A Q hA lvl k).getD t 0):=by
 have hsp : List.range N=List.range (k+1) ++ (List.range (N - (k+1))).map (fun i => k+1+i):=by
  have : N=(k+1)+(N - (k+1)):=by omega
  conv_lhs => rw [this,List.range_add]
 have heq : bq A Q hA lvl N=(bq A Q hA lvl k ++ (cs A Q hA lvl k).map fun j => (k,j)) ++
   ((List.range (N - (k+1))).map (fun i => k+1+i)).flatMap (fun u => (cs A Q hA lvl u).map fun j => (u,j)):=by
  unfold bq;rw [hsp,List.flatMap_append,List.range_succ,List.flatMap_append];simp
 rw [heq,List.getD_eq_getElem?_getD,
  List.getElem?_append_left (by rw [List.length_append,List.length_map];omega),
  List.getElem?_append_right (by omega)]
 simp only [Nat.add_sub_cancel_left,List.getElem?_map,List.getElem?_eq_getElem ht,Option.map_some,Option.getD_some,
  List.getD_eq_getElem?_getD]
lemma dV (A Q : List ℕ) (hA lvl N k idx : ℕ) (hk : k < N)
  (hlo : (bq A Q hA lvl (k+1)).length ≤ idx)
  (hhi : idx < (bq A Q hA lvl N).length) :
  k < ((bq A Q hA lvl N).getD idx (0,0)).1∧((bq A Q hA lvl N).getD idx (0,0)).1 < N:=by
 have hsp : List.range N=List.range (k+1) ++ (List.range (N - (k+1))).map (fun i => k+1+i):=by
  have : N=(k+1)+(N - (k+1)):=by omega
  conv_lhs => rw [this,List.range_add]
 set tail:=((List.range (N - (k+1))).map (fun i => k+1+i)).flatMap (fun u => (cs A Q hA lvl u).map fun j => (u,j))
 have heq : bq A Q hA lvl N=bq A Q hA lvl (k+1) ++ tail:=by
  unfold bq;rw [hsp,List.flatMap_append]
 have nq : idx - (bq A Q hA lvl (k+1)).length < tail.length:=by
  rw [heq,List.length_append] at hhi;omega
 have hmem : (bq A Q hA lvl N).getD idx (0,0) ∈ tail:=by
  rw [heq,List.getD_eq_getElem?_getD,List.getElem?_append_right hlo,List.getElem?_eq_getElem nq,Option.getD_some]
  exact List.getElem_mem nq
 simp only [tail,List.mem_flatMap,List.mem_map,List.mem_range] at hmem
 rcases hmem with ⟨u,⟨i,hi,rfl⟩,j,_,hpair⟩
 rw [← hpair];dsimp only;omega
lemma dW {A Q : List ℕ} {hA lvl u j : ℕ} (hj : j ∈ cs A Q hA lvl u) :
  j < Q.length∧1 < Q.getD j 0:=by
 simp only [cs,List.mem_filter,List.mem_range,decide_eq_true_eq] at hj
 exact ⟨hj.1,hj.2.1⟩
lemma eU (A Q : List ℕ) (hA lvl N : ℕ) :
  ∑ u ∈ Finset.range N,(cs A Q hA lvl u).length=(bq A Q hA lvl N).length:=by
 induction N with
 | zero => simp [bq]
 | succ N ih =>
   rw [Finset.sum_range_succ,ih,ej,List.length_append,List.length_map]
def cr (engC fA step B g : ℕ) : ℕ :=
 if g=0 then 0
 else (18*engC+600)*(fA+1)*(fA+4)*5 ^ pow3CeilExp (2 ^ a6 g) +
  (12*engC+400)*5 ^ pow3CeilExp step +
  g*(20*((2*B).log2+1)+340)
lemma fc {A Q : List ℕ} {engC hA lvl fA B actCap : ℕ}
  (hlvl : lvl < hA) (hcap : (ap A Q hA (lvl+1)).length ≤ actCap) :
  let N:=2 ^ (hA - (lvl+1))
  let step:=2 ^ lvl
  let p2A:=2 ^ hA
  ∑ u ∈ Finset.Ico 0 N,cr engC fA step B ((cs A Q hA (lvl+1) u).length) ≤
   (18*engC+600)*(fA+1)*(fA+4)*5 ^ pow3CeilExp (6*actCap) +
   (36*engC+1200)*5 ^ pow3CeilExp p2A +
   actCap*(20*((2*B).log2+1)+340):=by
 set N:=2 ^ (hA - (lvl+1))
 set step:=2 ^ lvl
 set p2A:=2 ^ hA
 set f:=fun u => (cs A Q hA (lvl+1) u).length
 set Sne:=(Finset.range N).filter (fun u => f u≠0)
 have hIco : Finset.Ico 0 N=Finset.range N:=by ext x;simp
 dsimp only
 rw [hIco]
 have wQ : ∑ u ∈ Finset.range N,cr engC fA step B (f u) =
   ∑ u ∈ Sne,((18*engC+600)*(fA+1)*(fA+4)*5 ^ pow3CeilExp (2 ^ a6 (f u)) +
    (12*engC+400)*5 ^ pow3CeilExp step+f u*(20*((2*B).log2+1)+340)):=by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun u => f u≠0)]
  have a09 : ∑ u ∈ (Finset.range N).filter (fun u => ¬ f u≠0),cr engC fA step B (f u)=0:=by
   apply Finset.sum_eq_zero;intro u hu
   have hfu : f u=0:=by simp at hu;exact hu.2
   simp [cr,hfu]
  rw [a09,Nat.add_zero]
  apply Finset.sum_congr rfl;intro u hu
  have hfu : f u≠0:=(Finset.mem_filter.mp hu).2
  simp [cr,hfu]
 rw [wQ,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
 have vC : ∑ u ∈ Sne,f u ≤ actCap:=by
  calc ∑ u ∈ Sne,f u ≤ ∑ u ∈ Finset.range N,f u :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
   _ = (bq A Q hA (lvl+1) N).length:=eU A Q hA (lvl+1) N
   _ = (ap A Q hA (lvl+1)).length:=rfl
   _ ≤ actCap:=hcap
 have qO : ∑ u ∈ Sne,5 ^ pow3CeilExp (2 ^ a6 (f u)) ≤ 5 ^ pow3CeilExp (6*actCap):=by
  have wD : ∑ u ∈ Sne,max (2 ^ a6 (f u)) 1 ≤ 2*actCap:=by
   calc ∑ u ∈ Sne,max (2 ^ a6 (f u)) 1
     ≤ ∑ u ∈ Sne,2*f u:=by
         apply Finset.sum_le_sum;intro u hu
         have hfu : 1 ≤ f u:=Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hu).2
         have hlt : 2 ^ a6 (f u) < 2*f u:=cb (f u) hfu
         exact max_le (le_of_lt hlt) (by omega)
    _ = 2*∑ u ∈ Sne,f u:=(Finset.mul_sum _ _ _).symm
    _ ≤ 2*actCap:=mL 2 vC
  simpa [show 3*(2*actCap)=6*actCap by ring] using
   ec Sne (fun u => 2 ^ a6 (f u)) (2*actCap) wD
 have z0 : ∑ u ∈ Sne,(12*engC+400)*5 ^ pow3CeilExp step ≤
   (36*engC+1200)*5 ^ pow3CeilExp p2A:=by
  rw [Finset.sum_const,smul_eq_mul]
  have a0u : Sne.card ≤ N:=le_trans (Finset.card_filter_le _ _) (by simp)
  have gh : 1 ≤ step:=oP lvl 2 Z
  have a0I : N ≤ p2A / step:=by
   have h1 : N*step ≤ p2A:=by
    dsimp only [N,step,p2A]
    rw [← pow_add]
    exact pR Z (by omega)
   exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
  have h5 : N*5 ^ pow3CeilExp step ≤ 3*5 ^ pow3CeilExp p2A :=
   le_trans (mR _ a0I) (bF p2A step gh)
  calc Sne.card*((12*engC+400)*5 ^ pow3CeilExp step)
    ≤ N*((12*engC+400)*5 ^ pow3CeilExp step):=mR _ a0u
   _ = (12*engC+400)*(N*5 ^ pow3CeilExp step):=by ring
   _ ≤ (12*engC+400)*(3*5 ^ pow3CeilExp p2A):=mL _ h5
   _ = (36*engC+1200)*5 ^ pow3CeilExp p2A:=by ring
 have yY : ∑ u ∈ Sne,f u*(20*((2*B).log2+1)+340) ≤
   actCap*(20*((2*B).log2+1)+340):=by
  rw [← Finset.sum_mul];exact mR _ vC
 have qO' : (18*engC+600)*(fA+1)*(fA+4) *
   ∑ u ∈ Sne,5 ^ pow3CeilExp (2 ^ a6 (f u)) ≤
   (18*engC+600)*(fA+1)*(fA+4)*5 ^ pow3CeilExp (6*actCap) :=
  mL _ qO
 exact Nat.add_le_add (Nat.add_le_add qO' z0) yY
lemma eY (f : ℕ->ℕ) {k N : ℕ} (h : k < N) :
  ∑ u ∈ Finset.Ico k N,f u=f k+∑ u ∈ Finset.Ico (k+1) N,f u:=by
 have hset : Finset.Ico k N=insert k (Finset.Ico (k+1) N):=by
  ext x;simp only [Finset.mem_Ico,Finset.mem_insert];omega
 rw [hset,Finset.sum_insert (by simp)]
lemma f7 (engC gcnt hu fA B p5u p5s : ℕ) (hg : 1 ≤ gcnt) (hhu : hu ≤ fA) :
  (45*gcnt+35)+(12+((6*engC+150)*(hu+1)*p5u +
   (22+((6*engC+200)*((hu+1)*(hu+4)*p5u+p5s) +
   ((gcnt*(10*((2*B).log2+1)+75)+10) +
   (22+((6*engC+200)*((hu+1)*(hu+4)*p5u+p5s) +
   ((gcnt*(10*((2*B).log2+1)+75)+10)+1))))))))+2 ≤
  (18*engC+600)*(fA+1)*(fA+4)*p5u +
  (12*engC+400)*p5s+gcnt*(20*((2*B).log2+1)+340):=by
 have hm1 : hu+1 ≤ (fA+1)*(fA+4):=by nlinarith
 have hm2 : (hu+1)*(hu+4) ≤ (fA+1)*(fA+4):=mM (by omega) (by omega)
 have hp1 : (6*engC+150)*(hu+1)*p5u ≤ (6*engC+150)*((fA+1)*(fA+4))*p5u :=
  mR _ (mL _ hm1)
 have hp2 : (6*engC+200)*((hu+1)*(hu+4)*p5u) ≤
   (6*engC+200)*((fA+1)*(fA+4))*p5u:=by
  rw [mul_assoc (6*engC+200) ((fA+1)*(fA+4))]
  exact mL _ (mR _ hm2)
 have hcomb1 : (6*engC+150)*((fA+1)*(fA+4))*p5u +
   2*((6*engC+200)*((fA+1)*(fA+4))*p5u) ≤
   (18*engC+600)*(fA+1)*(fA+4)*p5u:=by
  have : (6*engC+150+2*(6*engC+200))*((fA+1)*(fA+4)*p5u) ≤
    (18*engC+600)*((fA+1)*(fA+4)*p5u) :=
   mR _ (by omega)
  linarith
 have x3 : (6*engC+200)*((hu+1)*(hu+4)*p5u+p5s) =
   (6*engC+200)*((hu+1)*(hu+4)*p5u)+(6*engC+200)*p5s:=Nat.mul_add _ _ _
 have hlin : 60*gcnt+2*(gcnt*(10*((2*B).log2+1)+75))+120 ≤
   gcnt*(20*((2*B).log2+1)+340):=by nlinarith
 rw [x3];linarith
def da : EStmt :=
 bA [
  .basic dM,
  .whileLT R_ZERO bj (bA [
   .basic (ag [
    ab bj (ff (a0 bj) (ad 1)),
    ab bn (f1 (a0 bn) (ad 2)),
    aC ah 0,
    aC ba 0
   ]),
   .whileLT ba au (bA [
    .basic bT,
    .basic (ag [
     ab aV (aw (ad 12) (a0 ar)),
     ab a8 (aw (ad 11) (a0 ar)),
     ab am (a0 aD)
    ]),
    cv,
    .basic (ag [
     ab bW (aw (ad 13) (a0 ar)),
     ab a8 (aa (aa (a0 bK) (aw (a0 bj) (a0 bb)))
      (aw (aw (ad 2) (a0 cg)) (a0 bn))),
     ab am (a0 bn)
    ]),
    ce,
    .basic (bM 0),
    .basic (ag [
     ab a8 (aa (aa (a0 bK) (aw (a0 bj) (a0 bb)))
      (aw (aa (aw (ad 2) (a0 cg)) (ad 1)) (a0 bn))),
     ab am (a0 bn)
    ]),
    ce,
    .basic (bM 1),
    .basic (bN ba ba aD)
   ]),
   .basic (ag [
    ab a8 (a0 aq),
    ab aq (a0 aM),
    ab aM (a0 a8),
    ab au (a0 ah)
   ])
  ]),
  .basic dt
 ]
set_option maxHeartbeats 1600000 in
lemma du {eng : BigIntEngine} {prog : List Instr}
  {M B S ptA hA qPtr actCap base : ℕ} {A Q : List ℕ} {st : State}
  (hB : 32 ≤ B) (hM4 : B ^ 4+1000 < M) (hstd : StdRegs B st)
  (hS : st.reg ar=S) (hsb : st.reg az=S)
  (hpt : st.reg bK=ptA) (hh : st.reg bn=hA) (hp2 : st.reg bb=2 ^ hA)
  (hqp : st.reg bt=qPtr) (hql : st.reg au=Q.length)
  (rF : A.length ≤ 2 ^ hA) (gX : ∀ a ∈ A,a < B) (jJ : ∀ q ∈ Q,q < B)
  (hPT : bC B st.mem ptA A hA)
  (jU : aX st.mem qPtr Q)
  (fT : ∀ lvl ≤ hA,(ap A Q hA lvl).length ≤ actCap)
  (hpt_lo : 2*S ≤ ptA) (hpt_hi : ptA+(hA+1)*2 ^ hA ≤ 9*S)
  (a0C : qPtr+Q.length ≤ 9*S) (hq_disj_sb : qPtr+Q.length ≤ S∨2*S ≤ qPtr)
  (hM_S : 20*S+100 < M)
  (hQ_S : 2*Q.length+10 < S)
  (nY : 4*actCap+10 < S)
  (hMini_tree_S : (a6 (actCap+1)+1)*2 ^ a6 (actCap+1)+10 < S)
  (qL : 160*3 ^ pow3CeilExp (2 ^ a6 (actCap+1))+220 < S) :
  let fA:=a6 (actCap+1)
  af eng prog M base da st
   ((36*eng.C+1200)*(hA+1) *
     ((fA+1)*(fA+4)*5 ^ pow3CeilExp (6*actCap)+5 ^ pow3CeilExp (2 ^ hA)) +
    (hA+1)*(actCap+Q.length+1)*(20*((2*B).log2+1)+400)) fun st' =>
   a5 28 st st' ∧
   st'.reg ah=(an A Q).length ∧
   (∀ x,(x < S∨2*S ≤ x)->(x < 9*S∨15*S ≤ x)->st'.mem x=st.mem x) ∧
   bG st'.mem (14*S) (an A Q):=by
 set p2A:=2 ^ hA
 set fA:=a6 (actCap+1)
 set p2MiniMax:=2 ^ fA
 have hp2A_le : p2A ≤ 7*S:=by
  have h1 : 1*p2A ≤ (hA+1)*p2A:=mR p2A (by omega)
  omega
 have hhA_le_p2 : hA ≤ p2A:=by have:=be hA;omega
 have jd : 2*B+10 < M:=by
  have h1 : B ≤ B ^ 4:=le_trans (by simp) (pR (by omega : 1 ≤ B) (Z : 1 ≤ 4))
  have h2 : 2*B ≤ B ^ 4:=by
   have : B ^ 4=B*B ^ 3:=by ring
   have : 2 ≤ B ^ 3:=by
     calc 2 ≤ B:=by omega
      _ = B ^ 1:=by simp
      _ ≤ B ^ 3:=pR (by omega) Z
   nlinarith
  omega
 have hlvlWork_bound : ∃ L : ℕ,L =
   (18*eng.C+600)*(fA+1)*(fA+4)*5 ^ pow3CeilExp (6*actCap) +
   (36*eng.C+1200)*5 ^ pow3CeilExp p2A +
   actCap*(20*((2*B).log2+1)+340)+40:=⟨_,rfl⟩
 set lvlW:=(18*eng.C+600)*(fA+1)*(fA+4)*5 ^ pow3CeilExp (6*actCap) +
  (36*eng.C+1200)*5 ^ pow3CeilExp p2A +
  actCap*(20*((2*B).log2+1)+340)+40
 have htot : (32*Q.length+30)+((hA*lvlW+2) +
   ((ap A Q hA 0).length*(10*((2*B).log2+1)+95)+10)) ≤
   (36*eng.C+1200)*(hA+1) *
     ((fA+1)*(fA+4)*5 ^ pow3CeilExp (6*actCap)+5 ^ pow3CeilExp p2A) +
   (hA+1)*(actCap+Q.length+1)*(20*((2*B).log2+1)+400):=by
  have su : (ap A Q hA 0).length ≤ actCap:=fT 0 (Nat.zero_le _)
  set G:=20*((2*B).log2+1)+400
  have hl1 : lvlW ≤ (36*eng.C+1200)*((fA+1)*(fA+4)*5 ^ pow3CeilExp (6*actCap) +
     5 ^ pow3CeilExp p2A)+(actCap+Q.length+1)*G:=by
   have ha1 : (18*eng.C+600)*(fA+1)*(fA+4)*5 ^ pow3CeilExp (6*actCap) ≤
      (36*eng.C+1200)*((fA+1)*(fA+4)*5 ^ pow3CeilExp (6*actCap)):=by
     rw [mul_assoc (18*eng.C+600),mul_assoc (18*eng.C+600)]
     exact mR _ (by omega)
   have ha2 : actCap*(20*((2*B).log2+1)+340)+40 ≤ (actCap+Q.length+1)*G:=by
     have h1 : actCap*(20*((2*B).log2+1)+340) ≤ actCap*G:=mL _ (by dsimp only [G];omega)
     have h3 : 40 ≤ 1*G:=by dsimp only [G];omega
     calc actCap*(20*((2*B).log2+1)+340)+40
       ≤ actCap*G+1*G:=Nat.add_le_add h1 h3
      _ = (actCap+1)*G:=(add_mul actCap 1 G).symm
      _ ≤ (actCap+Q.length+1)*G:=mR G (by omega)
   rw [mul_add];dsimp only [lvlW];omega
  have hl2 : (32*Q.length+30)+2+((ap A Q hA 0).length*(10*((2*B).log2+1)+95)+10) ≤
     (actCap+Q.length+1)*G:=by
   have h1 : (ap A Q hA 0).length*(10*((2*B).log2+1)+95) ≤ actCap*G :=
     mM su (by dsimp only [G];omega)
   have h2 : 32*Q.length ≤ Q.length*G:=by
     have : 32 ≤ G:=by dsimp only [G];omega
     calc 32*Q.length=Q.length*32:=by ring
      _ ≤ Q.length*G:=mL _ this
   have h3 : 42 ≤ 1*G:=by dsimp only [G];omega
   have h4 : (actCap+Q.length+1)*G=actCap*G+Q.length*G+1*G:=by ring
   omega
  have hmul : hA*lvlW ≤ hA*((36*eng.C+1200) *
     ((fA+1)*(fA+4)*5 ^ pow3CeilExp (6*actCap)+5 ^ pow3CeilExp p2A)) +
     hA*((actCap+Q.length+1)*G):=by
   calc hA*lvlW ≤ hA*((36*eng.C+1200) *
       ((fA+1)*(fA+4)*5 ^ pow3CeilExp (6*actCap)+5 ^ pow3CeilExp p2A) +
       (actCap+Q.length+1)*G):=mL hA hl1
     _ = _:=Nat.mul_add _ _ _
  have wT : (36*eng.C+1200)*(hA+1) *
     ((fA+1)*(fA+4)*5 ^ pow3CeilExp (6*actCap)+5 ^ pow3CeilExp p2A) =
     hA*((36*eng.C+1200) *
      ((fA+1)*(fA+4)*5 ^ pow3CeilExp (6*actCap)+5 ^ pow3CeilExp p2A)) +
     (36*eng.C+1200) *
      ((fA+1)*(fA+4)*5 ^ pow3CeilExp (6*actCap)+5 ^ pow3CeilExp p2A):=by ring
  have wI : (hA+1)*(actCap+Q.length+1)*G =
     hA*((actCap+Q.length+1)*G)+(actCap+Q.length+1)*G:=by ring
  change _ ≤ _+(hA+1)*(actCap+Q.length+1)*G
  rw [wT,wI]
  omega
 dsimp only [da,bA]
 refine af.weaken ?_ htot (fun _ h' => h')
 refine af.seq (af.ofBasic (eA (M:=M) (B:=B) (S:=S) (ptA:=ptA) (hA:=hA) (qPtr:=qPtr)
  (A:=A) (Q:=Q) hstd hS hpt hh hp2 hqp hql jU jJ (Or.inl a0C) (by omega) hM_S hQ_S (by omega) (by omega))) ?_
 intro s1 ⟨hr01,hh1,zV,hqp1,uC,hqc1,hqn1,a0k,hm01,wP⟩
 have tK : ∀ x,(x < S∨2*S ≤ x)->(x < 9*S∨15*S ≤ x)->s1.mem x=st.mem x:=fun x _ h9 =>
  hm01 x (by rcases h9 with h' | h' <;> omega)
 have jL : ∀ (b_out lvl qCur qNxt : ℕ) (s : State),
   lvl ≤ hA →
   ((qCur=9*S∧qNxt=10*S)∨(qCur=10*S∧qNxt=9*S)) →
   a5 29 st s →
   s.reg bn=2 ^ lvl->s.reg bb=p2A->s.reg bt=qPtr →
   s.reg bj=lvl->s.reg aq=qCur->s.reg aM=qNxt →
   s.reg au=(ap A Q hA lvl).length →
   (∀ x,(x < S∨2*S ≤ x)->(x < 9*S∨15*S ≤ x)->s.mem x=st.mem x) →
   bG s.mem qCur (ap A Q hA lvl) →
   af eng prog M b_out (.whileLT R_ZERO bj (bA [
     .basic (ag [
      ab bj (ff (a0 bj) (ad 1)),
      ab bn (f1 (a0 bn) (ad 2)),
      aC ah 0,
      aC ba 0
     ]),
     .whileLT ba au (bA [
      .basic bT,
      .basic (ag [
       ab aV (aw (ad 12) (a0 ar)),
       ab a8 (aw (ad 11) (a0 ar)),
       ab am (a0 aD)
      ]),
      cv,
      .basic (ag [
       ab bW (aw (ad 13) (a0 ar)),
       ab a8 (aa (aa (a0 bK) (aw (a0 bj) (a0 bb)))
        (aw (aw (ad 2) (a0 cg)) (a0 bn))),
       ab am (a0 bn)
      ]),
      ce,
      .basic (bM 0),
      .basic (ag [
       ab a8 (aa (aa (a0 bK) (aw (a0 bj) (a0 bb)))
        (aw (aa (aw (ad 2) (a0 cg)) (ad 1)) (a0 bn))),
       ab am (a0 bn)
      ]),
      ce,
      .basic (bM 1),
      .basic (bN ba ba aD)
     ]),
     .basic (ag [
      ab a8 (a0 aq),
      ab aq (a0 aM),
      ab aM (a0 a8),
      ab au (a0 ah)
     ])
   ])) s (lvl*lvlW+2) fun st' =>
     ∃ qF,(qF=9*S∨qF=10*S) ∧
     a5 29 st st'∧st'.reg bt=qPtr∧st'.reg aq=qF ∧
     st'.reg au=(ap A Q hA 0).length ∧
     (∀ x,(x < S∨2*S ≤ x)->(x < 9*S∨15*S ≤ x)->st'.mem x=st.mem x) ∧
     bG st'.mem qF (ap A Q hA 0):=by
  intro b_out lvl
  induction lvl with
  | zero =>
     intro qCur qNxt s _ hqPair hr0 _ _ gR fX fR _ gO fC gN
     simp only [zero_mul,Nat.zero_add]
     refine af.whileLT_done (by rw [hr0 R_ZERO Z,hstd.z,fX])
      ⟨qCur,hqPair.elim (fun h' => Or.inl h'.1) (fun h' => Or.inr h'.1),hr0,gR,fR,gO,fC,gN⟩
  | succ lvl ih_out =>
     intro qCur qNxt s w5 hqPair hr0 hh_s rt gR fX fR kp gO fC gN
     have hstd_s:=hr0.std Z hstd
     set step:=2 ^ lvl
     set N:=2 ^ (hA - (lvl+1))
     set act:=ap A Q hA (lvl+1)
     have gh : 1 ≤ step:=oP lvl 2 Z
     have hstep_le_p2A : step ≤ p2A:=pR Z (by omega)
     have fP : 2 ^ (lvl+1)=2*step:=by dsimp only [step];rw [pow_succ']
     have pw : act.length ≤ actCap:=fT (lvl+1) w5
     have hnxt_le_cap : (ap A Q hA lvl).length ≤ actCap:=fT lvl (by omega)
     have hqCur_range : 9*S ≤ qCur∧qCur+S ≤ 11*S:=by rcases hqPair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
     have hqNxt_range : 9*S ≤ qNxt∧qNxt+S ≤ 11*S:=by rcases hqPair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
     have hq_disj : qCur+S ≤ qNxt∨qNxt+S ≤ qCur:=by rcases hqPair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
     have hsum_gw : ∑ u ∈ Finset.Ico 0 N,cr eng.C fA step B ((cs A Q hA (lvl+1) u).length) ≤
       (18*eng.C+600)*(fA+1)*(fA+4)*5 ^ pow3CeilExp (6*actCap) +
       (36*eng.C+1200)*5 ^ pow3CeilExp p2A +
       actCap*(20*((2*B).log2+1)+340) :=
      fc (A:=A) (Q:=Q) (engC:=eng.C) (hA:=hA) (lvl:=lvl)
       (fA:=fA) (B:=B) (actCap:=actCap) (by omega) pw
     have r1 : (12+((∑ u ∈ Finset.Ico 0 N,cr eng.C fA step B ((cs A Q hA (lvl+1) u).length)+2)+12))+2 +
       (lvl*lvlW+2) ≤ (lvl+1)*lvlW+2:=by
      have h1 : (lvl+1)*lvlW=lvlW+lvl*lvlW:=by ring
      rw [h1];dsimp only [lvlW];omega
     refine af.weaken (T:=(12+((∑ u ∈ Finset.Ico 0 N,cr eng.C fA step B ((cs A Q hA (lvl+1) u).length)+2)+12))+2 +
       (lvl*lvlW+2)) ?_ r1 (fun _ h' => h')
     refine af.whileLT_step
      (P:=fun si2 =>
       a5 29 st si2∧si2.reg bn=step∧si2.reg bb=p2A∧si2.reg bt=qPtr ∧
       si2.reg bj=lvl∧si2.reg aq=qNxt∧si2.reg aM=qCur ∧
       si2.reg au=(ap A Q hA lvl).length ∧
       (∀ x,(x < S∨2*S ≤ x)->(x < 9*S∨15*S ≤ x)->si2.mem x=st.mem x) ∧
       bG si2.mem qNxt (ap A Q hA lvl))
      (by rw [hstd_s.z,fX];omega) ?_ ?_
     .
      dsimp only [bA]
      have un : ac M (ag [
        ab bj (ff (a0 bj) (ad 1)),
        ab bn (f1 (a0 bn) (ad 2)),
        aC ah 0,
        aC ba 0
       ]) s 12 fun s0 =>
        s0.mem=s.mem∧a5 29 st s0 ∧
        s0.reg bn=step∧s0.reg bb=p2A∧s0.reg bt=qPtr∧s0.reg bj=lvl ∧
        s0.reg aq=qCur∧s0.reg aM=qNxt∧s0.reg au=act.length ∧
        s0.reg ah=0∧s0.reg ba=0:=by
       dsimp only [ag]
       refine ac.weaken (T:=4+(4+(1+1))) ?_ (by omega) (fun _ h' => h')
       refine ac.seq (a9 (M:=M) (dst:=bj) (v:=lvl) Z Z hstd_s.z
        (by simp [fX];omega) (by simp [fX]) (by omega)) ?_
       intro p1 ⟨hmp1,xW,hrp1⟩
       have hr0p1 : a5 29 st p1:=hr0.trans (fun r hr => hrp1 r (by omega) (by dsimp only [bj];omega))
       have hhp1 : p1.reg bn=2*step:=by rw [hrp1 bn Z Z,hh_s,fP]
       refine ac.seq (a9 (M:=M) (dst:=bn) (v:=step) Z Z
        (by rw [hr0p1 R_ZERO Z,hstd.z])
        (by simp [hhp1];omega) (by simp [hhp1]) (by omega)) ?_
       intro p2 ⟨hmp2,hhp2,hrp2⟩
       have hr0p2 : a5 29 st p2:=hr0p1.trans (fun r hr => hrp2 r (by omega) (by dsimp only [bn];omega))
       have kc : ∀ r < 36,r≠bj->r≠bn->p2.reg r=s.reg r:=fun r hr h1 h2 => by
        rw [hrp2 r (by omega) h2,hrp1 r (by omega) h1]
       have hc3 : ac M (aC ah 0) p2 1 fun p3 =>
         p3.mem=s.mem∧a5 29 st p3∧p3.reg bn=step∧p3.reg bb=p2A∧p3.reg bt=qPtr ∧
         p3.reg bj=lvl∧p3.reg aq=qCur∧p3.reg aM=qNxt∧p3.reg au=act.length ∧
         p3.reg ah=0 :=
        ⟨{ p2 with reg:=update p2.reg ah (0 % M) },1,Eval.const ah 0 p2,le_refl _,
         by rw [hmp2,hmp1],
         fun r hr => by simp [uN (show r≠ah by dsimp only [ah];omega),hr0p2 r hr],
         by simp [hhp2],by simp [kc bb Z Z Z,rt],
         by simp [kc bt Z Z Z,gR],
         by simp [hrp2 bj Z Z,xW],
         by simp [kc aq Z Z Z,fR],
         by simp [kc aM Z Z Z,kp],
         by simp [kc au Z Z Z,gO],
         by simp [mLt (by omega : 0 < M)]⟩
       refine ac.seq hc3 ?_
       intro p3 ⟨hmp3,a0r,hhp3,a1L,a19,y9,a1O,a17,y7,zw⟩
       exact ⟨{ p3 with reg:=update p3.reg ba (0 % M) },1,Eval.const ba 0 p3,le_refl _,hmp3,
        fun r hr => by simp [uN (show r≠ba by dsimp only [ba];omega),a0r r hr],
        by simp [hhp3],by simp [a1L],by simp [a19],by simp [y9],by simp [a1O],by simp [a17],
        by simp [y7],by simp [zw],by simp [mLt (by omega : 0 < M)]⟩
      refine af.seq (af.ofBasic un) ?_
      intro s0 ⟨hm0,hr0_0,hh0,xj,hqp0,xd,hqc0,hqn0,su,a1X,a2g⟩
      have gr : ∀ (b_in rem k : ℕ) (si : State),
        k+rem=N →
        a5 36 s0 si →
        si.reg ah=(bZ A Q hA lvl k).length →
        si.reg ba=(bq A Q hA (lvl+1) k).length →
        (∀ x,(x < S∨2*S ≤ x)->(x < 9*S∨15*S ≤ x)->si.mem x=st.mem x) →
        bG si.mem qCur act →
        bG si.mem qNxt (bZ A Q hA lvl k) →
        af eng prog M b_in (.whileLT ba au (bA [
         .basic bT,
         .basic (ag [
          ab aV (aw (ad 12) (a0 ar)),
          ab a8 (aw (ad 11) (a0 ar)),
          ab am (a0 aD)
         ]),
         cv,
         .basic (ag [
          ab bW (aw (ad 13) (a0 ar)),
          ab a8 (aa (aa (a0 bK) (aw (a0 bj) (a0 bb)))
           (aw (aw (ad 2) (a0 cg)) (a0 bn))),
          ab am (a0 bn)
         ]),
         ce,
         .basic (bM 0),
         .basic (ag [
          ab a8 (aa (aa (a0 bK) (aw (a0 bj) (a0 bb)))
           (aw (aa (aw (ad 2) (a0 cg)) (ad 1)) (a0 bn))),
          ab am (a0 bn)
         ]),
         ce,
         .basic (bM 1),
         .basic (bN ba ba aD)
        ])) si (∑ u ∈ Finset.Ico k N,cr eng.C fA step B ((cs A Q hA (lvl+1) u).length)+2) fun si' =>
         a5 36 s0 si' ∧
         si'.reg ah=(ap A Q hA lvl).length ∧
         (∀ x,(x < S∨2*S ≤ x)->(x < 9*S∨15*S ≤ x)->si'.mem x=st.mem x) ∧
         bG si'.mem qNxt (ap A Q hA lvl):=by
       intro b_in rem
       induction rem with
       | zero =>
         intro k si hk hreg_i nC jn hm_i _ nP
         have hkeq : k=N:=by omega
         subst hkeq
         have a1a : Finset.Ico N N=∅:=Finset.Ico_self N
         rw [a1a,Finset.sum_empty,Nat.zero_add]
         have wY : bq A Q hA (lvl+1) N=act:=rfl
         have kR : bZ A Q hA lvl N=ap A Q hA lvl:=(cO (by omega)).symm
         refine af.whileLT_done (by rw [jn,hreg_i au Z,su,wY])
          ⟨hreg_i,by rwa [kR] at nC,hm_i,by rwa [kR] at nP⟩
       | succ rem ih_in =>
         intro k si hk hreg_i nC jn hm_i pe nP
         have qs : ∑ u ∈ Finset.Ico k N,cr eng.C fA step B ((cs A Q hA (lvl+1) u).length) =
           cr eng.C fA step B ((cs A Q hA (lvl+1) k).length) +
           ∑ u ∈ Finset.Ico (k+1) N,cr eng.C fA step B ((cs A Q hA (lvl+1) u).length) :=
          eY (fun u => cr eng.C fA step B ((cs A Q hA (lvl+1) u).length)) (by omega)
         rw [qs]
         set js:=cs A Q hA (lvl+1) k
         set gcnt:=js.length
         by_cases hg0 : gcnt=0
         .
          have sB : cs A Q hA (lvl+1) k=[]:=List.eq_nil_of_length_eq_zero hg0
          have hgw0 : cr eng.C fA step B gcnt=0:=by simp [cr,hg0]
          rw [hgw0,Nat.zero_add]
          have sK : bq A Q hA (lvl+1) (k+1)=bq A Q hA (lvl+1) k:=by
           rw [ej,sB];simp
          have nj : bZ A Q hA lvl (k+1)=bZ A Q hA lvl k:=by
           rw [eS];unfold fn;rw [sB];simp
          exact ih_in (k+1) si (by omega) hreg_i (by rw [nj];exact nC)
           (by rw [sK];exact jn) hm_i pe (by rw [nj];exact nP)
         .
          have tZ : 1 ≤ gcnt:=by omega
          set pos:=(bq A Q hA (lvl+1) k).length
          set nxtOld:=(bZ A Q hA lvl k).length
          have jC : bq A Q hA (lvl+1) (k+1)=bq A Q hA (lvl+1) k ++ js.map (fun j => (k,j)) :=
           ej A Q hA (lvl+1) k
          have sX : pos+gcnt ≤ act.length:=by
           have h1:=eI A Q hA (lvl+1) (by omega : k+1 ≤ N)
           rw [jC,List.length_append,List.length_map] at h1
           exact h1
          have hnxt_le_cap_k : nxtOld ≤ actCap:=by
           have h1:=dN A Q hA lvl (by omega : k ≤ N)
           rw [← cO (by omega)] at h1;omega
          have hnxt_succ_le : (bZ A Q hA lvl (k+1)).length ≤ actCap:=by
           have h1:=dN A Q hA lvl (by omega : k+1 ≤ N)
           rw [← cO (by omega)] at h1;omega
          have hg_le_cap : gcnt ≤ actCap:=by omega
          have tX : a6 gcnt ≤ fA:=cE (by omega)
          set hu:=a6 gcnt
          set p2u:=2 ^ hu
          have rM : p2u ≤ p2MiniMax:=pR Z tX
          have kQ : (hu+1)*p2u+10 < S:=by
           have h1 : (hu+1)*p2u ≤ (fA+1)*p2MiniMax:=mM (by omega) rM
           omega
          have hhu_p2 : (hu+1)*2 ^ hu+10 < S:=kQ
          have mI : 160*3 ^ pow3CeilExp p2u+220 < S:=by
           have h1 : 3 ^ pow3CeilExp p2u ≤ 3 ^ pow3CeilExp p2MiniMax :=
            pR Z (b6 rM)
           exact lt_of_le_of_lt (aR (mL 160 h1) 220) qL
          have mg : 40*3 ^ pow3CeilExp p2u+220 < S :=
           lt_of_le_of_lt (aR (mR _ (Z : 40 ≤ 160)) 220) mI
          have gc : S+(160*3 ^ pow3CeilExp p2u+220) ≤ 2*S:=by
           calc S+(160*3 ^ pow3CeilExp p2u+220) ≤ S+S:=Nat.add_le_add_left (le_of_lt mI) S
            _ = 2*S:=(two_mul S).symm
          have gS : S+(40*3 ^ pow3CeilExp p2u+220) ≤ 2*S:=by
           calc S+(40*3 ^ pow3CeilExp p2u+220) ≤ S+S:=Nat.add_le_add_left (le_of_lt mg) S
            _ = 2*S:=(two_mul S).symm
          have hreg_st_i : a5 29 st si:=hr0_0.trans (a5.mono Z hreg_i)
          have hstd_i:=hreg_st_i.std Z hstd
          have hS_i : si.reg ar=S:=by rw [hreg_st_i ar Z,hS]
          have pG : si.reg az=S:=by rw [hreg_st_i az Z,hsb]
          have nh : si.reg bK=ptA:=by rw [hreg_st_i bK Z,hpt]
          have hh_i : si.reg bn=step:=by rw [hreg_i bn Z,hh0]
          have gx : si.reg bb=p2A:=by rw [hreg_i bb Z,xj]
          have a0M : si.reg bt=qPtr:=by rw [hreg_i bt Z,hqp0]
          have hJ : si.reg bj=lvl:=by rw [hreg_i bj Z,xd]
          have uI : si.reg aq=qCur:=by rw [hreg_i aq Z,hqc0]
          have xy : si.reg aM=qNxt:=by rw [hreg_i aM Z,hqn0]
          have v4 : si.reg au=act.length:=by rw [hreg_i au Z,su]
          have hQ_i : aX si.mem qPtr Q:=fun j hj => by
           rw [hm_i (qPtr+j) (hq_disj_sb.elim (fun h' => Or.inl (by omega)) (fun h' => Or.inr (by omega)))
            (Or.inl (by omega))]
           exact jU j hj
          have rZ : bC B si.mem ptA A hA:=fun l hl u hu' => by
           have hseg : ∀ j < 2 ^ l,si.mem (ptA+l*p2A+u*2 ^ l+j)=st.mem (ptA+l*p2A+u*2 ^ l+j):=by
            intro j hj
            have gj : u*2 ^ l+2 ^ l ≤ p2A:=by
             have hpow : 2 ^ (hA - l)*2 ^ l=p2A:=by dsimp only [p2A];rw [← pow_add,Nat.sub_add_cancel hl]
             calc u*2 ^ l+2 ^ l=(u+1)*2 ^ l:=by ring
              _ ≤ 2 ^ (hA - l)*2 ^ l:=mR _ (by omega)
              _ = p2A:=hpow
            have hlp : (l+1)*p2A ≤ (hA+1)*p2A:=mR p2A (by omega)
            have hlp' : l*p2A+p2A=(l+1)*p2A:=by ring
            exact hm_i _ (Or.inr (by omega)) (Or.inl (by omega))
           exact ⟨fun j hj => by rw [hseg j hj];exact (hPT l hl u hu').1 j hj,
            (aZ hseg).trans (hPT l hl u hu').2⟩
          have tn : ∀ t < gcnt,(act.getD (pos+t) (0,0)).1=k∧(act.getD (pos+t) (0,0)).2 < Q.length:=by
           intro t ht
           rw [show act=bq A Q hA (lvl+1) N from rfl,dy A Q hA (lvl+1) N k t (by omega) ht]
           dsimp only
           have hmem : js.getD t 0 ∈ js:=by
            rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ht,Option.getD_some];exact List.getElem_mem ht
           exact ⟨rfl,(dW hmem).1⟩
          have mW : ∀ t < gcnt,1 < Q.getD (js.getD t 0) 0∧Q.getD (js.getD t 0) 0 < B:=by
           intro t ht
           have hmem : js.getD t 0 ∈ js:=by
            rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ht,Option.getD_some];exact List.getElem_mem ht
           obtain ⟨gP,hq1⟩:=dW hmem
           have mZ : Q.getD (js.getD t 0) 0 ∈ Q:=by
            rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem gP,Option.getD_some];exact List.getElem_mem gP
           exact ⟨hq1,jJ _ mZ⟩
          have pJ : ∀ t < gcnt,js.getD t 0 < M:=fun t ht => by
           have hmem : js.getD t 0 ∈ js:=by
            rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ht,Option.getD_some];exact List.getElem_mem ht
           have:=(dW hmem).1;omega
          have nd : 2*k+1 < 2 ^ (hA - lvl):=by
           have : 2 ^ (hA - lvl)=2*N:=by dsimp only [N];rw [← pow_succ',show hA - (lvl+1)+1=hA - lvl by omega]
           omega
          have hk_2step_le : (2*k+2)*step ≤ p2A:=by
           have hpow : 2 ^ (hA - lvl)*step=p2A:=by dsimp only [step,p2A];rw [← pow_add,Nat.sub_add_cancel (by omega)]
           calc (2*k+2)*step ≤ 2 ^ (hA - lvl)*step:=mR _ (by omega)
            _ = p2A:=hpow
          have uH : (45*gcnt+35)+(12+((6*eng.C+150)*(hu+1)*5 ^ pow3CeilExp p2u +
            (22+((6*eng.C+200)*((hu+1)*(hu+4)*5 ^ pow3CeilExp p2u+5 ^ pow3CeilExp step) +
            ((gcnt*(10*((2*B).log2+1)+75)+10) +
            (22+((6*eng.C+200)*((hu+1)*(hu+4)*5 ^ pow3CeilExp p2u+5 ^ pow3CeilExp step) +
            ((gcnt*(10*((2*B).log2+1)+75)+10)+1))))))))+2 ≤
            cr eng.C fA step B gcnt:=by
           simp only [cr,hg0,↓reduceIte]
           exact f7 eng.C gcnt hu fA B (5 ^ pow3CeilExp p2u) (5 ^ pow3CeilExp step) tZ tX
          refine af.weaken (T:=((45*gcnt+35)+(12+((6*eng.C+150)*(hu+1)*5 ^ pow3CeilExp p2u +
            (22+((6*eng.C+200)*((hu+1)*(hu+4)*5 ^ pow3CeilExp p2u+5 ^ pow3CeilExp step) +
            ((gcnt*(10*((2*B).log2+1)+75)+10) +
            (22+((6*eng.C+200)*((hu+1)*(hu+4)*5 ^ pow3CeilExp p2u+5 ^ pow3CeilExp step) +
            ((gcnt*(10*((2*B).log2+1)+75)+10)+1)))))))))+2 +
            (∑ u ∈ Finset.Ico (k+1) N,cr eng.C fA step B ((cs A Q hA (lvl+1) u).length)+2))
           ?_ (by rw [Nat.add_assoc (cr eng.C fA step B gcnt)];exact aR uH _) (fun _ h' => h')
          refine af.whileLT_step
           (P:=fun si_nxt =>
            a5 36 s0 si_nxt ∧
            si_nxt.reg ah=(bZ A Q hA lvl (k+1)).length ∧
            si_nxt.reg ba=(bq A Q hA (lvl+1) (k+1)).length ∧
            (∀ x,(x < S∨2*S ≤ x)->(x < 9*S∨15*S ≤ x)->si_nxt.mem x=st.mem x) ∧
            bG si_nxt.mem qCur act ∧
            bG si_nxt.mem qNxt (bZ A Q hA lvl (k+1)))
           (by rw [jn,v4];omega) ?_ ?_
          .
           dsimp only [bA]
           refine af.seq (af.ofBasic (dZ (M:=M) (B:=B) (S:=S)
            (qCur:=qCur) (qPtr:=qPtr) (pos:=pos) (u:=k) (gcnt:=gcnt) (act:=act) (Q:=Q)
            hstd_i hS_i uI v4 jn a0M pe hQ_i jJ sX tZ tn
            (fun hlt => by
             have j6 : (bq A Q hA (lvl+1) (k+1)).length=pos+gcnt:=by
              rw [jC,List.length_append,List.length_map]
             have h1:=(dV A Q hA (lvl+1) N k (pos+gcnt) (by omega) (by omega) hlt).1
             change k < (act.getD (pos+gcnt) (0,0)).1 at h1
             omega)
            (by have : N ≤ p2A:=pR Z (by omega);omega)
            (fun hlt => by
             have j6 : (bq A Q hA (lvl+1) (k+1)).length=pos+gcnt:=by
              rw [jC,List.length_append,List.length_map]
             have h1:=(dV A Q hA (lvl+1) N k (pos+gcnt) (by omega) (by omega) hlt).2
             change (act.getD (pos+gcnt) (0,0)).1 < N at h1
             have h2 : N ≤ p2A:=pR Z (by omega)
             omega)
            (Or.inl (by omega)) (Or.inl (by omega)) (by omega) (by omega) hM_S (by omega) (by omega))) ?_
           intro g1 ⟨hrg1,hu1,hgc1,vq,zQ⟩
           have qN : a5 36 s0 g1:=hreg_i.trans (a5.mono Z hrg1)
           have hreg_st_g1 : a5 29 st g1:=hr0_0.trans (a5.mono Z qN)
           have hstd_g1:=hreg_st_g1.std Z hstd
           set miniVals : List ℕ:=js.map (fun j => Q.getD j 0)
           have fW : miniVals.length=gcnt:=by simp [miniVals,gcnt]
           have mx : aX g1.mem (11*S) miniVals:=fun t ht => by
            rw [fW] at ht
            rw [zQ t ht,show act=bq A Q hA (lvl+1) N from rfl,
             dy A Q hA (lvl+1) N k t (by omega) ht]
            dsimp only [miniVals]
            rw [List.getD_eq_getElem?_getD (l:=js.map _),List.getElem?_map,
             List.getElem?_eq_getElem ht,Option.map_some,Option.getD_some,
             List.getD_eq_getElem?_getD (l:=js),List.getElem?_eq_getElem ht,Option.getD_some]
           have tw : ∀ a ∈ miniVals,a < B:=by
            intro a ha;simp only [miniVals,List.mem_map] at ha
            rcases ha with ⟨j,hj,rfl⟩
            have gP:=(dW hj).1
            have mZ : Q.getD j 0 ∈ Q:=by
             rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem gP,Option.getD_some];exact List.getElem_mem gP
            exact jJ _ mZ
           have nu : ∀ a ∈ miniVals,0 < a:=by
            intro a ha;simp only [miniVals,List.mem_map] at ha
            rcases ha with ⟨j,hj,rfl⟩
            have:=(dW hj).2;omega
           have wy : ac M (ag [
             ab aV (aw (ad 12) (a0 ar)),
             ab a8 (aw (ad 11) (a0 ar)),
             ab am (a0 aD)
            ]) g1 12 fun g2 =>
             g2.mem=g1.mem∧a5 40 g1 g2 ∧
             g2.reg aV=12*S∧g2.reg a8=11*S∧g2.reg am=gcnt:=by
            dsimp only [ag]
            refine ac.weaken (T:=4+(4+2)) ?_ (by omega) (fun _ h' => h')
            refine ac.seq (a9 (M:=M) (dst:=aV) (v:=12*S) Z Z hstd_g1.z
             (by simp [hreg_st_g1 ar Z,hS];repeat' apply And.intro <;> omega)
             (by simp [hreg_st_g1 ar Z,hS]) (by omega)) ?_
            intro a1 ⟨hma1,a1A,hra1⟩
            have hr_a1 : a5 40 g1 a1:=fun r hr => hra1 r (by omega) (by dsimp only [aV];omega)
            refine ac.seq (a9 (M:=M) (dst:=a8) (v:=11*S) Z Z
             (by rw [hr_a1 R_ZERO Z,hstd_g1.z])
             (by simp [hr_a1 ar Z,hreg_st_g1 ar Z,hS];repeat' apply And.intro <;> omega)
             (by simp [hr_a1 ar Z,hreg_st_g1 ar Z,hS]) (by omega)) ?_
            intro a2 ⟨hma2,nb,hra2⟩
            have hr_a2 : a5 40 g1 a2:=hr_a1.trans (fun r hr => hra2 r (by omega) (by dsimp only [a8];omega))
            refine ac.weaken (a9 (M:=M) (dst:=am) (v:=gcnt) Z Z
             (by rw [hr_a2 R_ZERO Z,hstd_g1.z])
             (by simp [hr_a2 aD Z,hgc1];omega)
             (by simp [hr_a2 aD Z,hgc1]) (by omega)) (le_refl _) ?_
            intro a3 ⟨hma3,uE,hra3⟩
            exact ⟨by rw [hma3,hma2,hma1],hr_a2.trans (fun r hr => hra3 r (by omega) (by dsimp only [am];omega)),
             by rw [hra3 aV Z Z,hra2 aV Z Z,a1A],
             by rw [hra3 a8 Z Z,nb],uE⟩
           refine af.seq (af.ofBasic wy) ?_
           intro g2 ⟨hmg2,hrg2,re,yd,zz⟩
           have hreg_st_g2 : a5 29 st g2:=hreg_st_g1.trans (a5.mono Z hrg2)
           have qX : S+(40*3 ^ pow3CeilExp p2u+220)+100 < M :=
            lt_of_le_of_lt (aR gS 100) (by omega)
           have rn:=cN (eng:=eng) (prog:=prog) (M:=M) (B:=B) (sb:=S)
            (ptBase:=12*S) (srcPtr:=11*S) (A:=miniVals) (st:=g2)
            (base:=(b_in+2)+(EStmt.basic bT).len eng.L +
             (EStmt.basic (ag [ab aV (aw (ad 12) (a0 ar)),
              ab a8 (aw (ad 11) (a0 ar)),ab am (a0 aD)])).len eng.L)
            hB hM4 (hreg_st_g2.std Z hstd) (by rw [hreg_st_g2 az Z,hsb])
            re yd (by rw [zz,fW])
            (by rw [hmg2];exact mx) tw
            (Or.inl (by rw [fW];omega))
            (Or.inl (by rw [fW];exact le_trans gS (by omega)))
            (by rw [fW];change 12*S+(hu+1)*p2u+100 < M;omega)
            (by rw [fW];omega)
            (by rw [fW];exact qX)
           rw [fW] at rn
           refine af.seq rn ?_
           intro g3 ⟨hrg3,hhu3,a0Q,qc,kH⟩
           have hreg_g1_g3 : a5 40 g1 g3:=hrg2.trans (a5.mono Z hrg3)
           have hreg_st_g3 : a5 29 st g3:=hreg_st_g1.trans (a5.mono Z hreg_g1_g3)
           have hstd_g3:=hreg_st_g3.std Z hstd
           have mf : ∀ x,(x < S∨2*S ≤ x)->(x < 11*S∨13*S ≤ x)->g3.mem x=si.mem x:=fun x hsb_x h11 => by
            have h1 : x < S∨S+(40*3 ^ pow3CeilExp p2u+220) ≤ x :=
             hsb_x.elim Or.inl (fun h' => Or.inr (le_trans gS h'))
            have h2 : x < 12*S∨12*S+(hu+1)*p2u ≤ x :=
             h11.elim (fun h' => Or.inl (by omega)) (fun h' => Or.inr (by omega))
            rw [qc x h2 h1,hmg2,vq x (by rcases h11 with h' | h' <;> omega)]
           have sU : ∀ t < gcnt,g3.mem (11*S+t)=Q.getD (js.getD t 0) 0:=fun t ht => by
            have h1 : 11*S+t < S∨S+(40*3 ^ pow3CeilExp p2u+220) ≤ 11*S+t :=
             Or.inr (le_trans gS (by omega))
            rw [qc _ (Or.inl (by omega)) h1,hmg2]
            have h2:=mx t (by rw [fW];exact ht)
            dsimp only [miniVals] at h2
            rw [List.getD_eq_getElem?_getD (l:=js.map _),List.getElem?_map,
             List.getElem?_eq_getElem ht,Option.map_some,Option.getD_some] at h2
            rw [List.getD_eq_getElem?_getD (l:=js),List.getElem?_eq_getElem ht,Option.getD_some]
            exact h2
           set xL:=ptA+lvl*p2A+(2*k)*step
           have hxL_hi : xL+step ≤ 9*S:=by
            have h1 : (lvl+1)*p2A ≤ (hA+1)*p2A:=mR p2A (by omega)
            have h2 : lvl*p2A+p2A=(lvl+1)*p2A:=by ring
            have h3 : (2*k+2)*step=(2*k)*step+2*step:=by ring
            dsimp only [xL];omega
           have vD : ac M (ag [
             ab bW (aw (ad 13) (a0 ar)),
             ab a8 (aa (aa (a0 bK) (aw (a0 bj) (a0 bb)))
              (aw (aw (ad 2) (a0 cg)) (a0 bn))),
             ab am (a0 bn)
            ]) g3 22 fun g4 =>
             g4.mem=g3.mem∧a5 41 g3 g4 ∧
             g4.reg bW=13*S∧g4.reg bP=hu∧g4.reg aE=p2u ∧
             g4.reg a8=xL∧g4.reg am=step:=by
            dsimp only [ag]
            refine ac.weaken (T:=4+(12+2)) ?_ (by omega) (fun _ h' => h')
            refine ac.seq (a9 (M:=M) (dst:=bW) (v:=13*S) Z Z hstd_g3.z
             (by simp [hreg_st_g3 ar Z,hS];repeat' apply And.intro <;> omega)
             (by simp [hreg_st_g3 ar Z,hS]) (by omega)) ?_
            intro a1 ⟨hma1,a1j,hra1⟩
            have hr_a1 : a5 41 g3 a1:=fun r hr => hra1 r (by omega) (by dsimp only [bW];omega)
            have vd : a1.reg bK=ptA:=by rw [hr_a1 bK Z,hreg_st_g3 bK Z,hpt]
            have ry : a1.reg bj=lvl:=by rw [hr_a1 bj Z,hreg_g1_g3 bj Z,hrg1 bj Z,hJ]
            have uR : a1.reg bb=p2A:=by rw [hr_a1 bb Z,hreg_g1_g3 bb Z,hrg1 bb Z,gx]
            have xp : a1.reg cg=k:=by rw [hr_a1 cg Z,hreg_g1_g3 cg Z,hu1]
            have rN : a1.reg bn=step:=by rw [hr_a1 bn Z,hreg_g1_g3 bn Z,hrg1 bn Z,hh_i]
            refine ac.seq (a9 (M:=M) (dst:=a8) (v:=xL) Z Z
             (by rw [hr_a1 R_ZERO Z,hstd_g3.z])
             (by
               simp [vd,ry,uR,xp,rN]
               have hlp : lvl*p2A ≤ (hA+1)*p2A:=mR p2A (by omega)
               have h2k : 2*k < p2A:=by
                have : 2*k < 2 ^ (hA - lvl):=by omega
                have : 2 ^ (hA - lvl) ≤ p2A:=pR Z (by omega)
                omega
               repeat' apply And.intro <;> omega)
             (by simp [vd,ry,uR,xp,rN,xL]) (by omega)) ?_
            intro a2 ⟨hma2,nb,hra2⟩
            have hr_a2 : a5 44 a1 a2:=fun r hr => hra2 r (by omega) (by dsimp only [a8];omega)
            refine ac.weaken (a9 (M:=M) (dst:=am) (v:=step) Z Z
             (by rw [hr_a2 R_ZERO Z,hr_a1 R_ZERO Z,hstd_g3.z])
             (by simp [hr_a2 bn Z,rN];omega)
             (by simp [hr_a2 bn Z,rN]) (by omega)) (le_refl _) ?_
            intro a3 ⟨hma3,uE,hra3⟩
            exact ⟨by rw [hma3,hma2,hma1],
             hr_a1.trans ((hr_a2.mono Z).trans (fun r hr => hra3 r (by omega) (by dsimp only [am];omega))),
             by rw [hra3 bW Z Z,hra2 bW Z Z,a1j],
             by rw [hra3 bP Z Z,hra2 bP Z Z,hra1 bP Z Z,hhu3],
             by rw [hra3 aE Z Z,hra2 aE Z Z,hra1 aE Z Z,a0Q],
             by rw [hra3 a8 Z Z,nb],uE⟩
           refine af.seq (af.ofBasic vD) ?_
           intro g4 ⟨hmg4,hrg4,vy,uP,sj,y2,xU⟩
           have hreg_g1_g4 : a5 40 g1 g4:=hreg_g1_g3.trans (a5.mono Z hrg4)
           have hreg_st_g4 : a5 29 st g4:=hreg_st_g1.trans (a5.mono Z hreg_g1_g4)
           have jq : S+(160*3 ^ pow3CeilExp p2u+220)+100 < M :=
            lt_of_le_of_lt (aR gc 100) (by omega)
           have rm : ∀ j < step,g4.mem (xL+j)=si.mem (xL+j):=fun j hj => by
            rw [hmg4];exact mf (xL+j) (Or.inr (by dsimp only [xL];omega)) (Or.inl (by omega))
           have hvXL : aN B g4.mem xL step:=fun j hj => by
            rw [rm j hj];exact (rZ lvl (by omega) (2*k) (by omega)).1 j hj
           have ym : aS B g4.mem xL step=aY A lvl (2*k):=by
            rw [aZ rm];exact (rZ lvl (by omega) (2*k) (by omega)).2
           refine af.seq (cX (eng:=eng) (prog:=prog) (M:=M) (B:=B) (sb:=S)
            (ptBase:=12*S) (rtBase:=13*S) (xPtr:=xL) (xLen:=step) (h:=hu)
            (A:=miniVals) (st:=g4)
            hB hM4 (hreg_st_g4.std Z hstd) (by rw [hreg_st_g4 az Z,hsb])
            (by rw [hrg4 aV Z,hrg3 aV Z,re]) vy uP sj y2 xU
            nu (by rw [hmg4];exact kH) hvXL
            (Or.inl (by omega))
            (Or.inl (le_trans gc (by dsimp only [xL];omega)))
            (Or.inl (le_trans gc (by omega)))
            (Or.inl (le_trans gc (by omega)))
            (by omega) (by omega) (by omega) jq) ?_
           intro g5 ⟨hrg5,mw,ur⟩
           rw [ym] at ur
           have gd : a5 40 g1 g5:=hreg_g1_g4.trans (a5.mono Z hrg5)
           have hreg_st_g5 : a5 29 st g5:=hreg_st_g1.trans (a5.mono Z gd)
           have gp : ∀ x,(x < S∨2*S ≤ x)->(x < 11*S∨14*S ≤ x)->g5.mem x=si.mem x:=fun x hsb_x h11 => by
            have h1 : x < S∨S+(160*3 ^ pow3CeilExp p2u+220) ≤ x :=
             hsb_x.elim Or.inl (fun h' => Or.inr (le_trans gc h'))
            have h2 : x < 13*S∨13*S+(hu+1)*p2u ≤ x :=
             h11.elim (fun h' => Or.inl (by omega)) (fun h' => Or.inr (by omega))
            rw [mw x h2 h1,hmg4]
            exact mf x hsb_x (h11.elim Or.inl (fun h' => Or.inr (by omega)))
           have nx : ∀ t < gcnt,g5.mem (11*S+t)=Q.getD (js.getD t 0) 0:=fun t ht => by
            have h1 : 11*S+t < S∨S+(160*3 ^ pow3CeilExp p2u+220) ≤ 11*S+t :=
             Or.inr (le_trans gc (by omega))
            rw [mw _ (Or.inl (by omega)) h1,hmg4];exact sU t ht
           have v3 : ∀ t < gcnt,g5.mem (13*S+t)=aY A lvl (2*k) % Q.getD (js.getD t 0) 0:=fun t ht => by
            have ut : t < 2 ^ hu:=lt_of_lt_of_le ht (aA gcnt)
            have h0:=(ur 0 (Nat.zero_le _) t (by simpa using ut)).2
            simp only [zero_mul,Nat.add_zero,pow_zero,mul_one,aS,Finset.sum_range_one,aY] at h0
            have mJ : bY miniVals t=Q.getD (js.getD t 0) 0:=by
             rw [cx miniVals t (by rw [fW];exact ht)]
             dsimp only [miniVals]
             rw [List.getD_eq_getElem?_getD (l:=js.map _),List.getElem?_map,
              List.getElem?_eq_getElem ht,Option.map_some,Option.getD_some,
              List.getD_eq_getElem?_getD (l:=js),List.getElem?_eq_getElem ht,Option.getD_some]
            rwa [mJ] at h0
           have rJ : ∀ t < gcnt,g5.mem (qCur+2*(pos+t)+1)=js.getD t 0:=fun t ht => by
            rw [gp _ (Or.inr (by omega)) (Or.inl (by omega))]
            have hpair:=(pe (pos+t) (by omega)).2
            rw [show act=bq A Q hA (lvl+1) N from rfl,
             dy A Q hA (lvl+1) N k t (by omega) ht] at hpair
            exact hpair
           set emitL:=(js.filter (fun j => decide (1 < Nat.gcd (aY A lvl (2*k)) (Q.getD j 0)))).map (fun j => (2*k+0,j))
           have hemitL_le : emitL.length ≤ gcnt:=by
            dsimp only [emitL];rw [List.length_map];exact List.length_filter_le _ _
           refine af.seq (af.ofBasic (ds (M:=M) (B:=B) (S:=S)
            (qCur:=qCur) (qNxt:=qNxt) (pos:=pos) (u:=k) (gcnt:=gcnt) (nxtOld:=nxtOld)
            (childVal:=aY A lvl (2*k)) (parity:=0) (js:=js) (Q:=Q) (st:=g5)
            (hreg_st_g5.std Z hstd) (by rw [hreg_st_g5 ar Z,hS])
            (by rw [gd aq Z,hrg1 aq Z,uI])
            (by rw [gd aM Z,hrg1 aM Z,xy])
            (by rw [gd ah Z,hrg1 ah Z,nC])
            (by rw [gd ba Z,hrg1 ba Z,jn])
            (by rw [gd cg Z,hu1])
            (by rw [gd aD Z,hgc1]) rfl
            rJ nx v3 mW
            (hq_disj.elim (fun h' => Or.inl (by omega)) (fun h' => Or.inr (by omega)))
            (Or.inr (by omega)) (Or.inr (by omega))
            (by omega) (by omega) hM_S (by omega)
            (by
              have : 2*k < p2A:=by
               have : 2 ^ (hA - lvl) ≤ p2A:=pR Z (by omega);omega
              omega) pJ jd)) ?_
           intro g6 ⟨hrg6,a0S,gn,tR⟩
           change bs (qNxt+2*nxtOld) (qNxt+2*(nxtOld+emitL.length)) g5 g6 at gn
           have hreg_st_g6 : a5 29 st g6:=hreg_st_g5.trans (fun r hr => hrg6 r (by omega) (by dsimp only [ah];omega))
           have hstd_g6:=hreg_st_g6.std Z hstd
           have fM : ∀ r < 40,r≠ah->g6.reg r=g1.reg r:=fun r hr hne => by
            rw [hrg6 r (by omega) hne,gd r hr]
           have sG : bC B g6.mem (12*S) miniVals hu:=fun l hl u hu' => by
            have hseg : ∀ j < 2 ^ l,g6.mem (12*S+l*p2u+u*2 ^ l+j)=g3.mem (12*S+l*p2u+u*2 ^ l+j):=by
             intro j hj
             have gj : u*2 ^ l+2 ^ l ≤ p2u:=by
              have hpow : 2 ^ (hu - l)*2 ^ l=p2u:=by dsimp only [p2u];rw [← pow_add,Nat.sub_add_cancel hl]
              calc u*2 ^ l+2 ^ l=(u+1)*2 ^ l:=by ring
               _ ≤ 2 ^ (hu - l)*2 ^ l:=mR _ (by omega)
               _ = p2u:=hpow
             have hlp : (l+1)*p2u ≤ (hu+1)*p2u:=mR p2u (by omega)
             have hlp' : l*p2u+p2u=(l+1)*p2u:=by ring
             have hsb' : 12*S+l*p2u+u*2 ^ l+j < S∨S+(160*3 ^ pow3CeilExp p2u+220) ≤ 12*S+l*p2u+u*2 ^ l+j :=
              Or.inr (le_trans gc (by omega))
             rw [gn _ (Or.inr (by omega)),mw _ (Or.inl (by omega)) hsb',hmg4]
            exact ⟨fun j hj => by rw [hseg j hj];exact (kH l hl u hu').1 j hj,
             (aZ hseg).trans (kH l hl u hu').2⟩
           set xR:=ptA+lvl*p2A+(2*k+1)*step
           have hxR_hi : xR+step ≤ 9*S:=by
            have h1 : (lvl+1)*p2A ≤ (hA+1)*p2A:=mR p2A (by omega)
            have h2 : lvl*p2A+p2A=(lvl+1)*p2A:=by ring
            have h3 : (2*k+1)*step+step=(2*k+2)*step:=by ring
            dsimp only [xR];omega
           have uh : ac M (ag [
             ab a8 (aa (aa (a0 bK) (aw (a0 bj) (a0 bb)))
              (aw (aa (aw (ad 2) (a0 cg)) (ad 1)) (a0 bn))),
             ab am (a0 bn)
            ]) g6 22 fun g7 =>
             g7.mem=g6.mem∧a5 44 g6 g7∧g7.reg a8=xR∧g7.reg am=step:=by
            dsimp only [ag]
            refine ac.weaken (T:=14+2) ?_ (by omega) (fun _ h' => h')
            have xD : g6.reg bK=ptA:=by rw [hreg_st_g6 bK Z,hpt]
            have u8 : g6.reg bj=lvl:=by rw [fM bj Z Z,hrg1 bj Z,hJ]
            have rK : g6.reg bb=p2A:=by rw [fM bb Z Z,hrg1 bb Z,gx]
            have hu_6 : g6.reg cg=k:=by rw [fM cg Z Z,hu1]
            have hh_6 : g6.reg bn=step:=by rw [fM bn Z Z,hrg1 bn Z,hh_i]
            refine ac.seq (a9 (M:=M) (dst:=a8) (v:=xR) Z Z hstd_g6.z
             (by
               simp [xD,u8,rK,hu_6,hh_6]
               have hlp : lvl*p2A ≤ (hA+1)*p2A:=mR p2A (by omega)
               have h2k : 2*k+1 < p2A:=by
                have : 2 ^ (hA - lvl) ≤ p2A:=pR Z (by omega);omega
               repeat' apply And.intro <;> omega)
             (by simp [xD,u8,rK,hu_6,hh_6,xR]) (by omega)) ?_
            intro a1 ⟨hma1,vw,hra1⟩
            have hr_a1 : a5 44 g6 a1:=fun r hr => hra1 r (by omega) (by dsimp only [a8];omega)
            refine ac.weaken (a9 (M:=M) (dst:=am) (v:=step) Z Z
             (by rw [hr_a1 R_ZERO Z,hstd_g6.z])
             (by simp [hr_a1 bn Z,hh_6];omega)
             (by simp [hr_a1 bn Z,hh_6]) (by omega)) (le_refl _) ?_
            intro a2 ⟨hma2,a16,hra2⟩
            exact ⟨by rw [hma2,hma1],hr_a1.trans (fun r hr => hra2 r (by omega) (by dsimp only [am];omega)),
             by rw [hra2 a8 Z Z,vw],a16⟩
           refine af.seq (af.ofBasic uh) ?_
           intro g7 ⟨hmg7,hrg7,zG,yv⟩
           have hreg_st_g7 : a5 29 st g7:=hreg_st_g6.trans (a5.mono Z hrg7)
           have rL : ∀ j < step,g7.mem (xR+j)=si.mem (xR+j):=fun j hj => by
            rw [hmg7,gn _ (Or.inl (by dsimp only [xR];omega))]
            exact gp (xR+j) (Or.inr (by dsimp only [xR];omega)) (Or.inl (by omega))
           have hvXR : aN B g7.mem xR step:=fun j hj => by
            rw [rL j hj];exact (rZ lvl (by omega) (2*k+1) nd).1 j hj
           have yy : aS B g7.mem xR step=aY A lvl (2*k+1):=by
            rw [aZ rL];exact (rZ lvl (by omega) (2*k+1) nd).2
           refine af.seq (cX (eng:=eng) (prog:=prog) (M:=M) (B:=B) (sb:=S)
            (ptBase:=12*S) (rtBase:=13*S) (xPtr:=xR) (xLen:=step) (h:=hu)
            (A:=miniVals) (st:=g7)
            hB hM4 (hreg_st_g7.std Z hstd) (by rw [hreg_st_g7 az Z,hsb])
            (by rw [hrg7 aV Z,hrg6 aV Z Z,hrg5 aV Z,hrg4 aV Z,hrg3 aV Z,re])
            (by rw [hrg7 bW Z,hrg6 bW Z Z,hrg5 bW Z,vy])
            (by rw [hrg7 bP Z,hrg6 bP Z Z,hrg5 bP Z,uP])
            (by rw [hrg7 aE Z,hrg6 aE Z Z,hrg5 aE Z,sj])
            zG yv
            nu (by rw [hmg7];exact sG) hvXR
            (Or.inl (by omega))
            (Or.inl (le_trans gc (by dsimp only [xR];omega)))
            (Or.inl (le_trans gc (by omega)))
            (Or.inl (le_trans gc (by omega)))
            (by omega) (by omega) (by omega) jq) ?_
           intro g8 ⟨hrg8,vO,uJ⟩
           rw [yy] at uJ
           have fS : a5 44 g6 g8:=hrg7.trans hrg8
           have hreg_st_g8 : a5 29 st g8:=hreg_st_g6.trans (a5.mono Z fS)
           have fY : ∀ x,(x < S∨2*S ≤ x)->(x < 13*S∨14*S ≤ x)->g8.mem x=g6.mem x:=fun x hsb_x h13 => by
            have h1 : x < S∨S+(160*3 ^ pow3CeilExp p2u+220) ≤ x :=
             hsb_x.elim Or.inl (fun h' => Or.inr (le_trans gc h'))
            have h2 : x < 13*S∨13*S+(hu+1)*p2u ≤ x :=
             h13.elim (fun h' => Or.inl (by omega)) (fun h' => Or.inr (by omega))
            rw [vO x h2 h1,hmg7]
           have sN : ∀ t < gcnt,g8.mem (11*S+t)=Q.getD (js.getD t 0) 0:=fun t ht => by
            rw [fY _ (Or.inr (by omega)) (Or.inl (by omega)),gn _ (Or.inr (by omega))]
            exact nx t ht
           have tT : ∀ t < gcnt,g8.mem (13*S+t)=aY A lvl (2*k+1) % Q.getD (js.getD t 0) 0:=fun t ht => by
            have ut : t < 2 ^ hu:=lt_of_lt_of_le ht (aA gcnt)
            have h0:=(uJ 0 (Nat.zero_le _) t (by simpa using ut)).2
            simp only [zero_mul,Nat.add_zero,pow_zero,mul_one,aS,Finset.sum_range_one,aY] at h0
            have mJ : bY miniVals t=Q.getD (js.getD t 0) 0:=by
             rw [cx miniVals t (by rw [fW];exact ht)]
             dsimp only [miniVals]
             rw [List.getD_eq_getElem?_getD (l:=js.map _),List.getElem?_map,
              List.getElem?_eq_getElem ht,Option.map_some,Option.getD_some,
              List.getD_eq_getElem?_getD (l:=js),List.getElem?_eq_getElem ht,Option.getD_some]
            rwa [mJ] at h0
           have wG : ∀ t < gcnt,g8.mem (qCur+2*(pos+t)+1)=js.getD t 0:=fun t ht => by
            rw [fY _ (Or.inr (by omega)) (Or.inl (by omega)),
             gn _ (hq_disj.elim (fun h' => Or.inl (by omega)) (fun h' => Or.inr (by omega)))]
            exact rJ t ht
           set emitR:=(js.filter (fun j => decide (1 < Nat.gcd (aY A lvl (2*k+1)) (Q.getD j 0)))).map (fun j => (2*k+1,j))
           have hemitR_le : emitR.length ≤ gcnt:=by
            dsimp only [emitR];rw [List.length_map];exact List.length_filter_le _ _
           have jj : bZ A Q hA lvl (k+1)=(bZ A Q hA lvl k ++ emitL) ++ emitR:=by
            rw [eS,List.append_assoc];rfl
           have hnxtL_le : nxtOld+emitL.length ≤ actCap:=by
            have h1 : (bZ A Q hA lvl (k+1)).length=nxtOld+emitL.length+emitR.length:=by
             rw [jj,List.length_append,List.length_append]
            omega
           refine af.seq (af.ofBasic (ds (M:=M) (B:=B) (S:=S)
            (qCur:=qCur) (qNxt:=qNxt) (pos:=pos) (u:=k) (gcnt:=gcnt) (nxtOld:=nxtOld+emitL.length)
            (childVal:=aY A lvl (2*k+1)) (parity:=1) (js:=js) (Q:=Q) (st:=g8)
            (hreg_st_g8.std Z hstd) (by rw [hreg_st_g8 ar Z,hS])
            (by rw [fS aq Z,fM aq Z Z,hrg1 aq Z,uI])
            (by rw [fS aM Z,fM aM Z Z,hrg1 aM Z,xy])
            (by rw [fS ah Z,a0S])
            (by rw [fS ba Z,fM ba Z Z,hrg1 ba Z,jn])
            (by rw [fS cg Z,fM cg Z Z,hu1])
            (by rw [fS aD Z,fM aD Z Z,hgc1]) rfl
            wG sN tT mW
            (hq_disj.elim (fun h' => Or.inl (by omega)) (fun h' => Or.inr (by omega)))
            (Or.inr (by omega)) (Or.inr (by omega))
            (by omega) (by omega) hM_S (by omega)
            (by
              have : 2*k+1 < p2A:=by
               have : 2 ^ (hA - lvl) ≤ p2A:=pR Z (by omega);omega
              omega) pJ jd)) ?_
           intro g9 ⟨hrg9,a2u,gL,tV⟩
           change bs (qNxt+2*(nxtOld+emitL.length)) (qNxt+2*(nxtOld+emitL.length+emitR.length)) g8 g9 at gL
           have wk : g9.reg ba=pos:=by
            rw [hrg9 ba Z Z,fS ba Z,
             fM ba Z Z,hrg1 ba Z,jn]
           have xN : g9.reg aD=gcnt:=by
            rw [hrg9 aD Z Z,fS aD Z,
             fM aD Z Z,hgc1]
           refine af.weaken (eE (M:=M) (dst:=ba) (a:=ba) (b:=aD)
            (va:=pos) (vb:=gcnt) wk xN (by omega)) (le_refl _) ?_
           intro g10 ⟨kL,qK,xz⟩
           have pT : a5 36 s0 g10:=fun r hr => by
            rw [xz r (by dsimp only [ba];omega),
             hrg9 r (by omega) (by dsimp only [ah];omega),
             fS r (by omega),
             fM r (by omega) (by dsimp only [ah];omega),
             hrg1 r (by omega),hreg_i r hr]
           have yc : g10.reg ah=(bZ A Q hA lvl (k+1)).length:=by
            rw [xz ah Z,a2u,jj,List.length_append,List.length_append]
           have qK' : g10.reg ba=(bq A Q hA (lvl+1) (k+1)).length:=by
            rw [qK,jC,List.length_append,List.length_map]
           have tp : ∀ x,(x < S∨2*S ≤ x)->(x < 9*S∨15*S ≤ x)->g10.mem x=st.mem x:=fun x hsb_x h9 => by
            rw [kL,gL x (by rcases h9 with h' | h' <;> omega),
             fY x hsb_x (by rcases h9 with h' | h' <;> omega),
             gn x (by rcases h9 with h' | h' <;> omega),
             gp x hsb_x (by rcases h9 with h' | h' <;> omega)]
            exact hm_i x hsb_x h9
           have yR : bG g10.mem qCur act:=fun idx hidx => by
            have h1 : g10.mem (qCur+2*idx)=si.mem (qCur+2*idx):=by
             rw [kL,gL _ (hq_disj.elim (fun h' => Or.inl (by omega)) (fun h' => Or.inr (by omega))),
              fY _ (Or.inr (by omega)) (Or.inl (by omega)),
              gn _ (hq_disj.elim (fun h' => Or.inl (by omega)) (fun h' => Or.inr (by omega))),
              gp _ (Or.inr (by omega)) (Or.inl (by omega))]
            have h2 : g10.mem (qCur+2*idx+1)=si.mem (qCur+2*idx+1):=by
             rw [kL,gL _ (hq_disj.elim (fun h' => Or.inl (by omega)) (fun h' => Or.inr (by omega))),
              fY _ (Or.inr (by omega)) (Or.inl (by omega)),
              gn _ (hq_disj.elim (fun h' => Or.inl (by omega)) (fun h' => Or.inr (by omega))),
              gp _ (Or.inr (by omega)) (Or.inl (by omega))]
            rw [h1,h2];exact pe idx hidx
           have zJ : bG g10.mem qNxt (bZ A Q hA lvl (k+1)):=by
            rw [jj]
            refine cU (cU ?_ ?_) ?_
            .
             intro idx hidx
             have h1 : g10.mem (qNxt+2*idx)=si.mem (qNxt+2*idx):=by
              rw [kL,gL _ (Or.inl (by omega)),fY _ (Or.inr (by omega)) (Or.inl (by omega)),
               gn _ (Or.inl (by omega)),gp _ (Or.inr (by omega)) (Or.inl (by omega))]
             have h2 : g10.mem (qNxt+2*idx+1)=si.mem (qNxt+2*idx+1):=by
              rw [kL,gL _ (Or.inl (by omega)),fY _ (Or.inr (by omega)) (Or.inl (by omega)),
               gn _ (Or.inl (by omega)),gp _ (Or.inr (by omega)) (Or.inl (by omega))]
             rw [h1,h2];exact nP idx hidx
            .
             intro idx hidx
             have h1 : g10.mem (qNxt+2*nxtOld+2*idx)=g6.mem (qNxt+2*nxtOld+2*idx):=by
              rw [kL,gL _ (Or.inl (by omega)),fY _ (Or.inr (by omega)) (Or.inl (by omega))]
             have h2 : g10.mem (qNxt+2*nxtOld+2*idx+1)=g6.mem (qNxt+2*nxtOld+2*idx+1):=by
              rw [kL,gL _ (Or.inl (by omega)),fY _ (Or.inr (by omega)) (Or.inl (by omega))]
             rw [h1,h2];exact tR idx hidx
            .
             rw [List.length_append,show qNxt+2*(nxtOld+emitL.length)=qNxt+2*(nxtOld+emitL.length) from rfl,kL]
             exact tV
           exact ⟨pT,yc,qK',tp,yR,zJ⟩
          .
           intro si_nxt ⟨yF,y4,zC,hm_n,za,z5⟩
           exact ih_in (k+1) si_nxt (by omega) yF y4 zC hm_n za z5
      refine af.seq (gr _ N 0 s0 (by omega) (fun _ _ => rfl) (by simp [bZ,a1X])
       (by simp [bq,a2g]) (fun x h1 h2 => by rw [hm0];exact fC x h1 h2)
       (by rw [hm0];exact gN) (by intro i hi;simp [bZ] at hi)) ?_
      intro si1 ⟨hri1,ya,n4,xQ⟩
      have hreg_st_i1 : a5 29 st si1:=hr0_0.trans (a5.mono Z hri1)
      have hstd_i1:=hreg_st_i1.std Z hstd
      have a1K : ac M (ag [
        ab a8 (a0 aq),
        ab aq (a0 aM),
        ab aM (a0 a8),
        ab au (a0 ah)
       ]) si1 12 fun si2 =>
        si2.mem=si1.mem∧a5 29 st si2∧si2.reg bn=step∧si2.reg bb=p2A ∧
        si2.reg bt=qPtr∧si2.reg bj=lvl∧si2.reg aq=qNxt∧si2.reg aM=qCur ∧
        si2.reg au=(ap A Q hA lvl).length:=by
       dsimp only [ag]
       refine ac.weaken (T:=2+(2+(2+2))) ?_ (by omega) (fun _ h' => h')
       have tt : si1.reg aq=qCur:=by rw [hri1 aq Z,hqc0]
       have u9 : si1.reg aM=qNxt:=by rw [hri1 aM Z,hqn0]
       refine ac.seq (a9 (M:=M) (dst:=a8) (v:=qCur) Z Z hstd_i1.z
        (by simp [tt];omega) (by simp [tt]) (by omega)) ?_
       intro a1 ⟨hma1,vw,hra1⟩
       have hr_a1 : a5 37 si1 a1:=fun r hr => hra1 r (by omega) (by dsimp only [a8];omega)
       refine ac.seq (a9 (M:=M) (dst:=aq) (v:=qNxt) Z Z
        (by rw [hr_a1 R_ZERO Z,hstd_i1.z])
        (by simp [hr_a1 aM Z,u9];omega)
        (by simp [hr_a1 aM Z,u9]) (by omega)) ?_
       intro a2 ⟨hma2,a1S,hra2⟩
       have hr_a2 : a5 33 si1 a2:=(hr_a1.mono Z).trans (fun r hr => hra2 r (by omega) (by dsimp only [aq];omega))
       have nb : a2.reg a8=qCur:=by rw [hra2 a8 Z Z,vw]
       refine ac.seq (a9 (M:=M) (dst:=aM) (v:=qCur) Z Z
        (by rw [hr_a2 R_ZERO Z,hstd_i1.z])
        (by simp [nb];omega) (by simp [nb]) (by omega)) ?_
       intro a3 ⟨hma3,a0E,hra3⟩
       have hr_a3 : a5 33 si1 a3:=hr_a2.trans (fun r hr => hra3 r (by omega) (by dsimp only [aM];omega))
       have rS : a3.reg ah=(ap A Q hA lvl).length:=by
        rw [hra3 ah Z Z,hra2 ah Z Z,hr_a1 ah Z,ya]
       refine ac.weaken (a9 (M:=M) (dst:=au) (v:=(ap A Q hA lvl).length) Z Z
        (by rw [hr_a3 R_ZERO Z,hstd_i1.z])
        (by simp [rS];omega) (by simp [rS]) (by omega)) (le_refl _) ?_
       intro a4 ⟨hma4,y6,hra4⟩
       have pX : a5 33 si1 a4:=hr_a3.trans (fun r hr => hra4 r (by omega) (by dsimp only [au];omega))
       exact ⟨by rw [hma4,hma3,hma2,hma1],hreg_st_i1.trans (a5.mono Z pX),
        by rw [pX bn Z,hri1 bn Z,hh0],
        by rw [pX bb Z,hri1 bb Z,xj],
        by rw [pX bt Z,hri1 bt Z,hqp0],
        by rw [pX bj Z,hri1 bj Z,xd],
        by rw [hra4 aq Z Z,hra3 aq Z Z,a1S],
        by rw [hra4 aM Z Z,a0E],y6⟩
      refine af.weaken (af.ofBasic a1K) (le_refl _) ?_
      intro si2 ⟨hm2,hr02,hh2,jI,hqp2,kg,hqc2,hqn2,q3⟩
      exact ⟨hr02,hh2,jI,hqp2,kg,hqc2,hqn2,q3,
       fun x h1 h2 => by rw [hm2];exact n4 x h1 h2,by rw [hm2];exact xQ⟩
     .
      intro si2 ⟨hr02,hh2,jI,hqp2,kg,hqc2,hqn2,q3,hm2,k3⟩
      exact ih_out qNxt qCur si2 (by omega) (hqPair.elim (fun h' => Or.inr ⟨h'.2,h'.1⟩) (fun h' => Or.inl ⟨h'.2,h'.1⟩))
       hr02 hh2 jI hqp2 kg hqc2 hqn2 q3 hm2 k3
 refine af.seq (jL _ hA (9*S) (10*S) s1 (le_refl _) (Or.inl ⟨rfl,rfl⟩)
  hr01 hh1 zV hqp1 uC hqc1 hqn1 a0k tK wP) ?_
 intro s2 ⟨qF,hqF,hr02,hqp2,hqc2,q3,hm02,k3⟩
 have hstd2:=hr02.std Z hstd
 have hpt_p2 : ptA+p2A ≤ 9*S:=by
  have h1 : 1*p2A ≤ (hA+1)*p2A:=mR p2A (by omega)
  omega
 have sV : ∀ u < 2 ^ hA,s2.mem (ptA+u)=bY A u:=fun u hu => by
  have hmem : s2.mem (ptA+u)=st.mem (ptA+u):=hm02 (ptA+u) (Or.inr (by omega)) (Or.inl (by omega))
  rw [hmem]
  have h0:=(hPT 0 (Nat.zero_le _) u (by simpa using hu)).2
  simpa [aS,aY] using h0
 have wt : aX s2.mem qPtr Q:=fun j hj => by
  rw [hm02 (qPtr+j) (hq_disj_sb.elim (fun h' => Or.inl (by omega)) (fun h' => Or.inr (by omega))) (Or.inl (by omega))]
  exact jU j hj
 have tF : (ap A Q hA 0).length ≤ actCap:=fT 0 (Nat.zero_le _)
 have mT : (an A Q).length ≤ actCap:=by
  rw [← bw rF,List.length_map]
  exact le_trans (List.length_filter_le _ _) tF
 refine af.weaken (af.ofBasic (en (M:=M) (B:=B) (S:=S)
  (ptA:=ptA) (hA:=hA) (qPtr:=qPtr) (qCur:=qF) (A:=A) (Q:=Q)
  hstd2 (by rw [hr02 ar Z,hS]) (by rw [hr02 bK Z,hpt]) hqp2 hqc2 q3
  rF gX jJ hB sV wt k3
  (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by rcases hqF with rfl | rfl <;> omega))
  (by omega) (by omega) (by rcases hqF with rfl | rfl <;> omega) hM_S (by omega) jd)) (le_refl _) ?_
 intro s3 ⟨hr23,uM,hm23,nN⟩
 exact ⟨(hr02.mono Z).trans hr23,uM,
  fun x h1 h2 => by rw [hm23 x (by rcases h2 with h' | h' <;> omega)];exact hm02 x h1 h2,
  nN⟩
lemma d6 {mem : ℕ->ℕ} {ptr : ℕ} {L1 L2 : List ℕ}
  (h1 : aX mem ptr L1) (h2 : aX mem (ptr+L1.length) L2) :
  aX mem ptr (L1 ++ L2):=by
 intro i hi
 rw [List.length_append] at hi
 by_cases hlt : i < L1.length
 .
  have hget : (L1 ++ L2).getD i 0=L1.getD i 0:=by
   simp [List.getD_eq_getElem?_getD,List.getElem?_append_left hlt]
  rw [hget];exact h1 i hlt
 .
  have hi' : i - L1.length < L2.length:=by omega
  have hget : (L1 ++ L2).getD i 0=L2.getD (i - L1.length) 0:=by
   simp [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega : L1.length ≤ i)]
  have ha : ptr+i=ptr+L1.length+(i - L1.length):=by omega
  rw [hget,ha];exact h2 (i - L1.length) hi'
lemma dU {A : List ℕ} {h : ℕ} (hle : A.length ≤ 2 ^ h) : aY A h 0=A.prod:=by
 rw [dd]
 simp only [zero_mul,Nat.zero_add]
 have hsp : 2 ^ h=A.length+(2 ^ h - A.length):=by omega
 rw [hsp,List.range_add,List.map_append,List.prod_append]
 have uB : (List.range A.length).map (bY A)=A:=by
  apply List.ext_getElem (by simp)
  intro i hi1 _
  simp only [List.getElem_map,List.getElem_range]
  rw [cx A i (by simp at hi1;exact hi1),List.getD_eq_getElem?_getD,
   List.getElem?_eq_getElem (by simp at hi1;exact hi1),Option.getD_some]
 have qw : ((List.range (2 ^ h - A.length)).map (fun i => A.length+i)).map (bY A) =
   List.replicate (2 ^ h - A.length) 1:=by
  apply List.ext_getElem (by simp)
  intro i hi1 _
  simp only [List.getElem_map,List.getElem_range,List.getElem_replicate,bY]
  simp [show ¬ (A.length+i < A.length) by omega]
 rw [uB,qw,List.prod_replicate,one_pow,mul_one]
def df : Stmt :=
 ag [
  aC ay 0,
  cn ay am R_ONE (ag [
   ab aW (b8 (aa (a0 a8) (a0 ay))),
   ab bz (b8 (aa (aw (ad 8) (a0 ar)) (a0 ay))),
   eZ aW bz bp,
   .ifLT R_ONE bp (ag [
    aO (aa (a0 cZ) (a0 bg)) (a0 bp),
    bN bg bg R_ONE
   ]) .nop
  ])
 ]
lemma dF {M B S srcPtr outPtr olOld X : ℕ} {L : List ℕ} {st : State}
  (hstd : StdRegs B st) (hS : st.reg ar=S)
  (hsrc : st.reg a8=srcPtr) (hlen : st.reg am=L.length)
  (hop : st.reg cZ=outPtr) (hol : st.reg bg=olOld)
  (yf : aX st.mem srcPtr L)
  (p8 : ∀ i < L.length,st.mem (8*S+i)=X % L.getD i 0)
  (a05 : ∀ a ∈ L,0 < a∧a < B)
  (sL : outPtr+olOld+L.length ≤ srcPtr∨srcPtr+L.length ≤ outPtr+olOld)
  (uU : outPtr+olOld+L.length ≤ 8*S∨8*S+L.length ≤ outPtr+olOld)
  (xM : srcPtr+L.length+10 < M)
  (yE : outPtr+olOld+L.length+10 < M)
  (hM_S : 20*S+100 < M) (hL_S : L.length+10 < S) (jd : 2*B+10 < M) :
  let emitted:=(L.map (fun a => aF X a)).filter (fun x => 1 < x)
  ac M df st (L.length*((B.log2+2)*(10*((2*B).log2+1)+20)+45)+10) fun st' =>
   (∀ r < 52,r≠bg->st'.reg r=st.reg r) ∧
   st'.reg bg=olOld+emitted.length ∧
   bs (outPtr+olOld) (outPtr+olOld+emitted.length) st st' ∧
   aX st'.mem (outPtr+olOld) emitted:=by
 let pref:=fun k => ((L.take k).map (fun a => aF X a)).filter (fun x => 1 < x)
 dsimp only [df,ag]
 refine ac.weaken (T:=1+(2+L.length*(((B.log2+2)*(10*((2*B).log2+1)+20)+40)+3))) ?_
  (by
   have h1 : L.length*(((B.log2+2)*(10*((2*B).log2+1)+20)+40)+3) ≤
     L.length*((B.log2+2)*(10*((2*B).log2+1)+20)+45) :=
    mL _ (by omega)
   omega) (fun _ h' => h')
 have hc0 : ac M (aC ay 0) st 1 fun s1 =>
   s1.mem=st.mem∧s1.reg ay=0∧(∀ r < 54,s1.reg r=st.reg r) :=
  ⟨{ st with reg:=update st.reg ay (0 % M) },1,Eval.const ay 0 st,le_refl _,rfl,
   by simp [mLt (by omega : 0 < M)],
   fun r hr => by simp [uN (show r≠ay by dsimp only [ay];omega)]⟩
 refine ac.seq hc0 ?_
 intro s1 ⟨hm1,hi1,hr01⟩
 have gu:=bH (M:=M) (idx:=ay) (stop:=am) (rOne:=R_ONE)
  (body:=ag [
   ab aW (b8 (aa (a0 a8) (a0 ay))),
   ab bz (b8 (aa (aw (ad 8) (a0 ar)) (a0 ay))),
   eZ aW bz bp,
   .ifLT R_ONE bp (ag [
    aO (aa (a0 cZ) (a0 bg)) (a0 bp),
    bN bg bg R_ONE
   ]) .nop
  ])
  (Inv:=fun k s =>
   (∀ r < 54,r≠bg->s.reg r=st.reg r) ∧
   s.reg bg=olOld+(pref k).length ∧
   bs (outPtr+olOld) (outPtr+olOld+(pref k).length) st s ∧
   aX s.mem (outPtr+olOld) (pref k))
  (bound:=fun _ => (B.log2+2)*(10*((2*B).log2+1)+20)+40) Z Z
  (by
   intro k s ⟨hreg,rp,fC,pF⟩ hk fE hlt _
   have fF : k < L.length:=by rw [hreg am Z Z,hlen] at hlt;exact hlt
   have ms : (pref k).length ≤ k:=by
    dsimp only [pref]
    exact le_trans (List.length_filter_le _ _) (by rw [List.length_map];exact List.length_take_le k L)
   have hz_s : s.reg R_ZERO=0:=by rw [hreg R_ZERO Z Z,hstd.z]
   have hS_s : s.reg ar=S:=by rw [hreg ar Z Z,hS]
   have jV : s.reg a8=srcPtr:=by rw [hreg a8 Z Z,hsrc]
   have x6 : s.reg cZ=outPtr:=by rw [hreg cZ Z Z,hop]
   set ak:=L.getD k 0
   set rk:=X % ak
   have wq : ak ∈ L:=by
    dsimp only [ak];rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem fF,Option.getD_some]
    exact List.getElem_mem fF
   have hak_bd : 0 < ak∧ak < B:=a05 ak wq
   have zm : rk < B:=lt_trans (Nat.mod_lt _ hak_bd.1) hak_bd.2
   have jh : s.mem (srcPtr+k)=ak:=by
    rw [fC _ (by rcases sL with h' | h' <;> omega)];exact yf k fF
   have tH : s.mem (8*S+k)=rk:=by
    rw [fC _ (by rcases uU with h' | h' <;> omega)];exact p8 k fF
   obtain ⟨sa,ha1,hma,hda,hra⟩:=bv (M:=M) (dst:=aW)
    (e:=b8 (aa (a0 a8) (a0 ay))) (st:=s) Z Z hz_s
    (by simp [jV,hk];repeat' apply And.intro <;> omega)
    (by simp only [eMem_eval,eAdd_eval,eReg_eval,jV,hk,jh];omega)
   have hda' : sa.reg aW=ak:=by rw [hda];simp only [eMem_eval,eAdd_eval,eReg_eval,jV,hk,jh]
   obtain ⟨sb',hb1,hmb,hdb,hrb⟩:=bv (M:=M) (dst:=bz)
    (e:=b8 (aa (aw (ad 8) (a0 ar)) (a0 ay))) (st:=sa) Z Z
    (by rw [hra R_ZERO Z Z,hz_s])
    (by simp [hra ar Z Z,hS_s,hra ay Z Z,hk];repeat' apply And.intro <;> omega)
    (by simp only [eMem_eval,eAdd_eval,eMul_eval,eLit_eval,eReg_eval,hra ar Z Z,hS_s,hra ay Z Z,hk,hma,tH];omega)
   have hdb' : sb'.reg bz=rk:=by
    rw [hdb];simp only [eMem_eval,eAdd_eval,eMul_eval,eLit_eval,eReg_eval,hra ar Z Z,hS_s,hra ay Z Z,hk,hma,tH]
   have fJ : ∀ r < 55,sb'.reg r=s.reg r:=fun r hr => by
    rw [hrb r (by omega) (by dsimp only [bz];omega),hra r (by omega) (by dsimp only [aW];omega)]
   obtain ⟨sc,tc,hc1,htc,hmc,hrc,nT⟩:=f9 (M:=M) (aReg:=aW) (gReg:=bz) (outReg:=bp)
    (a:=ak) (g:=rk) (st:=sb') Z Z Z Z Z Z
    (by rw [fJ R_ZERO Z,hz_s]) (by rw [fJ R_ONE Z,fE])
    (by rw [hrb aW Z Z,hda']) hdb' hak_bd.1 (by omega) (by omega)
   have kY : aF rk ak=aF X ak:=(fg hak_bd.1).symm
   have hstr_lt : aF X ak < B:=lt_of_le_of_lt (Nat.le_of_dvd hak_bd.1 (bX ak X)) hak_bd.2
   have hlog1 : ak.log2 ≤ B.log2:=(Nat.le_log2 (by omega)).mpr (le_trans (Nat.log2_self_le (by omega)) (by omega))
   have hlog2 : (ak+rk).log2 ≤ (2*B).log2:=(Nat.le_log2 (by omega)).mpr (le_trans (Nat.log2_self_le (by omega)) (by omega))
   have htc_le : tc ≤ (B.log2+2)*(10*((2*B).log2+1)+20)+10 :=
    le_trans htc (aR (mM (by omega) (by omega)) 10)
   have fB : ∀ r < 55,sc.reg r=s.reg r:=fun r hr => by
    rw [hrc r (by omega) (by dsimp only [bp];omega),fJ r hr]
   have fD : pref (k+1)=pref k ++ if 1 < aF X ak then [aF X ak] else []:=by
    dsimp only [pref]
    have mO : L.take (k+1)=L.take k ++ [L[k]'fF] :=
     List.take_add_one (i:=k) (l:=L) ▸ by simp [List.getElem?_eq_getElem fF]
    have hget : ak=L[k]'fF:=by
     dsimp only [ak];rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem fF,Option.getD_some]
    rw [mO,List.map_append,List.filter_append];congr 1
    simp only [List.map_cons,List.map_nil,List.filter_cons,List.filter_nil,← hget]
    by_cases h1 : 1 < aF X ak <;>
     simp only [h1,decide_true,decide_false,Bool.false_eq_true,↓reduceIte]
   by_cases h1 : 1 < aF X ak
   .
    obtain ⟨sd,hd1,hmd,hrd⟩:=bx (M:=M)
     (addr:=aa (a0 cZ) (a0 bg)) (val:=a0 bp) (st:=sc)
     Z Z (by rw [fB R_ZERO Z,hz_s])
     (by simp [fB cZ Z,x6,fB bg Z,rp];repeat' apply And.intro <;> omega)
     (by simp [nT,kY];omega)
    have hinc:=Eval.binop (M:=M) .add bg bg R_ONE sd
    set se : State:={ sd with reg:=update sd.reg bg (wordOp M .add (sd.reg bg) (sd.reg R_ONE)) }
    have fH : ∀ r < 55,r≠bg->se.reg r=s.reg r:=fun r hr hne => by
     dsimp only [se];rw [uN hne,hrd r (by omega),fB r hr]
    have zr : se.reg bg=olOld+(pref k).length+1:=by
     simp only [se,uS,wordOp,hrd bg Z,fB bg Z,rp,
      hrd R_ONE Z,fB R_ONE Z,fE,mLt (by omega : olOld+(pref k).length+1 < M)]
    have jG : se.mem=update s.mem (outPtr+(olOld+(pref k).length)) (aF X ak):=by
     dsimp only [se];rw [hmd]
     simp only [eAdd_eval,eReg_eval,fB cZ Z,x6,fB bg Z,rp,
      nT,kY,hmc,hmb,hma]
    have fI : (pref (k+1)).length=(pref k).length+1:=by rw [fD,if_pos h1,List.length_append];simp
    refine ⟨se,_,Eval.seq ha1 (Eval.seq hb1 (Eval.seq hc1
     (Eval.ifLT_true (by rw [fB R_ONE Z,fE,nT,kY];exact h1) (Eval.seq hd1 hinc)))),
     by dsimp [Expr.cost,aa,aw,b8,a0,ad];omega,
     by rw [fH ay Z Z,hk],
     by rw [fH am Z Z],
     by rw [fH R_ONE Z Z,fE],
     fun r hr hne => by dsimp only;rw [uN (by dsimp only [ay];omega),fH r (by omega) hne,hreg r hr hne],
     by dsimp only;rw [uN Z,zr,fI];omega,
     fun x hx => by
      dsimp only;rw [jG,uN (by rw [fI] at hx;omega)]
      exact fC x (by rw [fI] at hx;omega),
     by
       rw [fD,if_pos h1]
       refine d6 (fun i hi => ?_) (fun i hi => ?_)
       . dsimp only;rw [jG,uN (by omega)];exact pF i hi
       .
        have hi0 : i=0:=by simp at hi;omega
        subst hi0;dsimp only;rw [jG,show outPtr+olOld+(pref k).length+0=outPtr+(olOld+(pref k).length) by omega,
         uS];rfl⟩
   .
    have fV : (pref (k+1)).length=(pref k).length:=by rw [fD,if_neg h1,List.append_nil]
    refine ⟨sc,_,Eval.seq ha1 (Eval.seq hb1 (Eval.seq hc1
     (Eval.ifLT_false (by rw [fB R_ONE Z,fE,nT,kY];exact h1) (Eval.nop sc)))),
     by dsimp [Expr.cost,aa,aw,b8,a0,ad];omega,
     by rw [fB ay Z,hk],
     by rw [fB am Z],
     by rw [fB R_ONE Z,fE],
     fun r hr hne => by dsimp only;rw [uN (by dsimp only [ay];omega),fB r (by omega),hreg r hr hne],
     by dsimp only;rw [uN Z,fB bg Z,rp,fV],
     fun x hx => by dsimp only;rw [hmc,hmb,hma];exact fC x (by rw [fV] at hx;exact hx),
     by rw [fD,if_neg h1,List.append_nil];dsimp only;rw [hmc,hmb,hma];exact pF⟩)
  (lo:=0) (hi:=L.length) (st:=s1) (Nat.zero_le _) (by omega) hi1
  (by rw [hr01 am Z,hlen]) (by rw [hr01 R_ONE Z,hstd.one])
  ⟨fun r hr _ => hr01 r hr,by rw [hr01 bg Z,hol];simp [pref],
   fun x _ => by rw [hm1],fun i hi => by simp [pref] at hi⟩
 obtain ⟨s2,t2,he2,ht2,_,_,_,hr02,hol2,hm2,yk⟩:=gu
 have fU : pref L.length=(L.map (fun a => aF X a)).filter (fun x => 1 < x):=by
  dsimp only [pref];rw [List.take_length]
 have ht2' : t2 ≤ 2+L.length*(((B.log2+2)*(10*((2*B).log2+1)+20)+40)+3):=by
  simp only [Finset.sum_const,Nat.card_Ico,Nat.sub_zero,smul_eq_mul] at ht2;exact ht2
 exact ⟨s2,t2,he2,ht2',fun r hr hne => hr02 r (by omega) hne,
  by rwa [fU] at hol2,by rwa [fU] at hm2,by rwa [fU] at yk⟩
def aB (engC hM B : ℕ) : ℕ :=
 (120*engC+5000)*(hM+1)*(hM+4) ^ 2 +
 (hM+1)*(2*((B.log2+2)*(10*((2*B).log2+1)+20)+45)+60*((2*B).log2+1)+2000)
lemma dQ (engC hA hB fO hM B aLen bLen hitLen szCap p5A p5B p5Cap : ℕ)
  (h1 : hA ≤ hM) (h2 : hB ≤ hM) (h3 : fO ≤ hM)
  (ha : aLen ≤ szCap) (hb : bLen ≤ szCap) (hhit : hitLen ≤ szCap)
  (hpA : p5A ≤ p5Cap) (hpB : p5B ≤ p5Cap) (hsz : szCap ≤ p5Cap) (uV : 1 ≤ p5Cap) :
  (12+((6*engC+150)*(hA+1)*p5A+(6+(12+((6*engC+150)*(hB+1)*p5B +
  (40+((6*engC+200)*((hA+1)*(hA+4)*p5A+p5B) +
  (6+(aLen*((B.log2+2)*(10*((2*B).log2+1)+20)+45)+10))))))))) +
  (32+((6*engC+200)*((hB+1)*(hB+4)*p5B+p5A) +
  (6+((bLen*((B.log2+2)*(10*((2*B).log2+1)+20)+45)+10) +
  (16+(((36*engC+1200)*(hA+1)*((fO+1)*(fO+4)*p5Cap+p5A) +
  (hA+1)*(szCap+bLen+1)*(20*((2*B).log2+1)+400)) +
  (32+((65*(bLen+hitLen)+40)+1)))))))) ≤
  aB engC hM B*p5Cap:=by
 set S1:=(B.log2+2)*(10*((2*B).log2+1)+20)+45
 set G1:=20*((2*B).log2+1)+400
 have hM1 : hM+1 ≤ (hM+1)*(hM+4) ^ 2:=Nat.le_mul_of_pos_right _ (by positivity)
 have hM2 : (hM+1)*(hM+4) ≤ (hM+1)*(hM+4) ^ 2:=by
  have : hM+4 ≤ (hM+4) ^ 2:=by nlinarith
  exact mL _ this
 have hM3 : (hM+1)*((hM+1)*(hM+4)) ≤ (hM+1)*(hM+4) ^ 2:=by
  have : (hM+1)*(hM+4) ≤ (hM+4) ^ 2:=by rw [sq];exact mR _ (by omega)
  exact mL _ this
 have htA : (6*engC+150)*(hA+1)*p5A ≤ (6*engC+150)*((hM+1)*(hM+4) ^ 2)*p5Cap :=
  mM (mL _ (le_trans (by omega) hM1)) hpA
 have htB : (6*engC+150)*(hB+1)*p5B ≤ (6*engC+150)*((hM+1)*(hM+4) ^ 2)*p5Cap :=
  mM (mL _ (le_trans (by omega) hM1)) hpB
 have hrmA : (6*engC+200)*((hA+1)*(hA+4)*p5A+p5B) ≤
   (12*engC+400)*((hM+1)*(hM+4) ^ 2)*p5Cap:=by
  have hq1 : (hA+1)*(hA+4)*p5A ≤ (hM+1)*(hM+4) ^ 2*p5Cap :=
   mM (le_trans (mM (by omega) (by omega)) hM2) hpA
  have hq2 : p5B ≤ (hM+1)*(hM+4) ^ 2*p5Cap :=
   le_trans hpB (Nat.le_mul_of_pos_left _ (by positivity))
  have hq3 : (hA+1)*(hA+4)*p5A+p5B ≤ 2*((hM+1)*(hM+4) ^ 2*p5Cap):=by omega
  calc (6*engC+200)*((hA+1)*(hA+4)*p5A+p5B)
    ≤ (6*engC+200)*(2*((hM+1)*(hM+4) ^ 2*p5Cap)):=mL _ hq3
   _ = (12*engC+400)*((hM+1)*(hM+4) ^ 2)*p5Cap:=by ring
 have hrmB : (6*engC+200)*((hB+1)*(hB+4)*p5B+p5A) ≤
   (12*engC+400)*((hM+1)*(hM+4) ^ 2)*p5Cap:=by
  have hq1 : (hB+1)*(hB+4)*p5B ≤ (hM+1)*(hM+4) ^ 2*p5Cap :=
   mM (le_trans (mM (by omega) (by omega)) hM2) hpB
  have hq2 : p5A ≤ (hM+1)*(hM+4) ^ 2*p5Cap :=
   le_trans hpA (Nat.le_mul_of_pos_left _ (by positivity))
  have hq3 : (hB+1)*(hB+4)*p5B+p5A ≤ 2*((hM+1)*(hM+4) ^ 2*p5Cap):=by omega
  calc (6*engC+200)*((hB+1)*(hB+4)*p5B+p5A)
    ≤ (6*engC+200)*(2*((hM+1)*(hM+4) ^ 2*p5Cap)):=mL _ hq3
   _ = (12*engC+400)*((hM+1)*(hM+4) ^ 2)*p5Cap:=by ring
 have hdesc1 : (36*engC+1200)*(hA+1)*((fO+1)*(fO+4)*p5Cap+p5A) ≤
   (72*engC+2400)*((hM+1)*(hM+4) ^ 2)*p5Cap:=by
  have hq1 : (fO+1)*(fO+4)*p5Cap+p5A ≤ 2*((hM+1)*(hM+4)*p5Cap):=by
   have ha1 : (fO+1)*(fO+4)*p5Cap ≤ (hM+1)*(hM+4)*p5Cap :=
    mR _ (mM (by omega) (by omega))
   have ha2 : p5A ≤ (hM+1)*(hM+4)*p5Cap :=
    le_trans hpA (Nat.le_mul_of_pos_left _ (by positivity))
   omega
  calc (36*engC+1200)*(hA+1)*((fO+1)*(fO+4)*p5Cap+p5A)
    ≤ (36*engC+1200)*(hM+1)*(2*((hM+1)*(hM+4)*p5Cap)) :=
        mM (mL _ (by omega)) hq1
   _ = (72*engC+2400)*((hM+1)*((hM+1)*(hM+4)))*p5Cap:=by ring
   _ ≤ (72*engC+2400)*((hM+1)*(hM+4) ^ 2)*p5Cap :=
        mR _ (mL _ hM3)
 have hdesc2 : (hA+1)*(szCap+bLen+1)*G1 ≤ (hM+1)*(3*G1)*p5Cap:=by
  have hq : szCap+bLen+1 ≤ 3*p5Cap:=by omega
  calc (hA+1)*(szCap+bLen+1)*G1 ≤ (hM+1)*(3*p5Cap)*G1 :=
        mR _ (mM (by omega) hq)
   _ = (hM+1)*(3*G1)*p5Cap:=by ring
 have hstA : aLen*S1 ≤ (hM+1)*S1*p5Cap:=by
  calc aLen*S1 ≤ p5Cap*S1:=mR _ (le_trans ha hsz)
   _ = 1*S1*p5Cap:=by ring
   _ ≤ (hM+1)*S1*p5Cap:=mR _ (mR _ (by omega))
 have hstB : bLen*S1 ≤ (hM+1)*S1*p5Cap:=by
  calc bLen*S1 ≤ p5Cap*S1:=mR _ (le_trans hb hsz)
   _ = 1*S1*p5Cap:=by ring
   _ ≤ (hM+1)*S1*p5Cap:=mR _ (mR _ (by omega))
 have hrest : 12+6+12+40+6+10+32+6+10+16+32+(65*(bLen+hitLen)+40)+1 ≤
   (hM+1)*800*p5Cap:=by
  have hq : 223+65*hitLen+65*bLen ≤ 800*p5Cap:=by omega
  calc 12+6+12+40+6+10+32+6+10+16+32+(65*(bLen+hitLen)+40)+1
    = 223+65*hitLen+65*bLen:=by ring
   _ ≤ 1*800*p5Cap:=by simpa using hq
   _ ≤ (hM+1)*800*p5Cap:=mR _ (mR _ (by omega))
 have hbig : aB engC hM B*p5Cap =
   (120*engC+5000)*((hM+1)*(hM+4) ^ 2)*p5Cap +
   ((hM+1)*S1*p5Cap+(hM+1)*S1*p5Cap+(hM+1)*(3*G1)*p5Cap+(hM+1)*800*p5Cap):=by
  unfold aB;dsimp only [S1,G1];ring
 have vt : (6*engC+150)*((hM+1)*(hM+4) ^ 2)*p5Cap +
   (6*engC+150)*((hM+1)*(hM+4) ^ 2)*p5Cap +
   (12*engC+400)*((hM+1)*(hM+4) ^ 2)*p5Cap +
   (12*engC+400)*((hM+1)*(hM+4) ^ 2)*p5Cap +
   (72*engC+2400)*((hM+1)*(hM+4) ^ 2)*p5Cap ≤
   (120*engC+5000)*((hM+1)*(hM+4) ^ 2)*p5Cap:=by
  have : (108*engC+3500)*(((hM+1)*(hM+4) ^ 2)*p5Cap) ≤
    (120*engC+5000)*(((hM+1)*(hM+4) ^ 2)*p5Cap):=mR _ (by omega)
  linarith
 rw [hbig];linarith
def dI : EStmt :=
 bA [
  .basic (ag [
   ab aV (aw (ad 6) (a0 ar)),
   ab a8 (a0 dw),
   ab am (a0 dE)
  ]),
  cv,
  .basic (ag [
   ab cQ (a0 bP),
   ab cc (a0 aE)
  ]),
  .basic (ag [
   ab aV (aw (ad 7) (a0 ar)),
   ab a8 (a0 cH),
   ab am (a0 cj)
  ]),
  cv,
  .basic (ag [
   ab a8 (aa (aw (ad 7) (a0 ar)) (aw (a0 bP) (a0 aE))),
   ab am (a0 aE),
   ab bn (a0 bP),
   ab bb (a0 aE),
   ab aV (aw (ad 6) (a0 ar)),
   ab bW (aw (ad 8) (a0 ar)),
   ab bP (a0 cQ),
   ab aE (a0 cc)
  ]),
  ce,
  .basic (ag [
   aC bg 0,
   ab a8 (a0 dw),
   ab am (a0 dE)
  ]),
  .basic df
 ]
def dJ : EStmt :=
 bA [
  .basic (ag [
   ab a8 (aa (aw (ad 6) (a0 ar)) (aw (a0 cQ) (a0 cc))),
   ab am (a0 cc),
   ab aV (aw (ad 7) (a0 ar)),
   ab bW (aw (ad 8) (a0 ar)),
   ab bP (a0 bn),
   ab aE (a0 bb)
  ]),
  ce,
  .basic (ag [
   ab a8 (a0 cH),
   ab am (a0 cj)
  ]),
  .basic df,
  .basic (ag [
   ab bK (aw (ad 6) (a0 ar)),
   ab bn (a0 cQ),
   ab bb (a0 cc),
   ab bt (a0 cH),
   ab au (a0 cj)
  ]),
  da,
  .basic (ag [
   ab a8 (aw (ad 14) (a0 ar)),
   ab am (a0 ah),
   ab ay (a0 cj),
   ab aW (aw (ad 15) (a0 ar)),
   ab bz (aw (ad 16) (a0 ar)),
   ab bp (aw (ad 17) (a0 ar)),
   ab ef (aa (a0 cZ) (a0 bg))
  ]),
  .basic d0,
  .basic (bN bg bg ah)
 ]
def cP : EStmt:=.seq dI dJ
set_option maxHeartbeats 800000 in
lemma eC {eng : BigIntEngine} {prog : List Instr}
  {M B S aPtr bPtr outPtr base : ℕ} {A B_l : List ℕ} {st : State}
  (hB : 32 ≤ B) (hM4 : B ^ 4+1000 < M) (hstd : StdRegs B st)
  (hS : st.reg ar=S) (hsb : st.reg az=S)
  (hap : st.reg dw=aPtr) (hal : st.reg dE=A.length)
  (hbp : st.reg cH=bPtr) (hbl : st.reg cj=B_l.length)
  (hop : st.reg cZ=outPtr)
  (gB : ∀ a ∈ A,0 < a) (gX : ∀ a ∈ A,a < B) (hF : ∀ b ∈ B_l,b < B)
  (jg : aX st.mem aPtr A) (nB : aX st.mem bPtr B_l)
  (xf : 2*S ≤ aPtr) (x5 : aPtr+A.length ≤ 6*S)
  (rW : 2*S ≤ bPtr) (rR : bPtr+B_l.length ≤ 6*S)
  (rT : 2*S ≤ outPtr) (x7 : outPtr+A.length ≤ 6*S)
  (hdisj_oa : outPtr+A.length ≤ aPtr∨aPtr+A.length ≤ outPtr)
  (hM_S : 20*S+100 < M) (jd : 2*B+10 < M) (hA_S : A.length+10 < S)
  (gf : (a6 A.length+1)*2 ^ a6 A.length+10 < S)
  (gk : (a6 B_l.length+1)*2 ^ a6 B_l.length+10 < S)
  (qM : 160*3 ^ pow3CeilExp (2 ^ a6 A.length)+220 < S)
  (kx : 160*3 ^ pow3CeilExp (2 ^ a6 B_l.length)+220 < S) :
  let hA:=a6 A.length
  let p2A:=2 ^ hA
  let hB_t:=a6 B_l.length
  let p2B:=2 ^ hB_t
  let aOnly:=(A.map (fun a => aF B_l.prod a)).filter (fun x => 1 < x)
  af eng prog M base dI st
   (12+((6*eng.C+150)*(hA+1)*5 ^ pow3CeilExp p2A +
    (6+(12+((6*eng.C+150)*(hB_t+1)*5 ^ pow3CeilExp p2B +
    (40+((6*eng.C+200)*((hA+1)*(hA+4)*5 ^ pow3CeilExp p2A+5 ^ pow3CeilExp p2B) +
    (6+(A.length*((B.log2+2)*(10*((2*B).log2+1)+20)+45)+10))))))))) fun s9 =>
   a5 25 st s9 ∧
   s9.reg bg=aOnly.length∧s9.reg cQ=hA∧s9.reg cc=p2A ∧
   s9.reg bn=hB_t∧s9.reg bb=p2B ∧
   (∀ x,(x < S∨2*S ≤ x)->(x < 6*S∨9*S ≤ x) →
    (x < outPtr∨outPtr+aOnly.length ≤ x)->s9.mem x=st.mem x) ∧
   bC B s9.mem (6*S) A hA ∧
   bC B s9.mem (7*S) B_l hB_t ∧
   aX s9.mem outPtr aOnly:=by
 intro hA p2A hB_t p2B aOnly
 have sY : aOnly.length ≤ A.length:=by
  dsimp only [aOnly];exact le_trans (List.length_filter_le _ _) (by simp)
 have gZ : S+(160*3 ^ pow3CeilExp p2A+220) ≤ 2*S:=by
  calc S+(160*3 ^ pow3CeilExp p2A+220) ≤ S+S:=Nat.add_le_add_left (le_of_lt qM) S
   _ = 2*S:=(two_mul S).symm
 have j9 : S+(160*3 ^ pow3CeilExp p2B+220) ≤ 2*S:=by
  calc S+(160*3 ^ pow3CeilExp p2B+220) ≤ S+S:=Nat.add_le_add_left (le_of_lt kx) S
   _ = 2*S:=(two_mul S).symm
 have jx : S+(40*3 ^ pow3CeilExp p2A+220) ≤ 2*S :=
  le_trans (Nat.add_le_add_left (aR (mR _ (Z : 40 ≤ 160)) 220) S) gZ
 have hH : S+(40*3 ^ pow3CeilExp p2B+220) ≤ 2*S :=
  le_trans (Nat.add_le_add_left (aR (mR _ (Z : 40 ≤ 160)) 220) S) j9
 have fQ : p2A < S:=by
  have h1 : 1*p2A ≤ (hA+1)*p2A:=mR p2A (by omega)
  rw [one_mul] at h1
  exact lt_of_le_of_lt h1 (lt_trans (Nat.lt_add_of_pos_right Z) gf)
 have ga : p2B < S:=by
  have h1 : 1*p2B ≤ (hB_t+1)*p2B:=mR p2B (by omega)
  rw [one_mul] at h1
  exact lt_of_le_of_lt h1 (lt_trans (Nat.lt_add_of_pos_right Z) gk)
 have gF : hA < S:=lt_of_lt_of_le (Nat.lt_of_succ_le (be hA)) (le_of_lt fQ)
 have hW : hB_t < S:=lt_of_lt_of_le (Nat.lt_of_succ_le (be hB_t)) (le_of_lt ga)
 have hZ : (hA+1)*p2A < S:=lt_trans (Nat.lt_add_of_pos_right Z) gf
 have j4 : (hB_t+1)*p2B < S:=lt_trans (Nat.lt_add_of_pos_right Z) gk
 have qr : (hA+1)*2 ^ hA < S:=hZ
 have rb : (hB_t+1)*2 ^ hB_t < S:=j4
 have qC : (a6 A.length+1)*2 ^ a6 A.length < S:=hZ
 have r6 : (a6 B_l.length+1)*2 ^ a6 B_l.length < S:=j4
 dsimp only [dI,bA]
 have ty : ac M (ag [ab aV (aw (ad 6) (a0 ar)),ab a8 (a0 dw),ab am (a0 dE)]) st 12 fun s1 =>
   s1.mem=st.mem∧a5 40 st s1∧s1.reg aV=6*S∧s1.reg a8=aPtr∧s1.reg am=A.length:=by
  dsimp only [ag]
  refine ac.weaken (T:=4+(2+2)) ?_ (by omega) (fun _ h' => h')
  refine ac.seq (a9 (M:=M) (dst:=aV) (v:=6*S) Z Z hstd.z
   (by simp [hS];repeat' apply And.intro <;> omega) (by simp [hS]) (by omega)) ?_
  intro c1 ⟨hmc1,hpt1,hrc1⟩
  have hr1 : a5 40 st c1:=fun r hr => hrc1 r (by omega) (by dsimp only [aV];omega)
  refine ac.seq (a9 (M:=M) (dst:=a8) (v:=aPtr) Z Z
   (by rw [hr1 R_ZERO Z,hstd.z]) (by simp [hr1 dw Z,hap];omega)
   (by simp [hr1 dw Z,hap]) (by omega)) ?_
  intro c2 ⟨hmc2,jA,hrc2⟩
  have hr2 : a5 40 st c2:=hr1.trans (fun r hr => hrc2 r (by omega) (by dsimp only [a8];omega))
  refine ac.weaken (a9 (M:=M) (dst:=am) (v:=A.length) Z Z
   (by rw [hr2 R_ZERO Z,hstd.z]) (by simp [hr2 dE Z,hal];omega)
   (by simp [hr2 dE Z,hal]) (by omega)) (le_refl _) ?_
  intro c3 ⟨hmc3,k5,hrc3⟩
  exact ⟨by rw [hmc3,hmc2,hmc1],hr2.trans (fun r hr => hrc3 r (by omega) (by dsimp only [am];omega)),
   by rw [hrc3 aV Z Z,hrc2 aV Z Z,hpt1],
   by rw [hrc3 a8 Z Z,jA],k5⟩
 refine af.seq (af.ofBasic ty) ?_
 intro s1 ⟨hm1,hr01,hpt1,hC,ma⟩
 refine af.seq (cN (eng:=eng) (prog:=prog) (M:=M) (B:=B) (sb:=S)
  (ptBase:=6*S) (srcPtr:=aPtr) (A:=A) (st:=s1)
  hB hM4 (hr01.std Z hstd) (by rw [hr01 az Z,hsb])
  hpt1 hC ma (by rw [hm1];exact jg) gX
  (Or.inl (by omega))
  (Or.inl (le_trans jx (by omega)))
  (by omega)
  (by omega)
  (lt_of_le_of_lt (aR jx 100) (by omega))) ?_
 intro s2 ⟨hr12,hh2,jI,mr,uG⟩
 have hr02 : a5 40 st s2:=hr01.trans (a5.mono Z hr12)
 have pM : ∀ x,(x < S∨2*S ≤ x)->(x < 6*S∨7*S ≤ x)->s2.mem x=st.mem x:=fun x hsb_x h6 => by
  have h1 : x < S∨S+(40*3 ^ pow3CeilExp p2A+220) ≤ x:=hsb_x.elim Or.inl (fun h' => Or.inr (le_trans jx h'))
  rw [mr x (by rcases h6 with h' | h' <;> omega) h1,hm1]
 have zb : ac M (ag [ab cQ (a0 bP),ab cc (a0 aE)]) s2 6 fun s3 =>
   s3.mem=s2.mem∧a5 26 st s3∧s3.reg cQ=hA∧s3.reg cc=p2A:=by
  dsimp only [ag]
  refine ac.weaken (T:=2+2) ?_ (by omega) (fun _ h' => h')
  refine ac.seq (a9 (M:=M) (dst:=cQ) (v:=hA) Z Z (by rw [hr02 R_ZERO Z,hstd.z])
   (by simp [hh2];exact lt_trans gF (by omega)) (by simp [hh2];rfl) (lt_trans gF (by omega))) ?_
  intro c1 ⟨hmc1,hha1,hrc1⟩
  have hr1 : a5 26 st c1:=(hr02.mono Z).trans (fun r hr => hrc1 r (by omega) (by dsimp only [cQ];omega))
  refine ac.weaken (a9 (M:=M) (dst:=cc) (v:=p2A) Z Z
   (by rw [hr1 R_ZERO Z,hstd.z])
   (by simp [hrc1 aE Z Z,jI];exact lt_trans fQ (by omega))
   (by simp [hrc1 aE Z Z,jI];rfl) (lt_trans fQ (by omega))) (le_refl _) ?_
  intro c2 ⟨hmc2,a0e,hrc2⟩
  exact ⟨by rw [hmc2,hmc1],hr1.trans (fun r hr => hrc2 r (by omega) (by dsimp only [cc];omega)),
   by rw [hrc2 cQ Z Z,hha1],a0e⟩
 refine af.seq (af.ofBasic zb) ?_
 intro s3 ⟨hm23,hr03,hha3,a2p⟩
 have vB : ac M (ag [ab aV (aw (ad 7) (a0 ar)),ab a8 (a0 cH),ab am (a0 cj)]) s3 12 fun s4 =>
   s4.mem=s3.mem∧a5 28 s3 s4∧s4.reg aV=7*S∧s4.reg a8=bPtr∧s4.reg am=B_l.length:=by
  dsimp only [ag]
  refine ac.weaken (T:=4+(2+2)) ?_ (by omega) (fun _ h' => h')
  refine ac.seq (a9 (M:=M) (dst:=aV) (v:=7*S) Z Z (by rw [hr03 R_ZERO Z,hstd.z])
   (by simp [hr03 ar Z,hS];repeat' apply And.intro <;> omega)
   (by simp [hr03 ar Z,hS]) (by omega)) ?_
  intro c1 ⟨hmc1,hpt1,hrc1⟩
  have hr1 : a5 28 s3 c1:=fun r hr => hrc1 r (by omega) (by dsimp only [aV];omega)
  refine ac.seq (a9 (M:=M) (dst:=a8) (v:=bPtr) Z Z
   (by rw [hr1 R_ZERO Z,hr03 R_ZERO Z,hstd.z])
   (by simp [hr1 cH Z,hr03 cH Z,hbp];omega)
   (by simp [hr1 cH Z,hr03 cH Z,hbp]) (by omega)) ?_
  intro c2 ⟨hmc2,jA,hrc2⟩
  have hr2 : a5 28 s3 c2:=hr1.trans (fun r hr => hrc2 r (by omega) (by dsimp only [a8];omega))
  refine ac.weaken (a9 (M:=M) (dst:=am) (v:=B_l.length) Z Z
   (by rw [hr2 R_ZERO Z,hr03 R_ZERO Z,hstd.z])
   (by simp [hr2 cj Z,hr03 cj Z,hbl];omega)
   (by simp [hr2 cj Z,hr03 cj Z,hbl]) (by omega)) (le_refl _) ?_
  intro c3 ⟨hmc3,k5,hrc3⟩
  exact ⟨by rw [hmc3,hmc2,hmc1],hr2.trans (fun r hr => hrc3 r (by omega) (by dsimp only [am];omega)),
   by rw [hrc3 aV Z Z,hrc2 aV Z Z,hpt1],
   by rw [hrc3 a8 Z Z,jA],k5⟩
 refine af.seq (af.ofBasic vB) ?_
 intro s4 ⟨hm34,hr34,hpt4,kN,pB⟩
 have hr04 : a5 26 st s4:=hr03.trans (a5.mono Z hr34)
 have ww : aX s4.mem bPtr B_l:=fun j hj => by
  rw [hm34,hm23,pM (bPtr+j) (Or.inr (by omega)) (Or.inl (by omega))];exact nB j hj
 refine af.seq (cN (eng:=eng) (prog:=prog) (M:=M) (B:=B) (sb:=S)
  (ptBase:=7*S) (srcPtr:=bPtr) (A:=B_l) (st:=s4)
  hB hM4 (hr04.std Z hstd) (by rw [hr04 az Z,hsb])
  hpt4 kN pB ww hF
  (Or.inl (by omega))
  (Or.inl (le_trans hH (by omega)))
  (by omega)
  (by omega)
  (lt_of_le_of_lt (aR hH 100) (by omega))) ?_
 intro s5 ⟨hr45,hhB5,na,ps,ny⟩
 have hr35 : a5 28 s3 s5:=hr34.trans (a5.mono Z hr45)
 have hr05 : a5 26 st s5:=hr03.trans (a5.mono Z hr35)
 have uX : ∀ x,(x < S∨2*S ≤ x)->(x < 6*S∨8*S ≤ x)->s5.mem x=st.mem x:=fun x hsb_x h6 => by
  have h1 : x < S∨S+(40*3 ^ pow3CeilExp p2B+220) ≤ x:=hsb_x.elim Or.inl (fun h' => Or.inr (le_trans hH h'))
  rw [ps x (by rcases h6 with h' | h' <;> omega) h1,hm34,hm23]
  exact pM x hsb_x (by rcases h6 with h' | h' <;> omega)
 have qH : bC B s5.mem (6*S) A hA:=fun l hl u hu => by
  have hseg : ∀ j < 2 ^ l,s5.mem (6*S+l*p2A+u*2 ^ l+j)=s2.mem (6*S+l*p2A+u*2 ^ l+j):=fun j hj => by
   have gj : u*2 ^ l+2 ^ l ≤ p2A:=by
    have hpow : 2 ^ (hA - l)*2 ^ l=p2A:=by dsimp only [p2A];rw [← pow_add,Nat.sub_add_cancel hl]
    calc u*2 ^ l+2 ^ l=(u+1)*2 ^ l:=by ring
     _ ≤ 2 ^ (hA - l)*2 ^ l:=mR _ (by omega)
     _ = p2A:=hpow
   have hlp : (l+1)*p2A ≤ (hA+1)*p2A:=mR p2A (by omega)
   have hlp' : l*p2A+p2A=(l+1)*p2A:=by ring
   have hlt7 : 6*S+l*p2A+u*2 ^ l+j < 7*S:=by
    have hlt_s : l*p2A+u*2 ^ l+j < S:=by
     have : l*p2A+u*2 ^ l+j < (hA+1)*p2A:=by omega
     exact lt_trans this (lt_trans (Nat.lt_add_of_pos_right Z) gf)
    omega
   rw [ps _ (Or.inl hlt7) (Or.inr (le_trans hH (by omega))),hm34,hm23]
  exact ⟨fun j hj => by rw [hseg j hj];exact (uG l hl u hu).1 j hj,(aZ hseg).trans (uG l hl u hu).2⟩
 have hha5 : s5.reg cQ=hA:=by rw [hr35 cQ Z,hha3]
 have vh : s5.reg cc=p2A:=by rw [hr35 cc Z,a2p]
 have hhb_p2_le : hB_t*p2B+p2B=(hB_t+1)*p2B:=by ring
 have kM : hB_t*p2B < S:=by linarith
 have hhb_p2_raw : a6 B_l.length*2 ^ a6 B_l.length < S:=kM
 have uz : ac M (ag [
   ab a8 (aa (aw (ad 7) (a0 ar)) (aw (a0 bP) (a0 aE))),
   ab am (a0 aE),
   ab bn (a0 bP),
   ab bb (a0 aE),
   ab aV (aw (ad 6) (a0 ar)),
   ab bW (aw (ad 8) (a0 ar)),
   ab bP (a0 cQ),
   ab aE (a0 cc)
  ]) s5 40 fun s6 =>
   s6.mem=s5.mem∧a5 28 s5 s6 ∧
   s6.reg a8=7*S+hB_t*p2B∧s6.reg am=p2B ∧
   s6.reg bn=hB_t∧s6.reg bb=p2B ∧
   s6.reg aV=6*S∧s6.reg bW=8*S∧s6.reg bP=hA∧s6.reg aE=p2A:=by
  dsimp only [ag]
  have hstd5:=hr05.std Z hstd
  have hS5 : s5.reg ar=S:=by rw [hr05 ar Z,hS]
  refine ac.weaken (T:=8+(2+(2+(2+(4+(4+(2+2))))))) ?_ (by omega) (fun _ h' => h')
  refine ac.seq (a9 (M:=M) (dst:=a8) (v:=7*S+hB_t*p2B) Z Z hstd5.z
   (by simp [hS5,hhB5,na];refine ⟨⟨by omega,by omega,by omega⟩,⟨lt_trans hW (by omega),lt_trans ga (by omega),lt_trans kM (by omega)⟩,by omega⟩)
   (by simp [hS5,hhB5,na];rfl) (by omega)) ?_
  intro c1 ⟨hmc1,hC,hrc1⟩
  have hr1 : a5 44 s5 c1:=fun r hr => hrc1 r (by omega) (by dsimp only [a8];omega)
  refine ac.seq (a9 (M:=M) (dst:=am) (v:=p2B) Z Z
   (by rw [hr1 R_ZERO Z,hstd5.z]) (by simp [hr1 aE Z,na];exact lt_trans ga (by omega))
   (by simp [hr1 aE Z,na];rfl) (lt_trans ga (by omega))) ?_
  intro c2 ⟨hmc2,mc,hrc2⟩
  have hr2 : a5 44 s5 c2:=hr1.trans (fun r hr => hrc2 r (by omega) (by dsimp only [am];omega))
  have jA : c2.reg a8=7*S+hB_t*p2B:=by rw [hrc2 a8 Z Z,hC]
  refine ac.seq (a9 (M:=M) (dst:=bn) (v:=hB_t) Z Z
   (by rw [hr2 R_ZERO Z,hstd5.z]) (by simp [hr2 bP Z,hhB5];exact lt_trans hW (by omega))
   (by simp [hr2 bP Z,hhB5];rfl) (lt_trans hW (by omega))) ?_
  intro c3 ⟨hmc3,hdh3,hrc3⟩
  have hr3 : a5 29 s5 c3:=(hr2.mono Z).trans (fun r hr => hrc3 r (by omega) (by dsimp only [bn];omega))
  refine ac.seq (a9 (M:=M) (dst:=bb) (v:=p2B) Z Z
   (by rw [hr3 R_ZERO Z,hstd5.z])
   (by simp [hrc3 aE Z Z,hr2 aE Z,na];exact lt_trans ga (by omega))
   (by simp [hrc3 aE Z Z,hr2 aE Z,na];rfl) (lt_trans ga (by omega))) ?_
  intro c4 ⟨hmc4,hdp4,hrc4⟩
  have hr4 : a5 29 s5 c4:=hr3.trans (fun r hr => hrc4 r (by omega) (by dsimp only [bb];omega))
  refine ac.seq (a9 (M:=M) (dst:=aV) (v:=6*S) Z Z
   (by rw [hr4 R_ZERO Z,hstd5.z])
   (by simp [hr4 ar Z,hS5];repeat' apply And.intro <;> omega)
   (by simp [hr4 ar Z,hS5]) (by omega)) ?_
  intro c5 ⟨hmc5,hpt5,hrc5⟩
  have hr5 : a5 29 s5 c5:=hr4.trans (fun r hr => hrc5 r (by omega) (by dsimp only [aV];omega))
  refine ac.seq (a9 (M:=M) (dst:=bW) (v:=8*S) Z Z
   (by rw [hr5 R_ZERO Z,hstd5.z])
   (by simp [hr5 ar Z,hS5];repeat' apply And.intro <;> omega)
   (by simp [hr5 ar Z,hS5]) (by omega)) ?_
  intro c6 ⟨hmc6,hrt6,hrc6⟩
  have hr6 : a5 29 s5 c6:=hr5.trans (fun r hr => hrc6 r (by omega) (by dsimp only [bW];omega))
  refine ac.seq (a9 (M:=M) (dst:=bP) (v:=hA) Z Z
   (by rw [hr6 R_ZERO Z,hstd5.z])
   (by simp [hr6 cQ Z,hha5];exact lt_trans gF (by omega))
   (by simp [hr6 cQ Z,hha5]) (lt_trans gF (by omega))) ?_
  intro c7 ⟨hmc7,hth7,hrc7⟩
  have hr7 : a5 29 s5 c7:=hr6.trans (fun r hr => hrc7 r (by omega) (by dsimp only [bP];omega))
  refine ac.weaken (a9 (M:=M) (dst:=aE) (v:=p2A) Z Z
   (by rw [hr7 R_ZERO Z,hstd5.z])
   (by simp [hr7 cc Z,vh];exact lt_trans fQ (by omega))
   (by simp [hr7 cc Z,vh]) (lt_trans fQ (by omega))) (le_refl _) ?_
  intro c8 ⟨hmc8,htp8,hrc8⟩
  have jc : ∀ r,r=a8∨r=am∨r=bn∨r=bb∨r=aV∨r=bW∨r=bP →
    c8.reg r=c7.reg r:=fun r hr => hrc8 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
   (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  exact ⟨by rw [hmc8,hmc7,hmc6,hmc5,hmc4,hmc3,hmc2,hmc1],
   (hr7.mono Z).trans (fun r hr => hrc8 r (by omega) (by dsimp only [aE];omega)),
   by rw [jc a8 (Or.inl rfl),hrc7 a8 Z Z,hrc6 a8 Z Z,
      hrc5 a8 Z Z,hrc4 a8 Z Z,hrc3 a8 Z Z,jA],
   by rw [jc am (by simp),hrc7 am Z Z,hrc6 am Z Z,
      hrc5 am Z Z,hrc4 am Z Z,hrc3 am Z Z,mc],
   by rw [jc bn (by simp),hrc7 bn Z Z,hrc6 bn Z Z,
      hrc5 bn Z Z,hrc4 bn Z Z,hdh3],
   by rw [jc bb (by simp),hrc7 bb Z Z,hrc6 bb Z Z,
      hrc5 bb Z Z,hdp4],
   by rw [jc aV (by simp),hrc7 aV Z Z,hrc6 aV Z Z,hpt5],
   by rw [jc bW (by simp),hrc7 bW Z Z,hrt6],
   by rw [jc bP (by simp),hth7],htp8⟩
 refine af.seq (af.ofBasic uz) ?_
 intro s6 ⟨hm56,hr56,xm,v1,hdh6,hdp6,hpt6,hrt6,hth6,htp6⟩
 have hr06 : a5 26 st s6:=hr05.trans (a5.mono Z hr56)
 have vP : aN B s6.mem (7*S+hB_t*p2B) p2B:=by
  rw [hm56];have h:=(ny hB_t (le_refl _) 0 (by simp)).1;simpa using h
 have qI : aS B s6.mem (7*S+hB_t*p2B) p2B=B_l.prod:=by
  rw [hm56]
  have h:=(ny hB_t (le_refl _) 0 (by simp)).2
  simp only [zero_mul,Nat.add_zero] at h
  rw [h,dU (aA B_l.length)]
 have pv : (hA+1)*p2A ≤ S:=le_of_lt (lt_trans (Nat.lt_add_of_pos_right Z) gf)
 have pU : (hB_t+1)*p2B ≤ S:=le_of_lt (lt_trans (Nat.lt_add_of_pos_right Z) gk)
 refine af.seq (cX (eng:=eng) (prog:=prog) (M:=M) (B:=B) (sb:=S)
  (ptBase:=6*S) (rtBase:=8*S) (xPtr:=7*S+hB_t*p2B) (xLen:=p2B) (h:=hA)
  (A:=A) (st:=s6)
  hB hM4 (hr06.std Z hstd) (by rw [hr06 az Z,hsb])
  hpt6 hrt6 hth6 htp6 xm v1 gB (by rw [hm56];exact qH) vP
  (Or.inl (by omega))
  (Or.inl (le_trans gZ (by omega)))
  (Or.inl (le_trans gZ (by omega)))
  (Or.inl (le_trans gZ (by omega)))
  (by omega) (by omega) (by omega) (lt_of_le_of_lt (aR gZ 100) (by omega))) ?_
 intro s7 ⟨hr67,mt,tL⟩
 rw [qI] at tL
 have hr07 : a5 26 st s7:=hr06.trans (a5.mono Z hr67)
 have qe : ∀ x,(x < S∨2*S ≤ x)->(x < 6*S∨9*S ≤ x)->s7.mem x=st.mem x:=fun x hsb_x h6 => by
  have h1 : x < S∨S+(160*3 ^ pow3CeilExp p2A+220) ≤ x:=hsb_x.elim Or.inl (fun h' => Or.inr (le_trans gZ h'))
  rw [mt x (by rcases h6 with h' | h' <;> omega) h1,hm56]
  exact uX x hsb_x (by rcases h6 with h' | h' <;> omega)
 have v6 : ac M (ag [aC bg 0,ab a8 (a0 dw),ab am (a0 dE)]) s7 6 fun s8 =>
   s8.mem=s7.mem∧a5 25 st s8 ∧
   (∀ r < 44,r≠bg->s8.reg r=s7.reg r) ∧
   s8.reg bg=0∧s8.reg a8=aPtr∧s8.reg am=A.length:=by
  dsimp only [ag]
  refine ac.weaken (T:=1+(2+2)) ?_ (by omega) (fun _ h' => h')
  have hc1 : ac M (aC bg 0) s7 1 fun c1 =>
    c1.mem=s7.mem∧(∀ r < 44,r≠bg->c1.reg r=s7.reg r)∧c1.reg bg=0 :=
   ⟨{ s7 with reg:=update s7.reg bg (0 % M) },1,Eval.const bg 0 s7,le_refl _,rfl,
    fun r _ hne => by simp [uN hne],by simp [mLt (by omega : 0 < M)]⟩
  refine ac.seq hc1 ?_
  intro c1 ⟨hmc1,hrc1,hol1⟩
  have hr0c1 : a5 25 st c1:=(hr07.mono Z).trans (fun r hr => hrc1 r (by omega) (by dsimp only [bg];omega))
  refine ac.seq (a9 (M:=M) (dst:=a8) (v:=aPtr) Z Z
   (by rw [hr0c1 R_ZERO Z,hstd.z]) (by simp [hr0c1 dw Z,hap];omega)
   (by simp [hr0c1 dw Z,hap]) (by omega)) ?_
  intro c2 ⟨hmc2,jA,hrc2⟩
  have hr0c2 : a5 25 st c2:=hr0c1.trans (fun r hr => hrc2 r (by omega) (by dsimp only [a8];omega))
  refine ac.weaken (a9 (M:=M) (dst:=am) (v:=A.length) Z Z
   (by rw [hr0c2 R_ZERO Z,hstd.z]) (by simp [hr0c2 dE Z,hal];omega)
   (by simp [hr0c2 dE Z,hal]) (by omega)) (le_refl _) ?_
  intro c3 ⟨hmc3,k5,hrc3⟩
  exact ⟨by rw [hmc3,hmc2,hmc1],hr0c2.trans (fun r hr => hrc3 r (by omega) (by dsimp only [am];omega)),
   fun r hr hne => by rw [hrc3 r (by omega) (by dsimp only [am];omega),hrc2 r (by omega) (by dsimp only [a8];omega),hrc1 r hr hne],
   by rw [hrc3 bg Z Z,hrc2 bg Z Z,hol1],
   by rw [hrc3 a8 Z Z,jA],k5⟩
 refine af.seq (af.ofBasic v6) ?_
 intro s8 ⟨hm78,hr08,hr78,hol8,a2c,a0s⟩
 have w7 : aX s8.mem aPtr A:=fun i hi => by
  rw [hm78,qe (aPtr+i) (Or.inr (by omega)) (Or.inl (by omega))];exact jg i hi
 have zf : ∀ i < A.length,s8.mem (8*S+i)=B_l.prod % A.getD i 0:=fun i hi => by
  rw [hm78]
  have a0A : i < 2 ^ hA:=lt_of_lt_of_le hi (aA A.length)
  have h0:=(tL 0 (Nat.zero_le _) i (by simpa using a0A)).2
  simp only [zero_mul,Nat.add_zero,pow_zero,mul_one,aS,Finset.sum_range_one,aY] at h0
  rwa [cx A i hi] at h0
 refine af.weaken (af.ofBasic (dF (M:=M) (B:=B) (S:=S)
  (srcPtr:=aPtr) (outPtr:=outPtr) (olOld:=0) (X:=B_l.prod) (L:=A) (st:=s8)
  (hr08.std Z hstd) (by rw [hr08 ar Z,hS]) a2c a0s
  (by rw [hr08 cZ Z,hop]) hol8 w7 zf
  (fun a ha => ⟨gB a ha,gX a ha⟩)
  (hdisj_oa.elim (fun h' => Or.inl (by omega)) (fun h' => Or.inr (by omega)))
  (Or.inl (by omega)) (by omega) (by omega) hM_S (by omega) jd)) (le_refl _) ?_
 intro s9 ⟨hr89,hol9,jf,hD⟩
 simp only [Nat.zero_add] at hol9 jf hD
 change bs outPtr (outPtr+aOnly.length) s8 s9 at jf
 have hr69 : ∀ r < 44,r≠bg->s9.reg r=s6.reg r:=fun r hr hne => by
  rw [hr89 r (by omega) hne,hr78 r hr hne,hr67 r hr]
 refine ⟨hr08.trans (fun r hr => hr89 r (by omega) (by dsimp only [bg];omega)),hol9,
  by rw [hr69 cQ Z Z,hr56 cQ Z,hha5],
  by rw [hr69 cc Z Z,hr56 cc Z,vh],
  by rw [hr69 bn Z Z,hdh6],
  by rw [hr69 bb Z Z,hdp6],
  fun x hsb_x h6 ho => by rw [jf x ho,hm78];exact qe x hsb_x h6,
  ?_,?_,hD⟩
 .
  intro l hl u hu
  have hseg : ∀ j < 2 ^ l,s9.mem (6*S+l*p2A+u*2 ^ l+j)=s5.mem (6*S+l*p2A+u*2 ^ l+j):=fun j hj => by
   have gj : u*2 ^ l+2 ^ l ≤ p2A:=by
    have hpow : 2 ^ (hA - l)*2 ^ l=p2A:=by dsimp only [p2A];rw [← pow_add,Nat.sub_add_cancel hl]
    calc u*2 ^ l+2 ^ l=(u+1)*2 ^ l:=by ring
     _ ≤ 2 ^ (hA - l)*2 ^ l:=mR _ (by omega)
     _ = p2A:=hpow
   have hlp : (l+1)*p2A ≤ (hA+1)*p2A:=mR p2A (by omega)
   have hlp' : l*p2A+p2A=(l+1)*p2A:=by ring
   rw [jf _ (Or.inr (by omega)),hm78,
    mt _ (Or.inl (by omega)) (Or.inr (le_trans gZ (by omega))),hm56]
  exact ⟨fun j hj => by rw [hseg j hj];exact (qH l hl u hu).1 j hj,(aZ hseg).trans (qH l hl u hu).2⟩
 .
  intro l hl u hu
  have hseg : ∀ j < 2 ^ l,s9.mem (7*S+l*p2B+u*2 ^ l+j)=s5.mem (7*S+l*p2B+u*2 ^ l+j):=fun j hj => by
   have gj : u*2 ^ l+2 ^ l ≤ p2B:=by
    have hpow : 2 ^ (hB_t - l)*2 ^ l=p2B:=by dsimp only [p2B];rw [← pow_add,Nat.sub_add_cancel hl]
    calc u*2 ^ l+2 ^ l=(u+1)*2 ^ l:=by ring
     _ ≤ 2 ^ (hB_t - l)*2 ^ l:=mR _ (by omega)
     _ = p2B:=hpow
   have hlp : (l+1)*p2B ≤ (hB_t+1)*p2B:=mR p2B (by omega)
   have hlp' : l*p2B+p2B=(l+1)*p2B:=by ring
   rw [jf _ (Or.inr (by omega)),hm78,
    mt _ (Or.inl (by omega)) (Or.inr (le_trans gZ (by omega))),hm56]
  exact ⟨fun j hj => by rw [hseg j hj];exact (ny l hl u hu).1 j hj,(aZ hseg).trans (ny l hl u hu).2⟩
set_option maxHeartbeats 800000 in
lemma ex {eng : BigIntEngine} {prog : List Instr}
  {M B S bPtr outPtr ol1 szCap base : ℕ} {A B_l : List ℕ} {s9 : State}
  (hB : 32 ≤ B) (hM4 : B ^ 4+1000 < M) (hstd : StdRegs B s9)
  (hS : s9.reg ar=S) (hsb : s9.reg az=S)
  (hbp : s9.reg cH=bPtr) (hbl : s9.reg cj=B_l.length)
  (hop : s9.reg cZ=outPtr) (hol : s9.reg bg=ol1)
  (hha9 : s9.reg cQ=a6 A.length) (m7 : s9.reg cc=2 ^ a6 A.length)
  (hdh9 : s9.reg bn=a6 B_l.length) (hdp9 : s9.reg bb=2 ^ a6 B_l.length)
  (gX : ∀ a ∈ A,a < B) (ja : ∀ b ∈ B_l,0 < b) (hF : ∀ b ∈ B_l,b < B)
  (ks : bC B s9.mem (6*S) A (a6 A.length))
  (rf : bC B s9.mem (7*S) B_l (a6 B_l.length))
  (pb : aX s9.mem bPtr B_l)
  (k8 : 1 ≤ szCap) (q6 : B_l.length ≤ szCap)
  (fT : ∀ lvl ≤ a6 A.length,(ap A B_l (a6 A.length) lvl).length ≤ szCap)
  (rW : 2*S ≤ bPtr) (rR : bPtr+B_l.length ≤ 6*S)
  (rT : 2*S ≤ outPtr) (x7 : outPtr+ol1+B_l.length+(an A B_l).length ≤ 6*S)
  (hdisj_ob : outPtr+ol1+B_l.length ≤ bPtr∨bPtr+B_l.length ≤ outPtr+ol1)
  (hM_S : 20*S+100 < M) (jd : 2*B+10 < M) (nY : 4*szCap+10 < S)
  (gf : (a6 A.length+1)*2 ^ a6 A.length+10 < S)
  (gk : (a6 B_l.length+1)*2 ^ a6 B_l.length+10 < S)
  (gE : (a6 (szCap+1)+1)*2 ^ a6 (szCap+1)+10 < S)
  (kx : 160*3 ^ pow3CeilExp (2 ^ a6 B_l.length)+220 < S)
  (j0 : 160*3 ^ pow3CeilExp (2 ^ a6 (szCap+1))+220 < S) :
  let hA:=a6 A.length
  let p2A:=2 ^ hA
  let hB_t:=a6 B_l.length
  let p2B:=2 ^ hB_t
  let fO:=a6 (szCap+1)
  let bOnly:=(B_l.map (fun b => aF A.prod b)).filter (fun x => 1 < x)
  let shared:=(List.range B_l.length).flatMap (a7 (an A B_l))
  af eng prog M base dJ s9
   (32+((6*eng.C+200)*((hB_t+1)*(hB_t+4)*5 ^ pow3CeilExp p2B+5 ^ pow3CeilExp p2A) +
    (6+((B_l.length*((B.log2+2)*(10*((2*B).log2+1)+20)+45)+10) +
    (16+(((36*eng.C+1200)*(hA+1)*((fO+1)*(fO+4)*5 ^ pow3CeilExp (6*szCap)+5 ^ pow3CeilExp p2A) +
    (hA+1)*(szCap+B_l.length+1)*(20*((2*B).log2+1)+400)) +
    (32+((65*(B_l.length+(an A B_l).length)+40)+1)))))))) fun s18 =>
   a5 25 s9 s18 ∧
   s18.reg bg=ol1+bOnly.length+(an A B_l).length ∧
   (∀ x,(x < S∨2*S ≤ x)->(x < 8*S∨18*S ≤ x) →
    (x < outPtr+ol1∨outPtr+ol1+bOnly.length+(an A B_l).length ≤ x)->s18.mem x=s9.mem x) ∧
   aX s18.mem (outPtr+ol1) bOnly ∧
   aX s18.mem (outPtr+ol1+bOnly.length) shared:=by
 intro hA p2A hB_t p2B fO bOnly shared
 have sR : bOnly.length ≤ B_l.length:=by
  dsimp only [bOnly];exact le_trans (List.length_filter_le _ _) (by simp)
 have jZ : (an A B_l).length ≤ szCap:=by
  rw [← bw (aA A.length),List.length_map]
  exact le_trans (List.length_filter_le _ _) (fT 0 (Nat.zero_le _))
 have j9 : S+(160*3 ^ pow3CeilExp p2B+220) ≤ 2*S:=by
  calc S+(160*3 ^ pow3CeilExp p2B+220) ≤ S+S:=Nat.add_le_add_left (le_of_lt kx) S
   _ = 2*S:=(two_mul S).symm
 have fQ : p2A < S:=by
  have h1 : 1*p2A ≤ (hA+1)*p2A:=mR p2A (by omega)
  rw [one_mul] at h1
  exact lt_of_le_of_lt h1 (lt_trans (Nat.lt_add_of_pos_right Z) gf)
 have ga : p2B < S:=by
  have h1 : 1*p2B ≤ (hB_t+1)*p2B:=mR p2B (by omega)
  rw [one_mul] at h1
  exact lt_of_le_of_lt h1 (lt_trans (Nat.lt_add_of_pos_right Z) gk)
 have gF : hA < S:=lt_of_lt_of_le (Nat.lt_of_succ_le (be hA)) (le_of_lt fQ)
 have hW : hB_t < S:=lt_of_lt_of_le (Nat.lt_of_succ_le (be hB_t)) (le_of_lt ga)
 have hZ : (hA+1)*p2A < S:=lt_trans (Nat.lt_add_of_pos_right Z) gf
 have j4 : (hB_t+1)*p2B < S:=lt_trans (Nat.lt_add_of_pos_right Z) gk
 have qr : (hA+1)*2 ^ hA < S:=hZ
 have rb : (hB_t+1)*2 ^ hB_t < S:=j4
 have qC : (a6 A.length+1)*2 ^ a6 A.length < S:=hZ
 have r6 : (a6 B_l.length+1)*2 ^ a6 B_l.length < S:=j4
 have pv : (hA+1)*p2A ≤ S:=le_of_lt (lt_trans (Nat.lt_add_of_pos_right Z) gf)
 have pU : (hB_t+1)*p2B ≤ S:=le_of_lt (lt_trans (Nat.lt_add_of_pos_right Z) gk)
 have hha_p2_le : hA*p2A+p2A=(hA+1)*p2A:=by ring
 have sQ : hA*p2A < S:=by linarith
 have hha_p2_raw : a6 A.length*2 ^ a6 A.length < S:=sQ
 dsimp only [dJ,bA]
 have a0t : ac M (ag [
   ab a8 (aa (aw (ad 6) (a0 ar)) (aw (a0 cQ) (a0 cc))),
   ab am (a0 cc),
   ab aV (aw (ad 7) (a0 ar)),
   ab bW (aw (ad 8) (a0 ar)),
   ab bP (a0 bn),
   ab aE (a0 bb)
  ]) s9 32 fun s10 =>
   s10.mem=s9.mem∧a5 28 s9 s10 ∧
   s10.reg a8=6*S+hA*p2A∧s10.reg am=p2A ∧
   s10.reg aV=7*S∧s10.reg bW=8*S∧s10.reg bP=hB_t∧s10.reg aE=p2B:=by
  dsimp only [ag]
  refine ac.weaken (T:=8+(2+(4+(4+(2+2))))) ?_ (by omega) (fun _ h' => h')
  refine ac.seq (a9 (M:=M) (dst:=a8) (v:=6*S+hA*p2A) Z Z hstd.z
   (by simp [hS,hha9,m7];refine ⟨⟨by omega,by omega,by omega⟩,⟨lt_trans gF (by omega),lt_trans fQ (by omega),by omega⟩,by omega⟩)
   (by simp [hS,hha9,m7];rfl) (by omega)) ?_
  intro c1 ⟨hmc1,hC,hrc1⟩
  have hr1 : a5 40 s9 c1:=fun r hr => hrc1 r (by omega) (by dsimp only [a8];omega)
  refine ac.seq (a9 (M:=M) (dst:=am) (v:=p2A) Z Z
   (by rw [hr1 R_ZERO Z,hstd.z]) (by simp [hr1 cc Z,m7];exact lt_trans fQ (by omega))
   (by simp [hr1 cc Z,m7];rfl) (lt_trans fQ (by omega))) ?_
  intro c2 ⟨hmc2,mc,hrc2⟩
  have hr2 : a5 40 s9 c2:=hr1.trans (fun r hr => hrc2 r (by omega) (by dsimp only [am];omega))
  refine ac.seq (a9 (M:=M) (dst:=aV) (v:=7*S) Z Z
   (by rw [hr2 R_ZERO Z,hstd.z])
   (by simp [hr2 ar Z,hS];repeat' apply And.intro <;> omega)
   (by simp [hr2 ar Z,hS]) (by omega)) ?_
  intro c3 ⟨hmc3,hpt3,hrc3⟩
  have hr3 : a5 40 s9 c3:=hr2.trans (fun r hr => hrc3 r (by omega) (by dsimp only [aV];omega))
  refine ac.seq (a9 (M:=M) (dst:=bW) (v:=8*S) Z Z
   (by rw [hr3 R_ZERO Z,hstd.z])
   (by simp [hr3 ar Z,hS];repeat' apply And.intro <;> omega)
   (by simp [hr3 ar Z,hS]) (by omega)) ?_
  intro c4 ⟨hmc4,hrt4,hrc4⟩
  have hr4 : a5 40 s9 c4:=hr3.trans (fun r hr => hrc4 r (by omega) (by dsimp only [bW];omega))
  refine ac.seq (a9 (M:=M) (dst:=bP) (v:=hB_t) Z Z
   (by rw [hr4 R_ZERO Z,hstd.z]) (by simp [hr4 bn Z,hdh9];exact lt_trans hW (by omega))
   (by simp [hr4 bn Z,hdh9];rfl) (lt_trans hW (by omega))) ?_
  intro c5 ⟨hmc5,hth5,hrc5⟩
  have hr5 : a5 40 s9 c5:=hr4.trans (fun r hr => hrc5 r (by omega) (by dsimp only [bP];omega))
  refine ac.weaken (a9 (M:=M) (dst:=aE) (v:=p2B) Z Z
   (by rw [hr5 R_ZERO Z,hstd.z]) (by simp [hr5 bb Z,hdp9];exact lt_trans ga (by omega))
   (by simp [hr5 bb Z,hdp9];rfl) (lt_trans ga (by omega))) (le_refl _) ?_
  intro c6 ⟨hmc6,htp6,hrc6⟩
  exact ⟨by rw [hmc6,hmc5,hmc4,hmc3,hmc2,hmc1],
   (hr5.mono Z).trans (fun r hr => hrc6 r (by omega) (by dsimp only [aE];omega)),
   by rw [hrc6 a8 Z Z,hrc5 a8 Z Z,hrc4 a8 Z Z,
      hrc3 a8 Z Z,hrc2 a8 Z Z,hC],
   by rw [hrc6 am Z Z,hrc5 am Z Z,hrc4 am Z Z,
      hrc3 am Z Z,mc],
   by rw [hrc6 aV Z Z,hrc5 aV Z Z,hrc4 aV Z Z,hpt3],
   by rw [hrc6 bW Z Z,hrc5 bW Z Z,hrt4],
   by rw [hrc6 bP Z Z,hth5],htp6⟩
 refine af.seq (af.ofBasic a0t) ?_
 intro s10 ⟨rB,hr910,qS,yL,a2w,a25,a2n,a0G⟩
 have tr : aN B s10.mem (6*S+hA*p2A) p2A:=by
  rw [rB];have h:=(ks hA (le_refl _) 0 (by simp)).1;simpa using h
 have qV : aS B s10.mem (6*S+hA*p2A) p2A=A.prod:=by
  rw [rB]
  have h:=(ks hA (le_refl _) 0 (by simp)).2
  simp only [zero_mul,Nat.add_zero] at h
  rw [h,dU (aA A.length)]
 refine af.seq (cX (eng:=eng) (prog:=prog) (M:=M) (B:=B) (sb:=S)
  (ptBase:=7*S) (rtBase:=8*S) (xPtr:=6*S+hA*p2A) (xLen:=p2A) (h:=hB_t)
  (A:=B_l) (st:=s10)
  hB hM4 (hr910.std Z hstd) (by rw [hr910 az Z,hsb])
  a2w a25 a2n a0G qS yL ja (by rw [rB];exact rf) tr
  (Or.inl (by omega))
  (Or.inl (le_trans j9 (by omega)))
  (Or.inl (le_trans j9 (by omega)))
  (Or.inl (le_trans j9 (by omega)))
  (by omega) (by omega) (by omega) (lt_of_le_of_lt (aR j9 100) (by omega))) ?_
 intro s11 ⟨yD,qg,sp⟩
 rw [qV] at sp
 have hr911 : a5 28 s9 s11:=hr910.trans (a5.mono Z yD)
 have kv : ∀ x,(x < S∨2*S ≤ x)->(x < 8*S∨9*S ≤ x)->s11.mem x=s9.mem x:=fun x hsb_x h8 => by
  have h1 : x < S∨S+(160*3 ^ pow3CeilExp p2B+220) ≤ x:=hsb_x.elim Or.inl (fun h' => Or.inr (le_trans j9 h'))
  rw [qg x (by rcases h8 with h' | h' <;> omega) h1,rB]
 have uW : ac M (ag [ab a8 (a0 cH),ab am (a0 cj)]) s11 6 fun s12 =>
   s12.mem=s11.mem∧a5 28 s11 s12∧s12.reg a8=bPtr∧s12.reg am=B_l.length:=by
  dsimp only [ag]
  refine ac.weaken (T:=2+2) ?_ (by omega) (fun _ h' => h')
  refine ac.seq (a9 (M:=M) (dst:=a8) (v:=bPtr) Z Z (by rw [hr911 R_ZERO Z,hstd.z])
   (by simp [hr911 cH Z,hbp];omega) (by simp [hr911 cH Z,hbp]) (by omega)) ?_
  intro c1 ⟨hmc1,hC,hrc1⟩
  have hr1 : a5 28 s11 c1:=fun r hr => hrc1 r (by omega) (by dsimp only [a8];omega)
  refine ac.weaken (a9 (M:=M) (dst:=am) (v:=B_l.length) Z Z
   (by rw [hr1 R_ZERO Z,hr911 R_ZERO Z,hstd.z])
   (by simp [hr1 cj Z,hr911 cj Z,hbl];omega)
   (by simp [hr1 cj Z,hr911 cj Z,hbl]) (by omega)) (le_refl _) ?_
  intro c2 ⟨hmc2,mc,hrc2⟩
  exact ⟨by rw [hmc2,hmc1],hr1.trans (fun r hr => hrc2 r (by omega) (by dsimp only [am];omega)),
   by rw [hrc2 a8 Z Z,hC],mc⟩
 refine af.seq (af.ofBasic uW) ?_
 intro s12 ⟨nz,zK,xX,qn⟩
 have hr912 : a5 28 s9 s12:=hr911.trans zK
 have pH : aX s12.mem bPtr B_l:=fun j hj => by
  rw [nz,kv (bPtr+j) (Or.inr (by omega)) (Or.inl (by omega))]
  exact pb j hj
 have wN : ∀ j < B_l.length,s12.mem (8*S+j)=A.prod % B_l.getD j 0:=fun j hj => by
  rw [nz]
  have a06 : j < 2 ^ hB_t:=lt_of_lt_of_le hj (aA B_l.length)
  have h0:=(sp 0 (Nat.zero_le _) j (by simpa using a06)).2
  simp only [zero_mul,Nat.add_zero,pow_zero,mul_one,aS,Finset.sum_range_one,aY] at h0
  rwa [cx B_l j hj] at h0
 refine af.seq (af.ofBasic (dF (M:=M) (B:=B) (S:=S)
  (srcPtr:=bPtr) (outPtr:=outPtr) (olOld:=ol1) (X:=A.prod) (L:=B_l) (st:=s12)
  (hr912.std Z hstd) (by rw [hr912 ar Z,hS]) xX qn
  (by rw [hr912 cZ Z,hop]) (by rw [hr912 bg Z,hol])
  pH wN (fun b hb => ⟨ja b hb,hF b hb⟩)
  hdisj_ob (Or.inl (by omega)) (by omega) (by omega) hM_S (by omega) jd)) ?_
 intro s13 ⟨r7,a2y,jb,pn⟩
 change bs (outPtr+ol1) (outPtr+ol1+bOnly.length) s12 s13 at jb
 have hr913 : a5 25 s9 s13:=(hr912.mono Z).trans (fun r hr => r7 r (by omega) (by dsimp only [bg];omega))
 have xa : s13.reg cQ=hA:=by rw [r7 cQ Z Z,hr912 cQ Z,hha9]
 have vI : s13.reg cc=p2A:=by rw [r7 cc Z Z,hr912 cc Z,m7]
 have a1z : ac M (ag [
   ab bK (aw (ad 6) (a0 ar)),
   ab bn (a0 cQ),
   ab bb (a0 cc),
   ab bt (a0 cH),
   ab au (a0 cj)
  ]) s13 16 fun s14 =>
   s14.mem=s13.mem∧a5 28 s13 s14 ∧
   s14.reg bK=6*S∧s14.reg bn=hA∧s14.reg bb=p2A ∧
   s14.reg bt=bPtr∧s14.reg au=B_l.length:=by
  dsimp only [ag]
  have hstd13:=hr913.std Z hstd
  refine ac.weaken (T:=4+(2+(2+(2+2)))) ?_ (by omega) (fun _ h' => h')
  refine ac.seq (a9 (M:=M) (dst:=bK) (v:=6*S) Z Z hstd13.z
   (by simp [hr913 ar Z,hS];repeat' apply And.intro <;> omega)
   (by simp [hr913 ar Z,hS]) (by omega)) ?_
  intro c1 ⟨hmc1,hpt1,hrc1⟩
  have hr1 : a5 28 s13 c1:=fun r hr => hrc1 r (by omega) (by dsimp only [bK];omega)
  refine ac.seq (a9 (M:=M) (dst:=bn) (v:=hA) Z Z
   (by rw [hr1 R_ZERO Z,hstd13.z]) (by simp [hr1 cQ Z,xa];exact lt_trans gF (by omega))
   (by simp [hr1 cQ Z,xa]) (lt_trans gF (by omega))) ?_
  intro c2 ⟨hmc2,hh2,hrc2⟩
  have hr2 : a5 28 s13 c2:=hr1.trans (fun r hr => hrc2 r (by omega) (by dsimp only [bn];omega))
  refine ac.seq (a9 (M:=M) (dst:=bb) (v:=p2A) Z Z
   (by rw [hr2 R_ZERO Z,hstd13.z]) (by simp [hr2 cc Z,vI];exact lt_trans fQ (by omega))
   (by simp [hr2 cc Z,vI]) (lt_trans fQ (by omega))) ?_
  intro c3 ⟨hmc3,q8,hrc3⟩
  have hr3 : a5 28 s13 c3:=hr2.trans (fun r hr => hrc3 r (by omega) (by dsimp only [bb];omega))
  refine ac.seq (a9 (M:=M) (dst:=bt) (v:=bPtr) Z Z
   (by rw [hr3 R_ZERO Z,hstd13.z]) (by simp [hr3 cH Z,hr913 cH Z,hbp];omega)
   (by simp [hr3 cH Z,hr913 cH Z,hbp]) (by omega)) ?_
  intro c4 ⟨hmc4,hqp4,hrc4⟩
  have hr4 : a5 28 s13 c4:=hr3.trans (fun r hr => hrc4 r (by omega) (by dsimp only [bt];omega))
  refine ac.weaken (a9 (M:=M) (dst:=au) (v:=B_l.length) Z Z
   (by rw [hr4 R_ZERO Z,hstd13.z]) (by simp [hr4 cj Z,hr913 cj Z,hbl];omega)
   (by simp [hr4 cj Z,hr913 cj Z,hbl]) (by omega)) (le_refl _) ?_
  intro c5 ⟨hmc5,vE,hrc5⟩
  exact ⟨by rw [hmc5,hmc4,hmc3,hmc2,hmc1],hr4.trans (fun r hr => hrc5 r (by omega) (by dsimp only [au];omega)),
   by rw [hrc5 bK Z Z,hrc4 bK Z Z,hrc3 bK Z Z,hrc2 bK Z Z,hpt1],
   by rw [hrc5 bn Z Z,hrc4 bn Z Z,hrc3 bn Z Z,hh2],
   by rw [hrc5 bb Z Z,hrc4 bb Z Z,q8],
   by rw [hrc5 bt Z Z,hqp4],vE⟩
 refine af.seq (af.ofBasic a1z) ?_
 intro s14 ⟨nG,hr1314,a0x,hh14,xZ,a0B,yZ⟩
 have hr914 : a5 25 s9 s14:=hr913.trans (a5.mono Z hr1314)
 have wE : bC B s14.mem (6*S) A hA:=fun l hl u hu => by
  have hseg : ∀ j < 2 ^ l,s14.mem (6*S+l*p2A+u*2 ^ l+j)=s9.mem (6*S+l*p2A+u*2 ^ l+j):=fun j hj => by
   have gj : u*2 ^ l+2 ^ l ≤ p2A:=by
    have hpow : 2 ^ (hA - l)*2 ^ l=p2A:=by dsimp only [p2A];rw [← pow_add,Nat.sub_add_cancel hl]
    calc u*2 ^ l+2 ^ l=(u+1)*2 ^ l:=by ring
     _ ≤ 2 ^ (hA - l)*2 ^ l:=mR _ (by omega)
     _ = p2A:=hpow
   have hlp : (l+1)*p2A ≤ (hA+1)*p2A:=mR p2A (by omega)
   have hlp' : l*p2A+p2A=(l+1)*p2A:=by ring
   rw [nG,jb _ (Or.inr (by omega)),nz,kv _ (Or.inr (by omega)) (Or.inl (by omega))]
  exact ⟨fun j hj => by rw [hseg j hj];exact (ks l hl u hu).1 j hj,(aZ hseg).trans (ks l hl u hu).2⟩
 have uK : aX s14.mem bPtr B_l:=fun j hj => by
  rw [nG,jb (bPtr+j) (hdisj_ob.elim (fun h' => Or.inr (by omega)) (fun h' => Or.inl (by omega)))]
  exact pH j hj
 refine af.seq (du (eng:=eng) (prog:=prog) (M:=M) (B:=B) (S:=S)
  (ptA:=6*S) (hA:=hA) (qPtr:=bPtr) (actCap:=szCap) (A:=A) (Q:=B_l) (st:=s14)
  hB hM4 (hr914.std Z hstd) (by rw [hr914 ar Z,hS]) (by rw [hr914 az Z,hsb])
  a0x hh14 xZ a0B yZ (aA A.length) gX hF wE uK fT
  (by omega) (by omega) (by omega) (Or.inr (by omega)) hM_S (by omega) nY gE j0) ?_
 intro s15 ⟨yG,qZ,mn,wB⟩
 have ub : a5 28 s13 s15:=hr1314.trans yG
 have hr915 : a5 25 s9 s15:=hr913.trans (a5.mono Z ub)
 have tq : s15.reg bg=ol1+bOnly.length:=by rw [ub bg Z,a2y]
 have zW : ac M (ag [
   ab a8 (aw (ad 14) (a0 ar)),
   ab am (a0 ah),
   ab ay (a0 cj),
   ab aW (aw (ad 15) (a0 ar)),
   ab bz (aw (ad 16) (a0 ar)),
   ab bp (aw (ad 17) (a0 ar)),
   ab ef (aa (a0 cZ) (a0 bg))
  ]) s15 32 fun s16 =>
   s16.mem=s15.mem∧a5 40 s15 s16 ∧
   s16.reg a8=14*S∧s16.reg am=(an A B_l).length∧s16.reg ay=B_l.length ∧
   s16.reg aW=15*S∧s16.reg bz=16*S∧s16.reg bp=17*S ∧
   s16.reg ef=outPtr+(ol1+bOnly.length):=by
  dsimp only [ag]
  have hstd15:=hr915.std Z hstd
  have hS15 : s15.reg ar=S:=by rw [hr915 ar Z,hS]
  refine ac.weaken (T:=4+(2+(2+(4+(4+(4+4)))))) ?_ (by omega) (fun _ h' => h')
  refine ac.seq (a9 (M:=M) (dst:=a8) (v:=14*S) Z Z hstd15.z
   (by simp [hS15];repeat' apply And.intro <;> omega) (by simp [hS15]) (by omega)) ?_
  intro c1 ⟨hmc1,h0_1,hrc1⟩
  have hr1 : a5 52 s15 c1:=fun r hr => hrc1 r (by omega) (by dsimp only [a8];omega)
  refine ac.seq (a9 (M:=M) (dst:=am) (v:=(an A B_l).length) Z Z
   (by rw [hr1 R_ZERO Z,hstd15.z]) (by simp [hr1 ah Z,qZ];omega)
   (by simp [hr1 ah Z,qZ]) (by omega)) ?_
  intro c2 ⟨hmc2,h1_2,hrc2⟩
  have hr2 : a5 52 s15 c2:=hr1.trans (fun r hr => hrc2 r (by omega) (by dsimp only [am];omega))
  refine ac.seq (a9 (M:=M) (dst:=ay) (v:=B_l.length) Z Z
   (by rw [hr2 R_ZERO Z,hstd15.z]) (by simp [hr2 cj Z,hr915 cj Z,hbl];omega)
   (by simp [hr2 cj Z,hr915 cj Z,hbl]) (by omega)) ?_
  intro c3 ⟨hmc3,h2_3,hrc3⟩
  have hr3 : a5 52 s15 c3:=hr2.trans (fun r hr => hrc3 r (by omega) (by dsimp only [ay];omega))
  refine ac.seq (a9 (M:=M) (dst:=aW) (v:=15*S) Z Z
   (by rw [hr3 R_ZERO Z,hstd15.z]) (by simp [hr3 ar Z,hS15];repeat' apply And.intro <;> omega)
   (by simp [hr3 ar Z,hS15]) (by omega)) ?_
  intro c4 ⟨hmc4,h3_4,hrc4⟩
  have hr4 : a5 52 s15 c4:=hr3.trans (fun r hr => hrc4 r (by omega) (by dsimp only [aW];omega))
  refine ac.seq (a9 (M:=M) (dst:=bz) (v:=16*S) Z Z
   (by rw [hr4 R_ZERO Z,hstd15.z]) (by simp [hr4 ar Z,hS15];repeat' apply And.intro <;> omega)
   (by simp [hr4 ar Z,hS15]) (by omega)) ?_
  intro c5 ⟨hmc5,h4_5,hrc5⟩
  have hr5 : a5 52 s15 c5:=hr4.trans (fun r hr => hrc5 r (by omega) (by dsimp only [bz];omega))
  refine ac.seq (a9 (M:=M) (dst:=bp) (v:=17*S) Z Z
   (by rw [hr5 R_ZERO Z,hstd15.z]) (by simp [hr5 ar Z,hS15];repeat' apply And.intro <;> omega)
   (by simp [hr5 ar Z,hS15]) (by omega)) ?_
  intro c6 ⟨hmc6,h5_6,hrc6⟩
  have hr6 : a5 52 s15 c6:=hr5.trans (fun r hr => hrc6 r (by omega) (by dsimp only [bp];omega))
  refine ac.weaken (a9 (M:=M) (dst:=ef) (v:=outPtr+(ol1+bOnly.length)) Z Z
   (by rw [hr6 R_ZERO Z,hstd15.z])
   (by simp [hr6 cZ Z,hr915 cZ Z,hop,hr6 bg Z,tq];repeat' apply And.intro <;> omega)
   (by simp [hr6 cZ Z,hr915 cZ Z,hop,hr6 bg Z,tq]) (by omega)) (le_refl _) ?_
  intro c7 ⟨hmc7,h6_7,hrc7⟩
  exact ⟨by rw [hmc7,hmc6,hmc5,hmc4,hmc3,hmc2,hmc1],
   (hr6.mono Z).trans (fun r hr => hrc7 r (by omega) (by dsimp only [ef];omega)),
   by rw [hrc7 a8 Z Z,hrc6 a8 Z Z,hrc5 a8 Z Z,
      hrc4 a8 Z Z,hrc3 a8 Z Z,hrc2 a8 Z Z,h0_1],
   by rw [hrc7 am Z Z,hrc6 am Z Z,hrc5 am Z Z,
      hrc4 am Z Z,hrc3 am Z Z,h1_2],
   by rw [hrc7 ay Z Z,hrc6 ay Z Z,hrc5 ay Z Z,
      hrc4 ay Z Z,h2_3],
   by rw [hrc7 aW Z Z,hrc6 aW Z Z,hrc5 aW Z Z,h3_4],
   by rw [hrc7 bz Z Z,hrc6 bz Z Z,h4_5],
   by rw [hrc7 bp Z Z,h5_6],h6_7⟩
 refine af.seq (af.ofBasic zW) ?_
 intro s16 ⟨r2,hr1516,a1Y,a2s,a1W,a1D,a0X,a1y,zZ⟩
 have hr916 : a5 25 s9 s16:=hr915.trans (a5.mono Z hr1516)
 have gH : ∀ p ∈ an A B_l,p.1 < B_l.length∧p.2 < B:=by
  intro p hp
  simp only [an,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq] at hp
  rcases hp with ⟨i,hi,j,⟨hj,hq1,_⟩,rfl⟩
  have qB : B_l.getD j 0 ∈ B_l:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some];exact List.getElem_mem hj
  exact ⟨hj,lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) (hF _ qB)⟩
 refine af.seq (af.ofBasic (dr (M:=M) (B:=B)
  (fZ:=14*S) (mQ:=B_l.length) (cntPtr:=15*S) (offPtr:=16*S) (curPtr:=17*S)
  (outPtr:=outPtr+(ol1+bOnly.length)) (hits:=an A B_l) (st:=s16)
  (hr916.std Z hstd) a1Y a2s a1W a1D a0X a1y zZ
  (by rw [r2];exact wB) gH
  (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inr (by omega))
  (Or.inl (by omega)) (Or.inl (by omega)) (Or.inr (by omega))
  (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))) ?_
 intro s17 ⟨zH,mj,_,_,_,qG⟩
 have rd : a5 40 s15 s17:=hr1516.trans (a5.mono Z zH)
 have hr917 : a5 25 s9 s17:=hr915.trans (a5.mono Z rd)
 refine af.weaken (eE (M:=M) (dst:=bg) (a:=bg) (b:=ah)
  (va:=ol1+bOnly.length) (vb:=(an A B_l).length)
  (by rw [rd bg Z,tq]) (by rw [rd ah Z,qZ]) (by omega)) (le_refl _) ?_
 intro s18 ⟨qD,sy,z6⟩
 refine ⟨hr917.trans (fun r hr => z6 r (by dsimp only [bg];omega)),sy,?_,?_,?_⟩
 .
  intro x hsb_x h818 ho
  rw [qD,mj x (by rcases h818 with h' | h' <;> omega) (by rcases h818 with h' | h' <;> omega)
   (by rcases h818 with h' | h' <;> omega) (by rcases ho with h' | h' <;> omega),
   r2,mn x hsb_x (by rcases h818 with h' | h' <;> omega),nG,
   jb x (by rcases ho with h' | h' <;> omega),nz]
  exact kv x hsb_x (by rcases h818 with h' | h' <;> omega)
 .
  intro i hi
  rw [qD,mj (outPtr+ol1+i) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
   r2,mn (outPtr+ol1+i) (Or.inr (by omega)) (Or.inl (by omega)),nG]
  exact pn i hi
 .
  rw [qD,show outPtr+ol1+bOnly.length=outPtr+(ol1+bOnly.length) by omega]
  exact qG
lemma ey {eng : BigIntEngine} {prog : List Instr}
  {M B S aPtr bPtr outPtr szCap base : ℕ} {A B_l : List ℕ} {st : State}
  (hB : 32 ≤ B) (hM4 : B ^ 4+1000 < M) (hstd : StdRegs B st)
  (hS : st.reg ar=S) (hsb : st.reg az=S)
  (hap : st.reg dw=aPtr) (hal : st.reg dE=A.length)
  (hbp : st.reg cH=bPtr) (hbl : st.reg cj=B_l.length)
  (hop : st.reg cZ=outPtr)
  (hA_bas : aJ A) (hB_bas : aJ B_l)
  (gX : ∀ a ∈ A,a < B) (hF : ∀ b ∈ B_l,b < B)
  (jg : aX st.mem aPtr A) (nB : aX st.mem bPtr B_l)
  (k8 : 1 ≤ szCap) (vN : A.length ≤ szCap) (q6 : B_l.length ≤ szCap)
  (fT : ∀ lvl ≤ a6 A.length,(ap A B_l (a6 A.length) lvl).length ≤ szCap)
  (xf : 2*S ≤ aPtr) (x5 : aPtr+A.length ≤ 6*S)
  (rW : 2*S ≤ bPtr) (rR : bPtr+B_l.length ≤ 6*S)
  (rT : 2*S ≤ outPtr) (x7 : outPtr+A.length+B_l.length+(an A B_l).length ≤ 6*S)
  (hdisj_oa : outPtr+A.length+B_l.length+(an A B_l).length ≤ aPtr∨aPtr+A.length ≤ outPtr)
  (hdisj_ob : outPtr+A.length+B_l.length+(an A B_l).length ≤ bPtr∨bPtr+B_l.length ≤ outPtr)
  (hM_S : 20*S+100 < M)
  (nY : 4*szCap+10 < S)
  (nQ : (a6 (2*szCap+1)+1)*2 ^ a6 (2*szCap+1)+10 < S)
  (vj : 160*3 ^ pow3CeilExp (2 ^ a6 (2*szCap+1))+220 < S) :
  let hM:=a6 (2*szCap+1)
  af eng prog M base cP st (aB eng.C hM B*5 ^ pow3CeilExp (6*szCap)) fun st' =>
   a5 25 st st' ∧
   st'.reg bg=(b7 A B_l).length ∧
   (∀ x,(x < S∨2*S ≤ x)->(x < 6*S∨18*S ≤ x) →
    (x < outPtr∨outPtr+(b7 A B_l).length ≤ x)->st'.mem x=st.mem x) ∧
   aX st'.mem outPtr (b7 A B_l):=by
 intro hM
 let hA:=a6 A.length
 let p2A:=2 ^ hA
 let hB_t:=a6 B_l.length
 let p2B:=2 ^ hB_t
 let fO:=a6 (szCap+1)
 let p2M:=2 ^ hM
 let aOnly:=(A.map (fun a => aF B_l.prod a)).filter (fun x => 1 < x)
 let bOnly:=(B_l.map (fun b => aF A.prod b)).filter (fun x => 1 < x)
 let shared:=B_l.flatMap (fun b => (A.map (fun a => Nat.gcd a b)).filter (fun g => 1 < g))
 have n9 : b7 A B_l=(aOnly ++ bOnly) ++ shared:=rfl
 have sY : aOnly.length ≤ A.length:=by
  dsimp only [aOnly];exact le_trans (List.length_filter_le _ _) (by simp)
 have sR : bOnly.length ≤ B_l.length:=by
  dsimp only [bOnly];exact le_trans (List.length_filter_le _ _) (by simp)
 have m6 : shared=(List.range B_l.length).flatMap (a7 (an A B_l)) :=
  (dK (fun b hb => by have:=hB_bas.2.1 b hb;omega)).symm
 have jZ : (an A B_l).length ≤ szCap:=by
  rw [← bw (aA A.length),List.length_map]
  exact le_trans (List.length_filter_le _ _) (fT 0 (Nat.zero_le _))
 have pu : shared.length=(an A B_l).length:=by
  rw [m6,List.length_flatMap]
  exact cW (hits:=an A B_l) (mQ:=B_l.length) (fun p hp => by
   simp only [an,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range] at hp
   rcases hp with ⟨_,_,j,⟨hj,_⟩,rfl⟩;exact hj)
 have r8 : (b7 A B_l).length=aOnly.length+bOnly.length+(an A B_l).length:=by
  rw [n9,List.length_append,List.length_append,pu]
 have nf : hA ≤ hM:=cE (by omega)
 have nt : hB_t ≤ hM:=cE (by omega)
 have jY : fO ≤ hM:=cE (by omega)
 have kO : p2A ≤ p2M:=pR Z nf
 have kJ : p2B ≤ p2M:=pR Z nt
 have jz : 2 ^ fO ≤ p2M:=pR Z jY
 have gf : (hA+1)*p2A+10 < S :=
  lt_of_le_of_lt (aR (mM (by omega) kO) 10) nQ
 have gk : (hB_t+1)*p2B+10 < S :=
  lt_of_le_of_lt (aR (mM (by omega) kJ) 10) nQ
 have gE : (fO+1)*2 ^ fO+10 < S :=
  lt_of_le_of_lt (aR (mM (by omega) jz) 10) nQ
 have qM : 160*3 ^ pow3CeilExp p2A+220 < S :=
  lt_of_le_of_lt (aR (mL 160 (pR Z (b6 kO))) 220) vj
 have kx : 160*3 ^ pow3CeilExp p2B+220 < S :=
  lt_of_le_of_lt (aR (mL 160 (pR Z (b6 kJ))) 220) vj
 have j0 : 160*3 ^ pow3CeilExp (2 ^ fO)+220 < S :=
  lt_of_le_of_lt (aR (mL 160 (pR Z (b6 jz))) 220) vj
 have t9 : p2A ≤ 6*szCap:=by
  by_cases h0 : A.length=0
  . dsimp only [p2A,hA];simp [h0,a6];omega
  . have:=cb A.length (by omega);dsimp only [p2A,hA];omega
 have tj : p2B ≤ 6*szCap:=by
  by_cases h0 : B_l.length=0
  . dsimp only [p2B,hB_t];simp [h0,a6];omega
  . have:=cb B_l.length (by omega);dsimp only [p2B,hB_t];omega
 have vW : 5 ^ pow3CeilExp p2A ≤ 5 ^ pow3CeilExp (6*szCap) :=
  pR Z (b6 t9)
 have wu : 5 ^ pow3CeilExp p2B ≤ 5 ^ pow3CeilExp (6*szCap) :=
  pR Z (b6 tj)
 have kE : szCap ≤ 5 ^ pow3CeilExp (6*szCap) :=
  le_trans (by omega : szCap ≤ 6*szCap)
   (le_trans (bS _) (pL Z _))
 have m0 : 1 ≤ 5 ^ pow3CeilExp (6*szCap):=oP _ 5 Z
 have jd : 2*B+10 < M:=by
  have : 2*B ≤ B ^ 4:=by
   have h3 : 2 ≤ B ^ 3:=le_trans (by omega : 2 ≤ B) (le_trans (by simp) (pR (by omega : 1 ≤ B) (Z : 1 ≤ 3)))
   calc 2*B=B*2:=by ring
    _ ≤ B*B ^ 3:=mL B h3
    _ = B ^ 4:=by ring
  omega
 have gB : ∀ a ∈ A,0 < a:=fun a ha => by have:=hA_bas.2.1 a ha;omega
 have ja : ∀ b ∈ B_l,0 < b:=fun b hb => by have:=hB_bas.2.1 b hb;omega
 have htot:=dQ eng.C hA hB_t fO hM B A.length B_l.length (an A B_l).length szCap
  (5 ^ pow3CeilExp p2A) (5 ^ pow3CeilExp p2B) (5 ^ pow3CeilExp (6*szCap))
  nf nt jY vN q6 jZ vW wu kE m0
 unfold cP
 refine af.weaken ?_ htot (fun _ h' => h')
 refine af.seq (eC hB hM4 hstd hS hsb hap hal hbp hbl hop
  gB gX hF jg nB xf x5 rW rR rT (by omega)
  (hdisj_oa.elim (fun h' => Or.inl (by omega)) Or.inr)
  hM_S jd (by omega) gf gk qM kx) ?_
 intro s9 ⟨hr09,hol9,hha9,m7,hdh9,hdp9,m9,ks,rf,hD⟩
 change s9.reg bg=aOnly.length at hol9
 change ∀ x,(x < S∨2*S ≤ x)->(x < 6*S∨9*S ≤ x) →
  (x < outPtr∨outPtr+aOnly.length ≤ x)->s9.mem x=st.mem x at m9
 have pb : aX s9.mem bPtr B_l:=fun j hj => by
  rw [m9 (bPtr+j) (Or.inr (by omega)) (Or.inl (by omega))
   (hdisj_ob.elim (fun h' => Or.inr (by omega)) (fun h' => Or.inl (by omega)))]
  exact nB j hj
 refine af.weaken (ex (ol1:=aOnly.length) (szCap:=szCap)
  hB hM4 (hr09.std Z hstd) (by rw [hr09 ar Z,hS]) (by rw [hr09 az Z,hsb])
  (by rw [hr09 cH Z,hbp]) (by rw [hr09 cj Z,hbl])
  (by rw [hr09 cZ Z,hop]) hol9 hha9 m7 hdh9 hdp9
  gX ja hF ks rf pb k8 q6 fT
  rW rR rT (by omega)
  (hdisj_ob.elim (fun h' => Or.inl (by omega)) (fun h' => Or.inr (by omega)))
  hM_S jd nY gf gk gE kx j0) (le_refl _) ?_
 intro s18 ⟨a01,sy,kF,nH,n8⟩
 change s18.reg bg=aOnly.length+bOnly.length+(an A B_l).length at sy
 change ∀ x,(x < S∨2*S ≤ x)->(x < 8*S∨18*S ≤ x) →
  (x < outPtr+aOnly.length∨outPtr+aOnly.length+bOnly.length+(an A B_l).length ≤ x) →
  s18.mem x=s9.mem x at kF
 refine ⟨hr09.trans a01,by rw [sy,r8],?_,?_⟩
 .
  intro x hsb_x h618 ho
  rw [kF x hsb_x (by rcases h618 with h' | h' <;> omega) (by rcases ho with h' | h' <;> omega)]
  exact m9 x hsb_x (by rcases h618 with h' | h' <;> omega) (by rcases ho with h' | h' <;> omega)
 .
  rw [n9]
  refine d6 (d6 ?_ nH) ?_
  .
   intro i hi
   rw [kF (outPtr+i) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
   exact hD i hi
  .
   rw [List.length_append,← Nat.add_assoc,m6]
   exact n8
lemma cV {m k : ℕ} (hle : m ≤ 2 ^ k) : a6 m ≤ k:=by
 unfold a6
 split_ifs with h
 . exact Nat.zero_le k
 .
  have hlt : m - 1 < 2 ^ k:=by omega
  have hlog : (m - 1).log2 < k:=(Nat.log2_lt (by omega)).mpr hlt
  omega
lemma ch (C n : ℕ) :
  let S:=paramS C n
  let H:=a6 (n*n)
  let L:=bd C n
  let szMax:=2 ^ H*L ^ 2+1
  2 ^ H ≤ 2*(n+2) ^ 2 ∧
  szMax ≤ 2*(C+1) ^ 2*(n+2) ^ 4+1 ∧
  4*szMax+10 < S ∧
  (a6 (2*szMax+1)+1)*2 ^ a6 (2*szMax+1)+10 < S ∧
  160*3 ^ pow3CeilExp (2 ^ a6 (2*szMax+1))+220 < S ∧
  2 ^ H*L+4*szMax+10 < S ∧
  2*2 ^ H+10 < S ∧
  6*2 ^ H*L ^ 2 ≤ 12*(C+1) ^ 2*(n+2) ^ 2*((n+2).log2+1) ^ 2:=by
 intro S H L szMax
 have kD : 2 ^ H ≤ 2*(n+2) ^ 2:=by
  by_cases h0 : n*n=0
  .
   have : H=0:=by dsimp only [H,a6];simp [h0]
   rw [this];nlinarith
  .
   have hlt:=cb (n*n) (by omega)
   change 2 ^ H < 2*(n*n) at hlt
   have : n*n ≤ (n+2) ^ 2:=by nlinarith
   omega
 have a10 : L ≤ (C+1)*(n+2):=fq C n
 have y3 : L ^ 2 ≤ (C+1) ^ 2*(n+2) ^ 2:=by
  calc L ^ 2 ≤ ((C+1)*(n+2)) ^ 2:=pL a10 2
   _ = (C+1) ^ 2*(n+2) ^ 2:=by ring
 have hsz_core : 2 ^ H*L ^ 2 ≤ 2*(C+1) ^ 2*(n+2) ^ 4:=by
  calc 2 ^ H*L ^ 2 ≤ (2*(n+2) ^ 2)*((C+1) ^ 2*(n+2) ^ 2):=mM kD y3
   _ = 2*(C+1) ^ 2*(n+2) ^ 4:=by ring
 have kG : szMax ≤ 2*(C+1) ^ 2*(n+2) ^ 4+1:=by dsimp only [szMax];omega
 have n2 : (C+1) ^ 2 ≤ (C+2) ^ 2:=pL (by omega) 2
 have a2h : 4*((C+1) ^ 2*(n+2) ^ 4) ≤ (C+2) ^ 3*(n+2) ^ 5:=by
  have h4 : 4 ≤ (C+2)*(n+2):=by nlinarith
  calc 4*((C+1) ^ 2*(n+2) ^ 4)
    ≤ ((C+2)*(n+2))*((C+2) ^ 2*(n+2) ^ 4) :=
        mM h4 (mR _ n2)
   _ = (C+2) ^ 3*(n+2) ^ 5:=by ring
 have hS_ge : 4000*(C+1) ^ 2*(n+2) ^ 4+10000 ≤ S:=by
  dsimp only [S,paramS]
  calc 4000*(C+1) ^ 2*(n+2) ^ 4+10000
    = 1000*(4*((C+1) ^ 2*(n+2) ^ 4))+10000:=by ring
   _ ≤ 1000*((C+2) ^ 3*(n+2) ^ 5)+10000:=aR (mL 1000 a2h) 10000
   _ = 1000*(C+2) ^ 3*(n+2) ^ 5+10000:=by ring
 have kX : 2 ^ a6 (2*szMax+1) ≤ 8*(C+1) ^ 2*(n+2) ^ 4+6:=by
  have hlt:=cb (2*szMax+1) (by omega)
  have h2 : 2*(2*szMax+1) ≤ 8*(C+1) ^ 2*(n+2) ^ 4+6:=by linarith
  exact le_trans (le_of_lt hlt) h2
 have qR : a6 (2*szMax+1)+1 ≤ 10*(C+2)*(n+2):=by
  have hpow : 2*szMax+1 ≤ 2 ^ (4+(2*C+4)+4*(n+2)):=by
   have h1 : 2*szMax+1 ≤ 16*(C+2) ^ 2*(n+2) ^ 4:=by
    have hpos : 1 ≤ (C+2) ^ 2*(n+2) ^ 4 :=
     Nat.mul_pos (oP 2 _ (by omega)) (oP 4 _ (by omega))
    have hsq : (C+1) ^ 2*(n+2) ^ 4 ≤ (C+2) ^ 2*(n+2) ^ 4:=mR _ n2
    linarith
   have h2 : (C+2) ^ 2 ≤ 2 ^ (2*C+4):=dG C
   have h3 : (n+2) ^ 4 ≤ 2 ^ (4*(n+2)):=by
    have hn : n+2 ≤ 2 ^ (n+2):=le_trans (Nat.le_succ _) (be (n+2))
    calc (n+2) ^ 4 ≤ (2 ^ (n+2)) ^ 4:=pL hn 4
     _ = 2 ^ (4*(n+2)):=by rw [← pow_mul,mul_comm]
   calc 2*szMax+1 ≤ 16*(C+2) ^ 2*(n+2) ^ 4:=h1
    _ ≤ 2 ^ 4*2 ^ (2*C+4)*2 ^ (4*(n+2)):=mM (mM (by norm_num) h2) h3
    _ = 2 ^ (4+(2*C+4)+4*(n+2)):=by rw [← pow_add,← pow_add]
  have hcl:=cV hpow
  have hlin : 4+(2*C+4)+4*(n+2)+1 ≤ 10*(C+2)*(n+2):=by nlinarith
  omega
 have tv : (a6 (2*szMax+1)+1)*2 ^ a6 (2*szMax+1)+10 < S:=by
  have h1 : (a6 (2*szMax+1)+1)*2 ^ a6 (2*szMax+1) ≤
    (10*(C+2)*(n+2))*(8*(C+1) ^ 2*(n+2) ^ 4+6) :=
   mM qR kX
  have h2 : (10*(C+2)*(n+2))*(8*(C+1) ^ 2*(n+2) ^ 4) ≤ 80*(C+2) ^ 3*(n+2) ^ 5:=by
   calc (10*(C+2)*(n+2))*(8*(C+1) ^ 2*(n+2) ^ 4)
     = 80*(C+2)*(C+1) ^ 2*(n+2) ^ 5:=by ring
    _ ≤ 80*(C+2)*(C+2) ^ 2*(n+2) ^ 5 :=
         mR _ (mL _ n2)
    _ = 80*(C+2) ^ 3*(n+2) ^ 5:=by ring
  have h3 : (10*(C+2)*(n+2))*6 ≤ 60*(C+2) ^ 3*(n+2) ^ 5:=by
   have ha : 1 ≤ (C+2) ^ 2:=oP 2 _ (by omega)
   have hb : 1 ≤ (n+2) ^ 4:=oP 4 _ (by omega)
   calc (10*(C+2)*(n+2))*6=60*(C+2)*(n+2)*1*1:=by ring
    _ ≤ 60*(C+2)*(n+2)*(C+2) ^ 2*(n+2) ^ 4 :=
         mM (mL _ ha) hb
    _ = 60*(C+2) ^ 3*(n+2) ^ 5:=by ring
  dsimp only [S,paramS]
  have x3 : (10*(C+2)*(n+2))*(8*(C+1) ^ 2*(n+2) ^ 4+6) =
    (10*(C+2)*(n+2))*(8*(C+1) ^ 2*(n+2) ^ 4)+(10*(C+2)*(n+2))*6:=by ring
  linarith
 have yu : 160*3 ^ pow3CeilExp (2 ^ a6 (2*szMax+1))+220 < S:=by
  have uV : 1 ≤ 2 ^ a6 (2*szMax+1):=oP _ 2 Z
  have h3:=bI (2 ^ a6 (2*szMax+1))
  rw [max_eq_left uV] at h3
  linarith
 have tY : L ≤ L ^ 2:=by
  have : 1 ≤ L:=by dsimp only [L,bd];omega
  nlinarith
 have hHL_le : 2 ^ H*L ≤ szMax:=by
  have : 2 ^ H*L ≤ 2 ^ H*L ^ 2:=mL _ tY
  dsimp only [szMax];omega
 have h2H_le_sz : 2 ^ H ≤ szMax:=by
  have : 1 ≤ L ^ 2:=by
   have : 1 ≤ L:=by dsimp only [L,bd];omega
   nlinarith
  have : 2 ^ H*1 ≤ 2 ^ H*L ^ 2:=mL _ this
  dsimp only [szMax];omega
 have uA : 6*2 ^ H*L ^ 2 ≤ 12*(C+1) ^ 2*(n+2) ^ 2*((n+2).log2+1) ^ 2:=by
  have zv : L ≤ (C+1)*((n+2).log2+1):=by
   dsimp only [L,bd];rw [add_mul,one_mul];omega
  have ws : L ^ 2 ≤ (C+1) ^ 2*((n+2).log2+1) ^ 2:=by
   calc L ^ 2 ≤ ((C+1)*((n+2).log2+1)) ^ 2:=pL zv 2
    _ = (C+1) ^ 2*((n+2).log2+1) ^ 2:=by ring
  calc 6*2 ^ H*L ^ 2=6*(2 ^ H*L ^ 2):=by ring
   _ ≤ 6*((2*(n+2) ^ 2)*((C+1) ^ 2*((n+2).log2+1) ^ 2)) :=
        mL 6 (mM kD ws)
   _ = 12*(C+1) ^ 2*(n+2) ^ 2*((n+2).log2+1) ^ 2:=by ring
 refine ⟨kD,kG,by linarith,tv,yu,by linarith,by linarith,uA⟩
def aK (L : List (List ℕ)) (k : ℕ) : ℕ :=
 ((L.take k).map List.length).sum
lemma er (L : List (List ℕ)) : aK L 0=0:=by simp [aK]
lemma cI {L : List (List ℕ)} {k : ℕ} (hk : k < L.length) :
  aK L (k+1)=aK L k+(L.getD k []).length:=by
 unfold aK
 rw [List.take_succ_eq_append_getElem hk,List.map_append,List.sum_append]
 simp [List.getD_eq_getElem?_getD,hk]
lemma dn (L : List (List ℕ)) (k : ℕ) : aK L k ≤ (L.map List.length).sum:=by
 unfold aK
 have h:=(List.take_append_drop k L).symm
 conv_rhs => rw [h,List.map_append,List.sum_append]
 omega
lemma cK {L : List (List ℕ)} {k : ℕ} (hk : k < L.length) :
  aK L k+(L.getD k []).length ≤ (L.map List.length).sum:=by
 rw [← cI hk];exact dn L (k+1)
def ct (mem : ℕ->ℕ) (metaBase poolBase : ℕ) (L : List (List ℕ)) : Prop :=
 ∀ k < L.length,
  mem (metaBase+2*k)=poolBase+aK L k ∧
  mem (metaBase+2*k+1)=(L.getD k []).length ∧
  aX mem (poolBase+aK L k) (L.getD k [])
lemma es : ∀ (L : List (List ℕ)) (k : ℕ),2*k+1 < L.length →
  (aj L).getD k []=b7 (L.getD (2*k) []) (L.getD (2*k+1) []):=by
 intro L
 match L with
 | [] => intro k hk;simp at hk
 | [A] => intro k hk;simp at hk
 | A :: B :: rest =>
   intro k hk
   cases k with
   | zero => simp [aj]
   | succ k' =>
    have hk' : 2*k'+1 < rest.length:=by simp at hk;omega
    have ih:=es rest k' hk'
    have h1 : (aj (A :: B :: rest)).getD (k'+1) []=(aj rest).getD k' []:=by
     simp [aj]
    have h2 : (A :: B :: rest).getD (2*(k'+1)) []=rest.getD (2*k') []:=by
     rw [show 2*(k'+1)=2*k'+2 by omega];rfl
    have h3 : (A :: B :: rest).getD (2*(k'+1)+1) []=rest.getD (2*k'+1) []:=by
     rw [show 2*(k'+1)+1=(2*k'+1)+2 by omega];rfl
    rw [h1,h2,h3];exact ih
lemma dA {α : Type*} (L : List α) (d : α) {k : ℕ} (hk : k < L.length) : L.getD k d ∈ L:=by
 rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,Option.getD_some]
 exact List.getElem_mem hk
def cC : Stmt :=
 ag [
  ab dw (b8 (aa (a0 aL) (aw (ad 4) (a0 b4)))),
  ab dE (b8 (aa (aa (a0 aL) (aw (ad 4) (a0 b4))) (ad 1))),
  ab cH (b8 (aa (aa (a0 aL) (aw (ad 4) (a0 b4))) (ad 2))),
  ab cj (b8 (aa (aa (a0 aL) (aw (ad 4) (a0 b4))) (ad 3))),
  ab cZ (a0 bB)
 ]
lemma em {M cMeta k nTop aPtr aLen bPtr bLen : ℕ} {st : State}
  (hz : st.reg R_ZERO=0)
  (hcm : st.reg aL=cMeta) (hk : st.reg b4=k) (hnt : st.reg bB=nTop)
  (hm0 : st.mem (cMeta+4*k)=aPtr) (hm1 : st.mem (cMeta+4*k+1)=aLen)
  (hm2 : st.mem (cMeta+4*k+2)=bPtr) (hm3 : st.mem (cMeta+4*k+3)=bLen)
  (wS : cMeta+4*k+4 < M) (hM_vals : max (max aPtr aLen) (max bPtr (max bLen nTop)) < M) :
  ac M cC st 40 fun st' =>
   st'.mem=st.mem∧a5 20 st st' ∧
   st'.reg dw=aPtr∧st'.reg dE=aLen ∧
   st'.reg cH=bPtr∧st'.reg cj=bLen∧st'.reg cZ=nTop:=by
 dsimp only [cC,ag]
 refine ac.weaken (T:=7+(9+(9+(9+2)))) ?_ (by omega) (fun _ h' => h')
 refine ac.seq (a9 (M:=M) (dst:=dw) (v:=aPtr) Z Z hz
  (by simp [hcm,hk];repeat' apply And.intro <;> omega) (by simp [hcm,hk,hm0]) (by omega)) ?_
 intro c1 ⟨hmc1,hap1,hrc1⟩
 have hr1 : a5 20 st c1:=fun r hr => hrc1 r (by omega) (by dsimp only [dw];omega)
 refine ac.seq (a9 (M:=M) (dst:=dE) (v:=aLen) Z Z
  (by rw [hr1 R_ZERO Z,hz])
  (by simp [hr1 aL Z,hcm,hr1 b4 Z,hk];repeat' apply And.intro <;> omega)
  (by simp [hr1 aL Z,hcm,hr1 b4 Z,hk,hmc1,hm1]) (by omega)) ?_
 intro c2 ⟨hmc2,hal2,hrc2⟩
 have hr2 : a5 20 st c2:=hr1.trans (fun r hr => hrc2 r (by omega) (by dsimp only [dE];omega))
 refine ac.seq (a9 (M:=M) (dst:=cH) (v:=bPtr) Z Z
  (by rw [hr2 R_ZERO Z,hz])
  (by simp [hr2 aL Z,hcm,hr2 b4 Z,hk];repeat' apply And.intro <;> omega)
  (by simp [hr2 aL Z,hcm,hr2 b4 Z,hk,hmc2,hmc1,hm2]) (by omega)) ?_
 intro c3 ⟨hmc3,hbp3,hrc3⟩
 have hr3 : a5 20 st c3:=hr2.trans (fun r hr => hrc3 r (by omega) (by dsimp only [cH];omega))
 refine ac.seq (a9 (M:=M) (dst:=cj) (v:=bLen) Z Z
  (by rw [hr3 R_ZERO Z,hz])
  (by simp [hr3 aL Z,hcm,hr3 b4 Z,hk];repeat' apply And.intro <;> omega)
  (by simp [hr3 aL Z,hcm,hr3 b4 Z,hk,hmc3,hmc2,hmc1,hm3]) (by omega)) ?_
 intro c4 ⟨hmc4,hbl4,hrc4⟩
 have hr4 : a5 20 st c4:=hr3.trans (fun r hr => hrc4 r (by omega) (by dsimp only [cj];omega))
 refine ac.weaken (a9 (M:=M) (dst:=cZ) (v:=nTop) Z Z
  (by rw [hr4 R_ZERO Z,hz])
  (by simp [hr4 bB Z,hnt];omega)
  (by simp [hr4 bB Z,hnt]) (by omega)) (le_refl _) ?_
 intro c5 ⟨hmc5,hop5,hrc5⟩
 exact ⟨by rw [hmc5,hmc4,hmc3,hmc2,hmc1],hr4.trans (fun r hr => hrc5 r (by omega) (by dsimp only [cZ];omega)),
  by rw [hrc5 dw Z Z,hrc4 dw Z Z,hrc3 dw Z Z,hrc2 dw Z Z,hap1],
  by rw [hrc5 dE Z Z,hrc4 dE Z Z,hrc3 dE Z Z,hal2],
  by rw [hrc5 cH Z Z,hrc4 cH Z Z,hbp3],
  by rw [hrc5 cj Z Z,hbl4],hop5⟩
def cy : Stmt :=
 ag [
  aO (aa (a0 bh) (aw (ad 2) (a0 b4))) (a0 bB),
  aO (aa (aa (a0 bh) (aw (ad 2) (a0 b4))) (ad 1)) (a0 bg),
  bN bB bB bg,
  bN b4 b4 R_ONE
 ]
lemma eh {M nMeta k nTop outLen : ℕ} {st : State}
  (hz : st.reg R_ZERO=0) (hone : st.reg R_ONE=1)
  (hnm : st.reg bh=nMeta) (hk : st.reg b4=k)
  (hnt : st.reg bB=nTop) (hol : st.reg bg=outLen)
  (wS : nMeta+2*k+2 < M) (z9 : nTop+outLen < M) (hM_k : k+1 < M) :
  ac M cy st 20 fun st' =>
   a5 18 st st'∧st'.reg bB=nTop+outLen∧st'.reg b4=k+1 ∧
   st'.mem (nMeta+2*k)=nTop∧st'.mem (nMeta+2*k+1)=outLen ∧
   bs (nMeta+2*k) (nMeta+2*k+2) st st':=by
 dsimp only [cy,ag]
 refine ac.weaken (T:=7+(9+(1+1))) ?_ (by omega) (fun _ h' => h')
 refine ac.seq (cM (M:=M) (av:=nMeta+2*k) (vv:=nTop) Z Z hz
  (by simp [hnm,hk];repeat' apply And.intro <;> omega) (by simp [hnt];omega) (by simp [hnm,hk]) (by simp [hnt])) ?_
 intro c1 ⟨hmc1,hrc1⟩
 refine ac.seq (cM (M:=M) (av:=nMeta+2*k+1) (vv:=outLen) Z Z
  (by rw [hrc1 R_ZERO Z,hz])
  (by simp [hrc1 bh Z,hnm,hrc1 b4 Z,hk];repeat' apply And.intro <;> omega)
  (by simp [hrc1 bg Z,hol];omega)
  (by simp [hrc1 bh Z,hnm,hrc1 b4 Z,hk])
  (by simp [hrc1 bg Z,hol])) ?_
 intro c2 ⟨hmc2,hrc2⟩
 have hr02 : a5 100 st c2:=hrc1.trans hrc2
 have ha1 : ac M (bN bB bB bg) c2 1 fun c3 =>
   c3.mem=c2.mem∧c3.reg bB=nTop+outLen∧(∀ r,r≠bB->c3.reg r=c2.reg r) :=
  ⟨{ c2 with reg:=update c2.reg bB (wordOp M .add (c2.reg bB) (c2.reg bg)) },
   1,Eval.binop .add bB bB bg c2,le_refl _,rfl,
   by simp [wordOp,hr02 bB Z,hnt,hr02 bg Z,hol,mLt z9],
   fun r hne => by simp [uN hne]⟩
 refine ac.seq ha1 ?_
 intro c3 ⟨hmc3,hnt3,hrc3⟩
 have ha2 : ac M (bN b4 b4 R_ONE) c3 1 fun c4 =>
   c4.mem=c3.mem∧c4.reg b4=k+1∧(∀ r,r≠b4->c4.reg r=c3.reg r) :=
  ⟨{ c3 with reg:=update c3.reg b4 (wordOp M .add (c3.reg b4) (c3.reg R_ONE)) },
   1,Eval.binop .add b4 b4 R_ONE c3,le_refl _,rfl,
   by simp [wordOp,hrc3 b4 Z,hr02 b4 Z,hk,
    hrc3 R_ONE Z,hr02 R_ONE Z,hone,mLt hM_k],
   fun r hne => by simp [uN hne]⟩
 refine ac.weaken ha2 (le_refl _) ?_
 intro c4 ⟨hmc4,hk4,hrc4⟩
 refine ⟨fun r hr => by rw [hrc4 r (by dsimp only [b4];omega),hrc3 r (by dsimp only [bB];omega),hr02 r (by omega)],
  by rw [hrc4 bB Z,hnt3],hk4,?_,?_,?_⟩
 . rw [hmc4,hmc3,hmc2,uN (by omega),hmc1,uS]
 . rw [hmc4,hmc3,hmc2,uS]
 . intro x hx;rw [hmc4,hmc3,hmc2,uN (by omega),hmc1,uN (by omega)]
def cJ : Stmt :=
 ag [
  ab a8 (a0 aL),
  ab aL (a0 bh),
  ab bh (a0 a8),
  ab a8 (a0 bc),
  ab bc (a0 br),
  ab br (a0 a8),
  ab bJ (a0 cA),
  bN bm bm R_ONE
 ]
lemma ee {M cMeta nMeta cPool nPool half rnd : ℕ} {st : State}
  (hz : st.reg R_ZERO=0) (hone : st.reg R_ONE=1)
  (hcm : st.reg aL=cMeta) (hnm : st.reg bh=nMeta)
  (hcp : st.reg bc=cPool) (hnp : st.reg br=nPool)
  (hh : st.reg cA=half) (hrnd : st.reg bm=rnd)
  (hM : max (max cMeta nMeta) (max cPool (max nPool (max half (rnd+1)))) < M) :
  ac M cJ st 20 fun st' =>
   st'.mem=st.mem∧a5 11 st st' ∧
   st'.reg aL=nMeta∧st'.reg bh=cMeta ∧
   st'.reg bc=nPool∧st'.reg br=cPool ∧
   st'.reg bJ=half∧st'.reg bm=rnd+1:=by
 dsimp only [cJ,ag]
 refine ac.weaken (T:=2+(2+(2+(2+(2+(2+(2+1))))))) ?_ (by omega) (fun _ h' => h')
 refine ac.seq (a9 (M:=M) (dst:=a8) (v:=cMeta) Z Z hz
  (by simp [hcm];omega) (by simp [hcm]) (by omega)) ?_
 intro c1 ⟨hm1,hC,hr1⟩
 have h1 : a5 20 st c1:=fun r hr => hr1 r (by omega) (by dsimp only [a8];omega)
 refine ac.seq (a9 (M:=M) (dst:=aL) (v:=nMeta) Z Z
  (by rw [h1 R_ZERO Z,hz]) (by simp [h1 bh Z,hnm];omega)
  (by simp [h1 bh Z,hnm]) (by omega)) ?_
 intro c2 ⟨hm2,hcm2,hr2⟩
 have h2 : a5 14 st c2:=(h1.mono Z).trans (fun r hr => hr2 r (by omega) (by dsimp only [aL];omega))
 refine ac.seq (a9 (M:=M) (dst:=bh) (v:=cMeta) Z Z
  (by rw [h2 R_ZERO Z,hz]) (by simp [hr2 a8 Z Z,hC];omega)
  (by simp [hr2 a8 Z Z,hC]) (by omega)) ?_
 intro c3 ⟨hm3,hnm3,hr3⟩
 have h3 : a5 14 st c3:=h2.trans (fun r hr => hr3 r (by omega) (by dsimp only [bh];omega))
 have hcp3 : c3.reg bc=cPool:=by rw [hr3 bc Z Z,hr2 bc Z Z,h1 bc Z,hcp]
 have hnp3 : c3.reg br=nPool:=by rw [hr3 br Z Z,hr2 br Z Z,h1 br Z,hnp]
 refine ac.seq (a9 (M:=M) (dst:=a8) (v:=cPool) Z Z
  (by rw [h3 R_ZERO Z,hz]) (by simp [hcp3];omega) (by simp [hcp3]) (by omega)) ?_
 intro c4 ⟨hm4,kN,hr4⟩
 have h4 : a5 14 st c4:=h3.trans (fun r hr => hr4 r (by omega) (by dsimp only [a8];omega))
 refine ac.seq (a9 (M:=M) (dst:=bc) (v:=nPool) Z Z
  (by rw [h4 R_ZERO Z,hz]) (by simp [hr4 br Z Z,hnp3];omega)
  (by simp [hr4 br Z Z,hnp3]) (by omega)) ?_
 intro c5 ⟨hm5,hcp5,hr5⟩
 have h5 : a5 14 st c5:=h4.trans (fun r hr => hr5 r (by omega) (by dsimp only [bc];omega))
 refine ac.seq (a9 (M:=M) (dst:=br) (v:=cPool) Z Z
  (by rw [h5 R_ZERO Z,hz]) (by simp [hr5 a8 Z Z,kN];omega)
  (by simp [hr5 a8 Z Z,kN]) (by omega)) ?_
 intro c6 ⟨hm6,hnp6,hr6⟩
 have h6 : a5 14 st c6:=h5.trans (fun r hr => hr6 r (by omega) (by dsimp only [br];omega))
 refine ac.seq (a9 (M:=M) (dst:=bJ) (v:=half) Z Z
  (by rw [h6 R_ZERO Z,hz]) (by simp [h6 cA Z,hh];omega)
  (by simp [h6 cA Z,hh]) (by omega)) ?_
 intro c7 ⟨hm7,a11,hr7⟩
 have h7 : a5 12 st c7:=(h6.mono Z).trans (fun r hr => hr7 r (by omega) (by dsimp only [bJ];omega))
 have ha : ac M (bN bm bm R_ONE) c7 1 fun c8 =>
   c8.mem=c7.mem∧c8.reg bm=rnd+1∧(∀ r,r≠bm->c8.reg r=c7.reg r) :=
  ⟨{ c7 with reg:=update c7.reg bm (wordOp M .add (c7.reg bm) (c7.reg R_ONE)) },
   1,Eval.binop .add bm bm R_ONE c7,le_refl _,rfl,
   by simp [wordOp,h7 bm Z,hrnd,h7 R_ONE Z,hone,mLt (by omega : rnd+1 < M)],
   fun r hne => by simp [uN hne]⟩
 refine ac.weaken ha (le_refl _) ?_
 intro c8 ⟨hm8,a1d,hr8⟩
 refine ⟨by rw [hm8,hm7,hm6,hm5,hm4,hm3,hm2,hm1],
  (h7.mono Z).trans (fun r hr => hr8 r (by dsimp only [bm];omega)),
  by rw [hr8 aL Z,hr7 aL Z Z,hr6 aL Z Z,
    hr5 aL Z Z,hr4 aL Z Z,hr3 aL Z Z,hcm2],
  by rw [hr8 bh Z,hr7 bh Z Z,hr6 bh Z Z,
    hr5 bh Z Z,hr4 bh Z Z,hnm3],
  by rw [hr8 bc Z,hr7 bc Z Z,hr6 bc Z Z,hcp5],
  by rw [hr8 br Z,hr7 br Z Z,hnp6],
  by rw [hr8 bJ Z,a11],a1d⟩
def dz : EStmt :=
 bA [
  .basic (ag [
   aC bm 0,
   ab aL (aw (ad 2) (a0 ar)),
   ab bc (aw (ad 3) (a0 ar)),
   ab bh (aw (ad 4) (a0 ar)),
   ab br (aw (ad 5) (a0 ar))
  ]),
  .whileLT bm d5 (bA [
   .basic (ag [
    ab cA (f1 (a0 bJ) (ad 2)),
    ab bB (a0 br),
    aC b4 0
   ]),
   .whileLT b4 cA (bA [
    .basic cC,
    cP,
    .basic cy
   ]),
   .basic cJ
  ])
 ]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
lemma eu {eng : BigIntEngine} {prog : List Instr} {C n base : ℕ}
  {w : Fin n->Fin n->ℕ} {st : State}
  (hV : ValidInput C w)
  (hstd : StdRegs (bQ C n) st)
  (r9 : st.reg d5=a6 (n*n))
  (hK : st.reg ar=paramS C n)
  (sD : st.reg az=paramS C n)
  (pp : st.reg bJ=2 ^ a6 (n*n))
  (xq : ct st.mem (2*paramS C n) (3*paramS C n) (ae n w)) :
  let B:=bQ C n
  let S:=paramS C n
  let M:=e9 C n
  let H:=a6 (n*n)
  let L:=bd C n
  let hMax:=a6 (2*(2 ^ H*L ^ 2+1)+1)
  af eng prog M base dz st
   (4*(H+1)*(aB eng.C hMax B+80)*5 ^ pow3CeilExp (6*2 ^ H*L ^ 2)) fun st' =>
   a5 11 st st' ∧
   (∃ cMeta cPool,(cMeta=2*S∧cPool=3*S∨cMeta=4*S∧cPool=5*S) ∧
     st'.reg aL=cMeta∧st'.reg bc=cPool ∧
     st'.mem cMeta=cPool∧st'.mem (cMeta+1)=(aG n w).length ∧
     aX st'.mem cPool (aG n w)) ∧
   (∀ x,(x < S∨18*S ≤ x)->st'.mem x=st.mem x):=by
 intro B S M H L hMax
 change StdRegs B st at hstd
 change st.reg d5=H at r9
 change st.reg ar=S at hK
 change st.reg az=S at sD
 change st.reg bJ=2 ^ H at pp
 change ct st.mem (2*S) (3*S) (ae n w) at xq
 have hB : 32 ≤ B:=d3 C n
 have hM4 : B ^ 4+1000 < M:=cD C n
 have hM_S : 20*S+100 < M:=lt_trans (by omega : 20*S+100 < 20*S+1000) (cw C n)
 have hF : n ^ C < B:=dB C n
 obtain ⟨_,_,hO,gy,hU,jT,j7,_⟩:=ch C n
 change 4*(2 ^ H*L ^ 2+1)+10 < S at hO
 change (hMax+1)*2 ^ hMax+10 < S at gy
 change 160*3 ^ pow3CeilExp (2 ^ hMax)+220 < S at hU
 change 2 ^ H*L+4*(2 ^ H*L ^ 2+1)+10 < S at jT
 change 2*2 ^ H+10 < S at j7
 let P5:=5 ^ pow3CeilExp (6*2 ^ H*L ^ 2)
 let W:=aB eng.C hMax B+80
 have kT : 1 ≤ P5:=oP _ 5 Z
 have xC : 80 ≤ W:=by dsimp only [W];omega
 have gM : 1 ≤ L:=by dsimp only [L,bd];omega
 have rQ : 1 ≤ 2 ^ H:=oP H 2 Z
 have htot : 20+(H*(4*W*P5)+2) ≤ 4*(H+1)*W*P5:=by
  have h1 : 4*(H+1)*W*P5=H*(4*W*P5)+4*W*P5:=by ring
  have h2 : 22 ≤ 4*W*P5:=le_trans (Z : 22 ≤ 4*80*1) (mM (mL 4 xC) kT)
  omega
 dsimp only [dz,bA]
 refine af.weaken ?_ htot (fun _ h' => h')
 have a1w : ac M (ag [
   aC bm 0,
   ab aL (aw (ad 2) (a0 ar)),
   ab bc (aw (ad 3) (a0 ar)),
   ab bh (aw (ad 4) (a0 ar)),
   ab br (aw (ad 5) (a0 ar))
  ]) st 20 fun s1 =>
   s1.mem=st.mem∧a5 11 st s1∧s1.reg bJ=2 ^ H ∧
   s1.reg bm=0∧s1.reg aL=2*S∧s1.reg bc=3*S ∧
   s1.reg bh=4*S∧s1.reg br=5*S:=by
  dsimp only [ag]
  refine ac.weaken (T:=1+(4+(4+(4+4)))) ?_ (by omega) (fun _ h' => h')
  have hc0 : ac M (aC bm 0) st 1 fun c0 =>
     c0.mem=st.mem∧c0.reg bm=0∧(∀ r,r≠bm->c0.reg r=st.reg r) :=
   ⟨{ st with reg:=update st.reg bm (0 % M) },1,Eval.const bm 0 st,le_refl _,rfl,
     by simp [mLt (by omega : 0 < M)],fun r hne => by simp [uN hne]⟩
  refine ac.seq hc0 ?_
  intro c0 ⟨hm0,a20,hrc0⟩
  have hr0 : a5 11 st c0:=fun r hr => hrc0 r (by dsimp only [bm];omega)
  refine ac.seq (a9 (M:=M) (dst:=aL) (v:=2*S) Z Z
   (by rw [hr0 R_ZERO Z,hstd.z]) (by simp [hr0 ar Z,hK];repeat' apply And.intro <;> omega)
   (by simp [hr0 ar Z,hK]) (by omega)) ?_
  intro c1 ⟨hm1,hcm1,hrc1⟩
  have hr1 : a5 11 st c1:=hr0.trans (fun r hr => hrc1 r (by omega) (by dsimp only [aL];omega))
  refine ac.seq (a9 (M:=M) (dst:=bc) (v:=3*S) Z Z
   (by rw [hr1 R_ZERO Z,hstd.z]) (by simp [hr1 ar Z,hK];repeat' apply And.intro <;> omega)
   (by simp [hr1 ar Z,hK]) (by omega)) ?_
  intro c2 ⟨hm2,hcp2,hrc2⟩
  have hr2 : a5 11 st c2:=hr1.trans (fun r hr => hrc2 r (by omega) (by dsimp only [bc];omega))
  refine ac.seq (a9 (M:=M) (dst:=bh) (v:=4*S) Z Z
   (by rw [hr2 R_ZERO Z,hstd.z]) (by simp [hr2 ar Z,hK];repeat' apply And.intro <;> omega)
   (by simp [hr2 ar Z,hK]) (by omega)) ?_
  intro c3 ⟨hm3,hnm3,hrc3⟩
  have hr3 : a5 11 st c3:=hr2.trans (fun r hr => hrc3 r (by omega) (by dsimp only [bh];omega))
  refine ac.weaken (a9 (M:=M) (dst:=br) (v:=5*S) Z Z
   (by rw [hr3 R_ZERO Z,hstd.z]) (by simp [hr3 ar Z,hK];repeat' apply And.intro <;> omega)
   (by simp [hr3 ar Z,hK]) (by omega)) (le_refl _) ?_
  intro c4 ⟨hm4,hnp4,hrc4⟩
  exact ⟨by rw [hm4,hm3,hm2,hm1,hm0],
   hr3.trans (fun r hr => hrc4 r (by omega) (by dsimp only [br];omega)),
   by rw [hrc4 bJ Z Z,hrc3 bJ Z Z,hrc2 bJ Z Z,
        hrc1 bJ Z Z,hrc0 bJ Z,pp],
   by rw [hrc4 bm Z Z,hrc3 bm Z Z,hrc2 bm Z Z,
        hrc1 bm Z Z,a20],
   by rw [hrc4 aL Z Z,hrc3 aL Z Z,hrc2 aL Z Z,hcm1],
   by rw [hrc4 bc Z Z,hrc3 bc Z Z,hcp2],
   by rw [hrc4 bh Z Z,hnm3],hnp4⟩
 refine af.seq (af.ofBasic a1w) ?_
 intro s1 ⟨hm01,hr01,sw,a2B,hcm1,hcp1,hnm1,hnp1⟩
 suffices jL : ∀ (rem r cMeta cPool nMeta nPool : ℕ) (s : State),
   r+rem=H →
   ((cMeta=2*S∧cPool=3*S∧nMeta=4*S∧nPool=5*S) ∨
    (cMeta=4*S∧cPool=5*S∧nMeta=2*S∧nPool=3*S)) →
   a5 11 st s →
   s.reg bm=r->s.reg bJ=2 ^ (H - r) →
   s.reg aL=cMeta->s.reg bc=cPool →
   s.reg bh=nMeta->s.reg br=nPool →
   ct s.mem cMeta cPool ((aj^[r]) (ae n w)) →
   (∀ x,(x < S∨18*S ≤ x)->s.mem x=st.mem x) →
   af eng prog M _ (.whileLT bm d5 (bA [
     .basic (ag [
      ab cA (f1 (a0 bJ) (ad 2)),
      ab bB (a0 br),
      aC b4 0
     ]),
     .whileLT b4 cA (bA [
      .basic cC,
      cP,
      .basic cy
     ]),
     .basic cJ
   ])) s (rem*(4*W*P5)+2) fun st' =>
     a5 11 st st' ∧
     (∃ cm cp,(cm=2*S∧cp=3*S∨cm=4*S∧cp=5*S) ∧
      st'.reg aL=cm∧st'.reg bc=cp ∧
      st'.mem cm=cp∧st'.mem (cm+1)=(aG n w).length ∧
      aX st'.mem cp (aG n w)) ∧
     (∀ x,(x < S∨18*S ≤ x)->st'.mem x=st.mem x) by
  exact jL H 0 (2*S) (3*S) (4*S) (5*S) s1 (by omega) (Or.inl ⟨rfl,rfl,rfl,rfl⟩)
   hr01 a2B (by simpa using sw) hcm1 hcp1 hnm1 hnp1
   (by simpa [hm01] using xq) (fun x _ => by rw [hm01])
 intro rem
 induction rem with
 | zero =>
   intro r cMeta cPool nMeta nPool s hr hcfg hr0 hrnd _ hcm hcp _ _ htab fC
   have hreq : r=H:=by omega
   subst hreq
   simp only [zero_mul,Nat.zero_add]
   refine af.whileLT_done (by rw [hrnd,hr0 d5 Z,r9]) ?_
   refine ⟨hr0,⟨cMeta,cPool,hcfg.elim (fun h => Or.inl ⟨h.1,h.2.1⟩) (fun h => Or.inr ⟨h.1,h.2.1⟩),hcm,hcp,?_⟩,fC⟩
   have pV:=(cq hV H (le_refl H)).1
   change ((aj^[H]) (ae n w)).length=2 ^ (H - H) at pV
   simp only [Nat.sub_self,pow_zero] at pV
   have h0:=htab 0 (by omega)
   simp only [mul_zero,Nat.add_zero,er] at h0
   have hgb : ((aj^[H]) (ae n w)).getD 0 []=aG n w:=by
     unfold aG
     change ((aj^[H]) (ae n w)).getD 0 []=((aj^[H]) (ae n w)).headD []
     cases ((aj^[H]) (ae n w)) <;> rfl
   rw [hgb] at h0
   exact h0
 | succ rem ih_out =>
   intro r cMeta cPool nMeta nPool s hr hcfg hr0 hrnd hcnt hcm hcp hnm hnp htab fC
   set curL:=(aj^[r]) (ae n w)
   set nxtL:=(aj^[r+1]) (ae n w)
   have kR : nxtL=aj curL:=Function.iterate_succ_apply' aj r (ae n w)
   obtain ⟨my,mK,kj⟩:=cq hV r (by omega)
   obtain ⟨mq,_,mN⟩:=cq hV (r+1) (by omega)
   change curL.length=2 ^ (H - r) at my
   change ∀ G ∈ curL,aJ G∧(∀ g ∈ G,g ≤ n ^ C)∧G.prod ≤ (max (n ^ C) 1) ^ (2 ^ r)∧G.length ≤ 2 ^ r*L at mK
   change (curL.map List.length).sum ≤ 2 ^ H*L at kj
   change nxtL.length=2 ^ (H - (r+1)) at mq
   change (nxtL.map List.length).sum ≤ 2 ^ H*L at mN
   set half:=2 ^ (H - (r+1))
   have kn : 2 ^ (H - r)=2*half:=by
     dsimp only [half];rw [show H - r=(H - (r+1))+1 by omega,pow_succ']
   have td : 2 ^ (H - r) / 2=half:=by rw [kn];omega
   set szCap:=2 ^ r*L ^ 2
   have k8 : 1 ≤ szCap:=Nat.mul_pos (oP r 2 Z) (Nat.pow_pos gM)
   have hsz_le_max : szCap ≤ 2 ^ H*L ^ 2+1:=by
     have h1 : 2 ^ r ≤ 2 ^ H:=pR Z (by omega)
     have h2 : 2 ^ r*L ^ 2 ≤ 2 ^ H*L ^ 2:=mR _ h1
     dsimp only [szCap];omega
   have qR : a6 (2*szCap+1) ≤ hMax:=cE (by omega)
   have kX : 2 ^ a6 (2*szCap+1) ≤ 2 ^ hMax:=pR Z qR
   have qx : (a6 (2*szCap+1)+1)*2 ^ a6 (2*szCap+1)+10 < S :=
     lt_of_le_of_lt (aR (mM (by omega) kX) 10) gy
   have uF : 160*3 ^ pow3CeilExp (2 ^ a6 (2*szCap+1))+220 < S :=
     lt_of_le_of_lt (aR (mL 160 (pR Z (b6 kX))) 220) hU
   have uY : aB eng.C (a6 (2*szCap+1)) B ≤ aB eng.C hMax B:=by
     unfold aB
     apply Nat.add_le_add
     . exact mM (mL _ (by omega)) (pL (by omega) 2)
     . exact mR _ (by omega)
   let p5Cap:=5 ^ pow3CeilExp (6*szCap)
   have hp5Cap_pos : 1 ≤ p5Cap:=oP _ 5 Z
   have v7 : half*p5Cap ≤ 3*P5:=by
     have w2 : half*(6*szCap) ≤ 6*2 ^ H*L ^ 2:=by
      have hpow : 2 ^ (H - (r+1))*2 ^ r=2 ^ (H - 1):=by
       rw [← pow_add];congr 1;omega
      have h2le : 2 ^ (H - 1) ≤ 2 ^ H:=pR Z (by omega)
      calc half*(6*szCap)=6*(2 ^ (H - (r+1))*2 ^ r)*L ^ 2:=by dsimp only [half,szCap];ring
       _ = 6*2 ^ (H - 1)*L ^ 2:=by rw [hpow]
       _ ≤ 6*2 ^ H*L ^ 2:=mR _ (mL 6 h2le)
     have hdiv : half ≤ (6*2 ^ H*L ^ 2) / (6*szCap) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr w2
     exact le_trans (mR p5Cap hdiv)
      (cY (a:=6*2 ^ H*L ^ 2) (b:=6*szCap)
       (Nat.mul_pos (Nat.mul_pos Z rQ) (Nat.pow_pos gM)) (by omega))
   have hround_cost : 10+((half*(W*p5Cap)+2)+20)+2 ≤ 4*W*P5:=by
     have h1 : half*(W*p5Cap)=W*(half*p5Cap):=by ring
     have h2 : W*(half*p5Cap) ≤ W*(3*P5):=mL W v7
     have h3 : W*(3*P5)+W*P5=4*W*P5:=by ring
     have h4 : 34 ≤ W*P5:=le_trans (Z : 34 ≤ 80*1) (mM xC kT)
     omega
   refine af.weaken (T:=(10+((half*(W*p5Cap)+2)+20))+2+(rem*(4*W*P5)+2)) ?_
     (by
      have : (rem+1)*(4*W*P5)=4*W*P5+rem*(4*W*P5):=by ring
      omega) (fun _ h' => h')
   refine af.whileLT_step (P:=fun s3 =>
     a5 11 st s3∧s3.reg bm=r+1∧s3.reg bJ=half ∧
     s3.reg aL=nMeta∧s3.reg bc=nPool ∧
     s3.reg bh=cMeta∧s3.reg br=cPool ∧
     ct s3.mem nMeta nPool nxtL ∧
     (∀ x,(x < S∨18*S ≤ x)->s3.mem x=st.mem x))
     (by rw [hrnd,hr0 d5 Z,r9];omega) ?_ ?_
   .
     have vx : ac M (ag [
       ab cA (f1 (a0 bJ) (ad 2)),
       ab bB (a0 br),
       aC b4 0
      ]) s 10 fun s0 =>
       s0.mem=s.mem∧a5 13 s s0 ∧
       s0.reg cA=half∧s0.reg aL=cMeta∧s0.reg bc=cPool ∧
       s0.reg bh=nMeta∧s0.reg br=nPool ∧
       s0.reg bB=nPool∧s0.reg b4=0:=by
      dsimp only [ag]
      have hstd_s:=hr0.std Z hstd
      refine ac.weaken (T:=4+(2+1)) ?_ (by omega) (fun _ h' => h')
      refine ac.seq (a9 (M:=M) (dst:=cA) (v:=half) Z Z hstd_s.z
       (by simp [hcnt];refine ⟨?_,by omega⟩;have : 2 ^ (H - r) ≤ 2 ^ H:=pR Z (by omega);omega)
       (by simp [hcnt,td]) (by have : half ≤ 2 ^ H:=pR Z (by omega);omega)) ?_
      intro c1 ⟨hm1,hh1,hrc1⟩
      have hr1 : a5 13 s c1:=fun r' hr' => hrc1 r' (by omega) (by dsimp only [cA];omega)
      refine ac.seq (a9 (M:=M) (dst:=bB) (v:=nPool) Z Z
       (by rw [hr1 R_ZERO Z,hstd_s.z])
       (by simp [hrc1 br Z Z,hnp];rcases hcfg with ⟨_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ <;> omega)
       (by simp [hrc1 br Z Z,hnp])
       (by rcases hcfg with ⟨_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ <;> omega)) ?_
      intro c2 ⟨hm2,hnt2,hrc2⟩
      have hr2 : a5 13 s c2:=hr1.trans (fun r' hr' => hrc2 r' (by omega) (by dsimp only [bB];omega))
      have hc3 : ac M (aC b4 0) c2 1 fun c3 =>
         c3.mem=c2.mem∧c3.reg b4=0∧(∀ r',r'≠b4->c3.reg r'=c2.reg r') :=
       ⟨{ c2 with reg:=update c2.reg b4 (0 % M) },1,Eval.const b4 0 c2,le_refl _,rfl,
         by simp [mLt (by omega : 0 < M)],fun r' hne => by simp [uN hne]⟩
      refine ac.weaken hc3 (le_refl _) ?_
      intro c3 ⟨hm3,hp3,hrc3⟩
      exact ⟨by rw [hm3,hm2,hm1],hr2.trans (fun r' hr' => hrc3 r' (by dsimp only [b4];omega)),
       by rw [hrc3 cA Z,hrc2 cA Z Z,hh1],
       by rw [hrc3 aL Z,hrc2 aL Z Z,hrc1 aL Z Z,hcm],
       by rw [hrc3 bc Z,hrc2 bc Z Z,hrc1 bc Z Z,hcp],
       by rw [hrc3 bh Z,hrc2 bh Z Z,hrc1 bh Z Z,hnm],
       by rw [hrc3 br Z,hrc2 br Z Z,hrc1 br Z Z,hnp],
       by rw [hrc3 bB Z,hnt2],hp3⟩
     refine af.seq (af.ofBasic vx) ?_
     intro s0 ⟨xx,hr_s0,qm,hcm0,hcp0,hnm0,hnp0,hnt0,hp0⟩
     have gr : ∀ (b_in prem k : ℕ) (si : State),
       k+prem=half →
       a5 18 s0 si →
       si.reg b4=k →
       si.reg bB=nPool+aK nxtL k →
       ct si.mem cMeta cPool curL →
       (∀ j < k,si.mem (nMeta+2*j)=nPool+aK nxtL j ∧
         si.mem (nMeta+2*j+1)=(nxtL.getD j []).length ∧
         aX si.mem (nPool+aK nxtL j) (nxtL.getD j [])) →
       (∀ x,(x < S∨18*S ≤ x)->si.mem x=st.mem x) →
       af eng prog M b_in (.whileLT b4 cA (bA [
         .basic cC,
         cP,
         .basic cy
       ])) si (prem*(W*p5Cap)+2) fun si' =>
         a5 18 s0 si' ∧
         ct si'.mem nMeta nPool nxtL ∧
         (∀ x,(x < S∨18*S ≤ x)->si'.mem x=st.mem x):=by
      intro b_in prem
      induction prem with
      | zero =>
         intro k si hk hr_si pZ _ _ j5 tE
         have hkeq : k=half:=by omega
         subst hkeq
         simp only [zero_mul,Nat.zero_add]
         refine af.whileLT_done (by rw [pZ,hr_si cA Z,qm])
          ⟨hr_si,fun j hj => j5 j (by rw [mq] at hj;exact hj),tE⟩
      | succ prem ih_in =>
         intro k si hk hr_si pZ uL nR j5 tE
         have hr_st_si : a5 11 st si:=hr0.trans ((hr_s0.mono Z).trans (hr_si.mono Z))
         have hstd_si:=hr_st_si.std Z hstd
         have nv : k < nxtL.length:=by rw [mq];omega
         have qp : 2*k < curL.length:=by rw [my,kn];omega
         have kZ : 2*k+1 < curL.length:=by rw [my,kn];omega
         set A:=curL.getD (2*k) []
         set B_l:=curL.getD (2*k+1) []
         have hA_inv:=mK A (dA curL [] qp)
         have hB_inv:=mK B_l (dA curL [] kZ)
         have gm : nxtL.getD k []=b7 A B_l:=by
          rw [kR];exact es curL k kZ
         have htabA:=nR (2*k) qp
         have htabB:=nR (2*k+1) kZ
         have vN : A.length ≤ szCap:=le_trans hA_inv.2.2.2 (mL _ (by rw [sq];exact Nat.le_mul_of_pos_right L gM))
         have q6 : B_l.length ≤ szCap:=le_trans hB_inv.2.2.2 (mL _ (by rw [sq];exact Nat.le_mul_of_pos_right L gM))
         have fT : ∀ lvl ≤ a6 A.length,(ap A B_l (a6 A.length) lvl).length ≤ szCap:=fun lvl hlvl => by
          have h1 : (ap A B_l (a6 A.length) lvl).length ≤ B_l.length*L :=
           cz hA_inv.1 hB_inv.2.1 hlvl
          have h2 : B_l.length*L ≤ (2 ^ r*L)*L:=mR L hB_inv.2.2.2
          have h3 : (2 ^ r*L)*L=szCap:=by dsimp only [szCap];ring
          omega
         have mT : (an A B_l).length ≤ szCap:=by
          rw [← bw (aA A.length),List.length_map]
          exact le_trans (List.length_filter_le _ _) (fT 0 (Nat.zero_le _))
         have hpoolA_le : aK curL (2*k)+A.length ≤ 2 ^ H*L :=
          le_trans (cK qp) kj
         have hpoolB_le : aK curL (2*k+1)+B_l.length ≤ 2 ^ H*L :=
          le_trans (cK kZ) kj
         have hpoolN_le : aK nxtL k+(nxtL.getD k []).length ≤ 2 ^ H*L :=
          le_trans (cK nv) mN
         have hpoolN_off : aK nxtL k ≤ 2 ^ H*L:=le_trans (dn nxtL k) mN
         have qt : (40+(aB eng.C (a6 (2*szCap+1)) B*p5Cap+20))+2 +
           (prem*(W*p5Cap)+2) ≤ (prem+1)*(W*p5Cap)+2:=by
          have h1 : (prem+1)*(W*p5Cap)=W*p5Cap+prem*(W*p5Cap):=by ring
          have h2 : aB eng.C (a6 (2*szCap+1)) B*p5Cap+62 ≤ W*p5Cap:=by
           have ha : aB eng.C (a6 (2*szCap+1)) B*p5Cap ≤ aB eng.C hMax B*p5Cap :=
            mR p5Cap uY
           have hb : W*p5Cap=aB eng.C hMax B*p5Cap+80*p5Cap:=by dsimp only [W];ring
           omega
          omega
         refine af.weaken (T:=(40+(aB eng.C (a6 (2*szCap+1)) B*p5Cap+20))+2 +
           (prem*(W*p5Cap)+2)) ?_ qt (fun _ h' => h')
         refine af.whileLT_step (P:=fun si3 =>
          a5 18 s0 si3∧si3.reg b4=k+1∧si3.reg bB=nPool+aK nxtL (k+1) ∧
          ct si3.mem cMeta cPool curL ∧
          (∀ j < k+1,si3.mem (nMeta+2*j)=nPool+aK nxtL j ∧
           si3.mem (nMeta+2*j+1)=(nxtL.getD j []).length ∧
           aX si3.mem (nPool+aK nxtL j) (nxtL.getD j [])) ∧
          (∀ x,(x < S∨18*S ≤ x)->si3.mem x=st.mem x))
          (by rw [pZ,hr_si cA Z,qm];omega) ?_ ?_
         .
          have sn : cMeta+4*k=cMeta+2*(2*k):=by omega
          have mv : cMeta+4*k+2=cMeta+2*(2*k+1):=by omega
          have mv' : cMeta+4*k+3=cMeta+2*(2*k+1)+1:=by omega
          have h2k_lt_S : 4*k+4 < S:=by
           have : 4*k+4 ≤ 2*2 ^ H+4:=by
            have : 2*half ≤ 2 ^ H:=by rw [← kn];exact pR Z (by omega)
            omega
           omega
          refine af.seq (af.ofBasic (em (M:=M) (cMeta:=cMeta) (k:=k)
           (nTop:=nPool+aK nxtL k)
           (aPtr:=cPool+aK curL (2*k)) (aLen:=A.length)
           (bPtr:=cPool+aK curL (2*k+1)) (bLen:=B_l.length)
           hstd_si.z (by rw [hr_si aL Z,hcm0]) pZ uL
           (by rw [sn];exact htabA.1) (by rw [sn];exact htabA.2.1)
           (by rw [mv];exact htabB.1) (by rw [mv'];exact htabB.2.1)
           (by rcases hcfg with ⟨rfl,_,_,_⟩ | ⟨rfl,_,_,_⟩ <;> omega)
           (by rcases hcfg with ⟨_,rfl,_,rfl⟩ | ⟨_,rfl,_,rfl⟩ <;> omega))) ?_
          intro si1 ⟨jw,hr_si1,hap1,hal1,hbp1,hbl1,hop1⟩
          have hr_st_si1 : a5 11 st si1:=hr_st_si.trans (hr_si1.mono Z)
          refine af.seq (ey (eng:=eng) (prog:=prog) (M:=M) (B:=B) (S:=S)
           (aPtr:=cPool+aK curL (2*k)) (bPtr:=cPool+aK curL (2*k+1))
           (outPtr:=nPool+aK nxtL k) (szCap:=szCap) (A:=A) (B_l:=B_l) (st:=si1)
           hB hM4 (hr_st_si1.std Z hstd) (by rw [hr_st_si1 ar Z,hK])
           (by rw [hr_st_si1 az Z,sD])
           hap1 hal1 hbp1 hbl1 hop1 hA_inv.1 hB_inv.1
           (fun a ha => lt_of_le_of_lt (hA_inv.2.1 a ha) hF)
           (fun b hb => lt_of_le_of_lt (hB_inv.2.1 b hb) hF)
           (by rw [jw];exact htabA.2.2) (by rw [jw];exact htabB.2.2)
           k8 vN q6 fT
           (by rcases hcfg with ⟨_,rfl,_,rfl⟩ | ⟨_,rfl,_,rfl⟩ <;> omega)
           (by rcases hcfg with ⟨_,rfl,_,rfl⟩ | ⟨_,rfl,_,rfl⟩ <;> omega)
           (by rcases hcfg with ⟨_,rfl,_,rfl⟩ | ⟨_,rfl,_,rfl⟩ <;> omega)
           (by rcases hcfg with ⟨_,rfl,_,rfl⟩ | ⟨_,rfl,_,rfl⟩ <;> omega)
           (by rcases hcfg with ⟨_,rfl,_,rfl⟩ | ⟨_,rfl,_,rfl⟩ <;> omega)
           (by rcases hcfg with ⟨_,rfl,_,rfl⟩ | ⟨_,rfl,_,rfl⟩ <;> omega)
           (by rcases hcfg with ⟨_,rfl,_,rfl⟩ | ⟨_,rfl,_,rfl⟩ <;> [exact Or.inr (by omega);exact Or.inl (by omega)])
           (by rcases hcfg with ⟨_,rfl,_,rfl⟩ | ⟨_,rfl,_,rfl⟩ <;> [exact Or.inr (by omega);exact Or.inl (by omega)])
           hM_S (by omega) qx uF) ?_
          intro si2 ⟨hr_si2,hol2,gA,q2⟩
          have hr_si_2 : a5 20 si si2:=hr_si1.trans (hr_si2.mono Z)
          have hr_st_si2 : a5 11 st si2:=hr_st_si.trans (hr_si_2.mono Z)
          have h2k_nm_lt : 2*k+2 < S:=by
           have : 2*k+2 ≤ 2*2 ^ H+2:=by
            have : 2*half ≤ 2 ^ H:=by rw [← kn];exact pR Z (by omega)
            omega
           omega
          refine af.weaken (af.ofBasic (eh (M:=M) (nMeta:=nMeta) (k:=k)
           (nTop:=nPool+aK nxtL k) (outLen:=(b7 A B_l).length) (st:=si2)
           (hr_st_si2.std Z hstd).z (hr_st_si2.std Z hstd).one
           (by rw [hr_si_2 bh Z,hr_si bh Z,hnm0])
           (by rw [hr_si_2 b4 Z,pZ])
           (by rw [hr_si_2 bB Z,uL]) hol2
           (by rcases hcfg with ⟨_,_,rfl,_⟩ | ⟨_,_,rfl,_⟩ <;> omega)
           (by rw [← gm];rcases hcfg with ⟨_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ <;> omega)
           (by omega))) (le_refl _) ?_
          intro si3 ⟨yO,hnt3,hk3,a0g,a0J,gw⟩
          have w6 : a5 18 s0 si3:=hr_si.trans ((hr_si_2.mono Z).trans yO)
          have hnt3' : si3.reg bB=nPool+aK nxtL (k+1):=by
           rw [hnt3,cI nv,gm];omega
          have je : ∀ x,cMeta ≤ x->x < cMeta+S->si3.mem x=si.mem x:=fun x hx1 hx2 => by
           rw [gw x (by rcases hcfg with ⟨rfl,_,rfl,_⟩ | ⟨rfl,_,rfl,_⟩ <;> omega),
            gA x (Or.inr (by rcases hcfg with ⟨rfl,_,_,_⟩ | ⟨rfl,_,_,_⟩ <;> omega))
             (Or.inl (by rcases hcfg with ⟨rfl,_,_,_⟩ | ⟨rfl,_,_,_⟩ <;> omega))
             (by rw [← gm];rcases hcfg with ⟨rfl,_,_,rfl⟩ | ⟨rfl,_,_,rfl⟩ <;> [exact Or.inl (by omega);exact Or.inr (by omega)]),
            jw]
          have kP : ∀ x,cPool ≤ x->x < cPool+S->si3.mem x=si.mem x:=fun x hx1 hx2 => by
           rw [gw x (by rcases hcfg with ⟨_,rfl,rfl,_⟩ | ⟨_,rfl,rfl,_⟩ <;> omega),
            gA x (Or.inr (by rcases hcfg with ⟨_,rfl,_,_⟩ | ⟨_,rfl,_,_⟩ <;> omega))
             (Or.inl (by rcases hcfg with ⟨_,rfl,_,_⟩ | ⟨_,rfl,_,_⟩ <;> omega))
             (by rw [← gm];rcases hcfg with ⟨_,rfl,_,rfl⟩ | ⟨_,rfl,_,rfl⟩ <;> [exact Or.inl (by omega);exact Or.inr (by omega)]),
            jw]
          refine ⟨w6,hk3,hnt3',?_,?_,?_⟩
          .
           intro j hj
           have hj_off : aK curL j+(curL.getD j []).length ≤ 2 ^ H*L :=
            le_trans (cK hj) kj
           have hj2 : 2*j+1 < S:=by
            have : 2 ^ (H - r) ≤ 2 ^ H:=pR Z (by omega)
            omega
           have hcur_j:=nR j hj
           refine ⟨by rw [je _ (by omega) (by omega)];exact hcur_j.1,
            by rw [je _ (by omega) (by omega)];exact hcur_j.2.1,
            fun i hi => by rw [kP _ (by omega) (by omega)];exact hcur_j.2.2 i hi⟩
          .
           intro j hj
           by_cases hjk : j=k
           .
            subst hjk
            refine ⟨a0g,by rw [a0J,gm],fun i hi => by
             rw [gw _ (by rw [gm] at hi;rcases hcfg with ⟨_,_,rfl,rfl⟩ | ⟨_,_,rfl,rfl⟩ <;> omega)]
             rw [gm] at hi ⊢;exact q2 i hi⟩
           .
            have gP : j < k:=by omega
            have hj_prev:=j5 j gP
            have z3 : aK nxtL j+(nxtL.getD j []).length ≤ aK nxtL k:=by
             rw [← cI (by omega : j < nxtL.length)]
             have hsub : nxtL.take k=nxtL.take (j+1) ++ (nxtL.drop (j+1)).take (k - (j+1)):=by
              rw [← List.take_add,show j+1+(k - (j+1))=k by omega]
             unfold aK;rw [hsub,List.map_append,List.sum_append];omega
            refine ⟨?_,?_,?_⟩
            .
             rw [gw _ (Or.inl (by omega)),
              gA _ (Or.inr (by rcases hcfg with ⟨_,_,rfl,_⟩ | ⟨_,_,rfl,_⟩ <;> omega))
               (Or.inl (by rcases hcfg with ⟨_,_,rfl,_⟩ | ⟨_,_,rfl,_⟩ <;> omega))
               (by rw [← gm];rcases hcfg with ⟨_,_,rfl,rfl⟩ | ⟨_,_,rfl,rfl⟩ <;> omega),
              jw]
             exact hj_prev.1
            .
             rw [gw _ (Or.inl (by omega)),
              gA _ (Or.inr (by rcases hcfg with ⟨_,_,rfl,_⟩ | ⟨_,_,rfl,_⟩ <;> omega))
               (Or.inl (by rcases hcfg with ⟨_,_,rfl,_⟩ | ⟨_,_,rfl,_⟩ <;> omega))
               (by rw [← gm];rcases hcfg with ⟨_,_,rfl,rfl⟩ | ⟨_,_,rfl,rfl⟩ <;> omega),
              jw]
             exact hj_prev.2.1
            .
             intro i hi
             rw [gw _ (by rcases hcfg with ⟨_,_,rfl,rfl⟩ | ⟨_,_,rfl,rfl⟩ <;> omega),
              gA _ (Or.inr (by rcases hcfg with ⟨_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ <;> omega))
               (Or.inl (by rcases hcfg with ⟨_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ <;> omega))
               (Or.inl (by omega)),
              jw]
             exact hj_prev.2.2 i hi
          .
           intro x hx
           rw [gw x (by rcases hcfg with ⟨_,_,rfl,_⟩ | ⟨_,_,rfl,_⟩ <;> rcases hx with h' | h' <;> omega),
            gA x (by rcases hx with h' | h' <;> omega) (by rcases hx with h' | h' <;> omega)
             (by rw [← gm];rcases hcfg with ⟨_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ <;> rcases hx with h' | h' <;> omega),
            jw]
           exact tE x hx
         .
          intro si_n ⟨hr_n,hk_n,a0b,zn,x1,hm_n⟩
          exact ih_in (k+1) si_n (by omega) hr_n hk_n a0b zn x1 hm_n
     refine af.seq (gr _ half 0 s0 (by omega) (fun _ _ => rfl) hp0
      (by simp [er,hnt0]) (by rw [xx];exact htab)
      (fun j hj => by omega) (fun x hx => by rw [xx];exact fC x hx)) ?_
     intro si1 ⟨hr_s0_1,t0,qv⟩
     have hr_s_1 : a5 13 s si1:=hr_s0.trans (hr_s0_1.mono Z)
     have hr_st_1 : a5 11 st si1:=hr0.trans (hr_s_1.mono Z)
     have hstd_1:=hr_st_1.std Z hstd
     refine af.weaken (af.ofBasic (ee (M:=M)
      (cMeta:=cMeta) (nMeta:=nMeta) (cPool:=cPool) (nPool:=nPool) (half:=half) (rnd:=r)
      hstd_1.z hstd_1.one
      (by rw [hr_s0_1 aL Z,hcm0]) (by rw [hr_s0_1 bh Z,hnm0])
      (by rw [hr_s0_1 bc Z,hcp0]) (by rw [hr_s0_1 br Z,hnp0])
      (by rw [hr_s0_1 cA Z,qm]) (by rw [hr_s_1 bm Z,hrnd])
      (by
       have hr1_lt : r+1 ≤ 2 ^ H:=le_trans (by omega : r+1 ≤ H+1) (be H)
       have a2t : half ≤ 2 ^ H:=pR Z (by omega)
       rcases hcfg with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ <;> omega))) (le_refl _) ?_
     intro s3 ⟨hm_3,a02,hcm3,hnm3,hcp3,hnp3,mF,vp⟩
     exact ⟨hr_st_1.trans a02,vp,mF,hcm3,hcp3,hnm3,hnp3,
      by rw [hm_3];exact t0,fun x hx => by rw [hm_3];exact qv x hx⟩
   .
     intro s3 ⟨z1,vp,mF,hcm3,hcp3,hnm3,hnp3,a1f,hm3⟩
     exact ih_out (r+1) nMeta nPool cMeta cPool s3 (by omega)
      (hcfg.elim (fun h => Or.inr ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩) (fun h => Or.inl ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩))
      z1 vp mF hcm3 hcp3 hnm3 hnp3 a1f hm3
lemma d9 (n : ℕ) (w : Fin n->Fin n->ℕ) :
  inputMemory n w 0=n ∧
  aX (inputMemory n w) 1 (bf n w) ∧
  (∀ a,1+n*n ≤ a->inputMemory n w a=0):=by
 refine ⟨rfl,?_,?_⟩
 .
  intro k hk
  rw [ca] at hk
  have jN : 0 < n:=Nat.pos_of_ne_zero (fun h0 => by subst h0;simp at hk)
  have hi : k / n < n:=Nat.div_lt_of_lt_mul hk
  have hj : k % n < n:=Nat.mod_lt k jN
  have hkeq : k=(k / n)*n+k % n:=by rw [mul_comm];exact (Nat.div_add_mod k n).symm
  have h1 : inputMemory n w (1+k)=w ⟨k / n,hi⟩ ⟨k % n,hj⟩:=by
   rw [show 1+k=k+1 by omega,inputMemory]
   simp [hi,hj]
  rw [h1]
  have hg:=dh n w ⟨k / n,hi⟩ ⟨k % n,hj⟩
  dsimp only at hg
  rw [← hkeq] at hg
  exact hg.symm
 .
  intro a ha
  obtain ⟨k,rfl⟩ : ∃ k,a=k+1:=⟨a - 1,by omega⟩
  rw [inputMemory]
  by_cases hn0 : n=0
  . subst hn0;simp
  .
   have hnot : ¬ k / n < n:=by
    intro hlt
    have h1 : k < n*n:=by
     have:=Nat.div_add_mod k n
     have:=Nat.mod_lt k (by omega : 0 < n)
     have : n*(k / n)+n ≤ n*n:=by
      calc n*(k / n)+n=n*(k / n+1):=by ring
       _ ≤ n*n:=mL n (by omega)
     omega
    omega
   simp [hnot]
def dP (accReg baseReg : ℕ) : ℕ->Stmt
 | 0 => .nop
 | k+1 => .seq (fu accReg accReg baseReg) (dP accReg baseReg k)
lemma e4 {M accReg baseReg : ℕ} (hne : accReg≠baseReg) :
  ∀ (k a b : ℕ) (st : State),
   st.reg accReg=a->st.reg baseReg=b->a*b ^ k < M->(k=0∨1 ≤ b) →
   ac M (dP accReg baseReg k) st k fun st' =>
    st'.mem=st.mem∧st'.reg accReg=a*b ^ k ∧
    (∀ r,r≠accReg->st'.reg r=st.reg r):=by
 intro k
 induction k with
 | zero =>
   intro a b st ha _ _ _
   exact ⟨st,0,Eval.nop st,le_refl _,rfl,by simpa using ha,fun _ _ => rfl⟩
 | succ k ih =>
   intro a b st ha hb hlt hpos
   have hb1 : 1 ≤ b:=hpos.elim (by omega) id
   have zt : a*b < M:=by
    have h1 : a*b ≤ a*b ^ (k+1):=by
     rw [pow_succ']
     exact mL a (Nat.le_mul_of_pos_right b (oP k b hb1))
    omega
   have h1 : ac M (fu accReg accReg baseReg) st 1 fun s1 =>
     s1.mem=st.mem∧s1.reg accReg=a*b∧(∀ r,r≠accReg->s1.reg r=st.reg r) :=
    ⟨{ st with reg:=update st.reg accReg (wordOp M .mul (st.reg accReg) (st.reg baseReg)) },
     1,Eval.binop .mul accReg accReg baseReg st,le_refl _,rfl,
     by simp [wordOp,ha,hb,mLt zt],fun r hr => by simp [uN hr]⟩
   refine ac.weaken (T:=1+k) ?_ (by omega) (fun _ h => h)
   refine ac.seq h1 ?_
   intro s1 ⟨hm1,ha1,hr1⟩
   have h2:=ih (a*b) b s1 ha1 (by rw [hr1 baseReg (Ne.symm hne),hb])
    (by rw [mul_assoc,← pow_succ'];exact hlt) (Or.inr hb1)
   refine ac.weaken h2 (le_refl _) ?_
   intro s2 ⟨hm2,ha2,hr2⟩
   exact ⟨by rw [hm2,hm1],by rw [ha2,mul_assoc,← pow_succ'],fun r hr => by rw [hr2 r hr,hr1 r hr]⟩
def dS (C : ℕ) : Stmt :=
 ag [
  aC R_ZERO 0,
  aC R_ONE 1,
  aC R_TWO 2,
  aC R_THREE 3,
  fr R_N R_ZERO,
  fu cF R_N R_N,
  bN a8 R_N R_TWO,
  aC R_B 16,
  dP R_B a8 (C+1),
  aC ar (1000*(C+2) ^ 3),
  dP ar a8 5,
  aC am 10000,
  bN ar ar am,
  bN az ar R_ZERO,
  db cF d5 bJ
 ]
lemma eM (C n : ℕ) (w : Fin n->Fin n->ℕ) :
  let st0 : State:=⟨fun _ => 0,inputMemory n w⟩
  let M:=e9 C n
  let H:=a6 (n*n)
  ac M (dS C) st0 (C+4*H+30) fun st1 =>
    st1.mem=inputMemory n w ∧
    StdRegs (bQ C n) st1 ∧
    st1.reg R_N=n ∧
    st1.reg cF=n*n ∧
    st1.reg d5=H ∧
    st1.reg ar=paramS C n ∧
    st1.reg az=paramS C n ∧
    st1.reg bJ=2 ^ H:=by
 intro st0 M H
 have hM_S : 20*paramS C n+100 < M:=lt_trans (by omega) (cw C n)
 have hM_B : bQ C n < M:=by
  have h4:=cD C n
  have hB:=d3 C n
  have : bQ C n ≤ (bQ C n) ^ 4:=by
    calc bQ C n=(bQ C n) ^ 1:=(pow_one _).symm
     _ ≤ (bQ C n) ^ 4:=pR (by omega) Z
  omega
 have kD:=(ch C n).1
 have yp : paramS C n=1000*(C+2) ^ 3*(n+2) ^ 5+10000:=rfl
 have hn2_lt_S : n*n+10 < paramS C n:=by
  have : n*n ≤ (n+2) ^ 5:=by
    calc n*n=n ^ 2:=(sq n).symm
     _ ≤ (n+2) ^ 2:=pL (by omega) 2
     _ ≤ (n+2) ^ 5:=pR (by omega) Z
  have hC3 : 1 ≤ (C+2) ^ 3:=oP 3 _ (by omega)
  have hmul : 1000*(n+2) ^ 5 ≤ 1000*(C+2) ^ 3*(n+2) ^ 5:=by
    calc 1000*(n+2) ^ 5=1000*1*(n+2) ^ 5:=by ring
     _ ≤ 1000*(C+2) ^ 3*(n+2) ^ 5:=mR _ (mL 1000 hC3)
  omega
 have wO : n+2 < paramS C n:=by
  have : n+2 ≤ (n+2) ^ 5:=le_trans (by simp) (pR (by omega) (Z : 1 ≤ 5))
  have hC3 : 1 ≤ (C+2) ^ 3:=oP 3 _ (by omega)
  have hmul : 1000*(n+2) ^ 5 ≤ 1000*(C+2) ^ 3*(n+2) ^ 5:=by
    calc 1000*(n+2) ^ 5=1000*1*(n+2) ^ 5:=by ring
     _ ≤ 1000*(C+2) ^ 3*(n+2) ^ 5:=mR _ (mL 1000 hC3)
  omega
 have sF : 1000*(C+2) ^ 3 < M:=by
  have : 1 ≤ (n+2) ^ 5:=oP 5 _ (by omega)
  have : 1000*(C+2) ^ 3*1 ≤ 1000*(C+2) ^ 3*(n+2) ^ 5:=mL _ this
  omega
 have tu : 2 ^ H+2 < M:=by
  have : 2*2 ^ H+10 < paramS C n:=(ch C n).2.2.2.2.2.2.1
  omega
 dsimp only [dS,ag]
 refine ac.weaken (T:=1+(1+(1+(1+(1+(1+(1+(1+((C+1)+(1+(5+(1+(1+(1+(4*H+6)))))))))))))))
  ?_ (by omega) (fun _ h => h)
 have rConst : ∀ (dst v : ℕ) (s : State),v < M->ac M (aC dst v) s 1 fun s' =>
    s'.mem=s.mem∧s'.reg dst=v∧(∀ r,r≠dst->s'.reg r=s.reg r):=fun dst v s hv =>
  ⟨{ s with reg:=update s.reg dst (v % M) },1,Eval.const dst v s,le_refl _,rfl,
    by simp [mLt hv],fun r hr => by simp [uN hr]⟩
 refine ac.seq (rConst R_ZERO 0 st0 (by omega)) ?_;intro c1 ⟨hm1,hz1,_⟩
 refine ac.seq (rConst R_ONE 1 c1 (by omega)) ?_;intro c2 ⟨hm2,ho2,hr2⟩
 refine ac.seq (rConst R_TWO 2 c2 (by omega)) ?_;intro c3 ⟨hm3,h2_3,hr3⟩
 refine ac.seq (rConst R_THREE 3 c3 (by omega)) ?_;intro c4 ⟨hm4,h3_4,hr4⟩
 have h4_z : c4.reg R_ZERO=0:=by rw [hr4 R_ZERO Z,hr3 R_ZERO Z,hr2 R_ZERO Z,hz1]
 have h4_1 : c4.reg R_ONE=1:=by rw [hr4 R_ONE Z,hr3 R_ONE Z,ho2]
 have h4_2 : c4.reg R_TWO=2:=by rw [hr4 R_TWO Z,h2_3]
 have h4_m : c4.mem=inputMemory n w:=by rw [hm4,hm3,hm2,hm1]
 have a1t : ac M (fr R_N R_ZERO) c4 1 fun c5 =>
    c5.mem=inputMemory n w∧c5.reg R_N=n∧(∀ r,r≠R_N->c5.reg r=c4.reg r) :=
  ⟨{ c4 with reg:=update c4.reg R_N (c4.mem (c4.reg R_ZERO)) },1,Eval.load R_N R_ZERO c4,le_refl _,
    h4_m,by simp [h4_m,h4_z,inputMemory],fun r hr => by simp [uN hr]⟩
 refine ac.seq a1t ?_;intro c5 ⟨hm5,hn5,hr5⟩
 have zd : ac M (fu cF R_N R_N) c5 1 fun c6 =>
    c6.mem=inputMemory n w∧c6.reg cF=n*n∧(∀ r,r≠cF->c6.reg r=c5.reg r) :=
  ⟨{ c5 with reg:=update c5.reg cF (wordOp M .mul (c5.reg R_N) (c5.reg R_N)) },1,
    Eval.binop .mul cF R_N R_N c5,le_refl _,hm5,
    by simp [wordOp,hn5,mLt (by omega : n*n < M)],fun r hr => by simp [uN hr]⟩
 refine ac.seq zd ?_;intro c6 ⟨hm6,a0F,hr6⟩
 have xT : ac M (bN a8 R_N R_TWO) c6 1 fun c7 =>
    c7.mem=inputMemory n w∧c7.reg a8=n+2∧(∀ r,r≠a8->c7.reg r=c6.reg r) :=
  ⟨{ c6 with reg:=update c6.reg a8 (wordOp M .add (c6.reg R_N) (c6.reg R_TWO)) },1,
    Eval.binop .add a8 R_N R_TWO c6,le_refl _,hm6,
    by simp [wordOp,hr6 R_N Z,hn5,hr6 R_TWO Z,hr5 R_TWO Z,h4_2,
     mLt (by omega : n+2 < M)],
    fun r hr => by simp [uN hr]⟩
 refine ac.seq xT ?_;intro c7 ⟨hm7,xg,hr7⟩
 refine ac.seq (rConst R_B 16 c7 (by omega)) ?_;intro c8 ⟨hm8,hb8,hr8⟩
 refine ac.seq (e4 (M:=M) (accReg:=R_B) (baseReg:=a8) Z (C+1) 16 (n+2) c8
  hb8 (by rw [hr8 a8 Z,xg]) hM_B (Or.inr (by omega))) ?_
 intro c9 ⟨hm9,hb9,hr9⟩
 refine ac.seq (rConst ar (1000*(C+2) ^ 3) c9 sF) ?_;intro c10 ⟨hm10,hS10,hr10⟩
 have qS : c10.reg a8=n+2:=by
  rw [hr10 a8 Z,hr9 a8 Z,hr8 a8 Z,xg]
 refine ac.seq (e4 (M:=M) (accReg:=ar) (baseReg:=a8) Z 5 (1000*(C+2) ^ 3) (n+2) c10
  hS10 qS (by omega) (Or.inr (by omega))) ?_
 intro c11 ⟨hm11,hS11,hr11⟩
 refine ac.seq (rConst am 10000 c11 (by omega)) ?_;intro c12 ⟨hm12,qn,hr12⟩
 have a0a : ac M (bN ar ar am) c12 1 fun c13 =>
    c13.mem=c12.mem∧c13.reg ar=paramS C n∧(∀ r,r≠ar->c13.reg r=c12.reg r) :=
  ⟨{ c12 with reg:=update c12.reg ar (wordOp M .add (c12.reg ar) (c12.reg am)) },1,
    Eval.binop .add ar ar am c12,le_refl _,rfl,
    by
      simp only [uS,wordOp,hr12 ar Z,hS11,qn]
      rw [← yp,mLt (by omega : paramS C n < M)],
    fun r hr => by simp [uN hr]⟩
 refine ac.seq a0a ?_;intro c13 ⟨hm13,hS13,hr13⟩
 have xI : c13.reg R_ZERO=0:=by
  rw [hr13 R_ZERO Z,hr12 R_ZERO Z,hr11 R_ZERO Z,hr10 R_ZERO Z,
     hr9 R_ZERO Z,hr8 R_ZERO Z,hr7 R_ZERO Z,hr6 R_ZERO Z,
     hr5 R_ZERO Z,h4_z]
 have xV : ac M (bN az ar R_ZERO) c13 1 fun c14 =>
    c14.mem=c13.mem∧c14.reg az=paramS C n∧(∀ r,r≠az->c14.reg r=c13.reg r) :=
  ⟨{ c13 with reg:=update c13.reg az (wordOp M .add (c13.reg ar) (c13.reg R_ZERO)) },1,
    Eval.binop .add az ar R_ZERO c13,le_refl _,rfl,
    by simp [wordOp,hS13,xI,mLt (by omega : paramS C n < M)],
    fun r hr => by simp [uN hr]⟩
 refine ac.seq xV ?_;intro c14 ⟨hm14,a0Y,hr14⟩
 have hY : ∀ r < 8,r≠R_B->c14.reg r=c6.reg r:=fun r hr hneB => by
  rw [hr14 r (by dsimp only [az];omega),hr13 r (by dsimp only [ar,fp];omega),
     hr12 r (by dsimp only [am];omega),hr11 r (by dsimp only [ar,fp];omega),
     hr10 r (by dsimp only [ar,fp];omega),hr9 r hneB,hr8 r hneB,hr7 r (by dsimp only [a8];omega)]
 have xr : c14.reg R_ONE=1:=by rw [hY R_ONE Z Z,hr6 R_ONE Z,hr5 R_ONE Z,h4_1]
 have vA : c14.reg cF=n*n:=by rw [hY cF Z Z,a0F]
 refine ac.weaken (dv (M:=M) (lenReg:=cF) (hReg:=d5) (p2Reg:=bJ)
  (len:=n*n) Z Z Z Z Z xr vA tu) (le_refl _) ?_
 intro c15 ⟨hm15,hH15,yC,hr15⟩
 have gV : ∀ r < 11,r≠d5->c15.reg r=c14.reg r:=fun r hr hneH =>
  hr15 r hneH (by dsimp only [bJ];omega)
 have a1E : c15.reg R_B=bQ C n:=by
  rw [gV R_B Z Z,hr14 R_B Z,hr13 R_B Z,
     hr12 R_B Z,hr11 R_B Z,hr10 R_B Z,hb9];rfl
 refine ⟨by rw [hm15,hm14,hm13,hm12,hm11,hm10,hm9,hm8,hm7],
  ⟨by rw [gV R_ZERO Z Z,hr14 R_ZERO Z,xI],
   by rw [gV R_ONE Z Z,xr],
   by rw [gV R_TWO Z Z,hY R_TWO Z Z,hr6 R_TWO Z,hr5 R_TWO Z,h4_2],
   by rw [gV R_THREE Z Z,hY R_THREE Z Z,hr6 R_THREE Z,hr5 R_THREE Z,h3_4],
   a1E⟩,
  by rw [gV R_N Z Z,hY R_N Z Z,hr6 R_N Z,hn5],
  by rw [gV cF Z Z,vA],
  hH15,
  by rw [gV ar Z Z,hr14 ar Z,hS13],
  by rw [gV az Z Z,a0Y],
  yC⟩
def e7 : Stmt :=
 ag [
  ab a8 (aw (ad 2) (a0 ar)),
  ab am (aw (ad 3) (a0 ar)),
  aC ay 0,
  cn ay bJ R_ONE (
   .ifLT ay cF (ag [
    ab aW (b8 (aa (a0 ay) (ad 1))),
    .ifLT R_ONE aW (ag [
     aO (a0 am) (a0 aW),
     aO (aa (a0 a8) (aw (ad 2) (a0 ay))) (a0 am),
     aO (aa (aa (a0 a8) (aw (ad 2) (a0 ay))) (ad 1)) (ad 1),
     bN am am R_ONE
    ]) (ag [
     aO (aa (a0 a8) (aw (ad 2) (a0 ay))) (a0 am),
     aO (aa (aa (a0 a8) (aw (ad 2) (a0 ay))) (ad 1)) (ad 0)
    ])
   ]) (ag [
    aO (aa (a0 a8) (aw (ad 2) (a0 ay))) (a0 am),
    aO (aa (aa (a0 a8) (aw (ad 2) (a0 ay))) (ad 1)) (ad 0)
   ])
  )
 ]
lemma eQ {C n : ℕ} {w : Fin n->Fin n->ℕ} {st : State}
  (hV : ValidInput C w)
  (hstd : StdRegs (bQ C n) st)
  (hn2 : st.reg cF=n*n)
  (hS : st.reg ar=paramS C n)
  (hcnt : st.reg bJ=2 ^ a6 (n*n))
  (vG : st.mem=inputMemory n w) :
  let S:=paramS C n
  let M:=e9 C n
  let H:=a6 (n*n)
  ac M e7 st (40*2 ^ H+20) fun st' =>
   a5 20 st st' ∧
   ct st'.mem (2*S) (3*S) (ae n w) ∧
   (∀ x,(x < 2*S∨4*S ≤ x)->st'.mem x=inputMemory n w x):=by
 intro S M H
 change st.reg ar=S at hS
 change st.reg bJ=2 ^ H at hcnt
 have hM_S : 20*S+100 < M:=lt_trans (by omega) (cw C n)
 have hB_lt_M : bQ C n < M:=by
  have h4:=cD C n;have hB:=d3 C n
  have : bQ C n ≤ (bQ C n) ^ 4:=le_trans (by simp) (pR (by omega) (Z : 1 ≤ 4))
  omega
 have hMeta_S : 2*2 ^ H+10 < S:=(ch C n).2.2.2.2.2.2.1
 have jE : (ae n w).length=2 ^ H:=by simp [ae,H]
 have nc : ((ae n w).map List.length).sum ≤ 2 ^ H:=by
  calc ((ae n w).map List.length).sum
    ≤ ((ae n w).map (fun _ => 1)).sum:=dg _ _ _ (fun G hG => by
      simp only [ae,List.mem_map,List.mem_range] at hG
      rcases hG with ⟨k,_,rfl⟩;split_ifs <;> simp)
   _ = (ae n w).length*1:=by simp [List.map_const']
   _ = 2 ^ H:=by rw [jE,mul_one]
 have ku : ∀ k < 2 ^ H,(ae n w).getD k [] =
   if 1 < (bf n w).getD k 0 then [(bf n w).getD k 0] else []:=fun k hk => by
  have hk' : k < (ae n w).length:=by rw [jE];exact hk
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk',Option.getD_some]
  simp [ae,H]
 have n1 : ∀ (s : State) (k pTop : ℕ),
   s.reg R_ZERO=0->s.reg a8=2*S->s.reg am=pTop->s.reg ay=k →
   k < 2 ^ H->pTop < 4*S →
   ac M (ag [
    aO (aa (a0 a8) (aw (ad 2) (a0 ay))) (a0 am),
    aO (aa (aa (a0 a8) (aw (ad 2) (a0 ay))) (ad 1)) (ad 0)
   ]) s 20 fun s' =>
    a5 100 s s' ∧
    s'.mem (2*S+2*k)=pTop∧s'.mem (2*S+2*k+1)=0 ∧
    bs (2*S+2*k) (2*S+2*k+2) s s':=by
  intro s k pTop hz hs0 hs1 hs2 hk hp
  dsimp only [ag]
  refine ac.weaken (T:=7+9) ?_ (by omega) (fun _ h => h)
  refine ac.seq (cM (M:=M) (av:=2*S+2*k) (vv:=pTop) Z Z hz
   (by simp [hs0,hs2];repeat' apply And.intro <;> omega) (by simp [hs1];omega)
   (by simp [hs0,hs2]) (by simp [hs1])) ?_
  intro c1 ⟨hm1,hr1⟩
  refine ac.weaken (cM (M:=M) (av:=2*S+2*k+1) (vv:=0) Z Z
   (by rw [hr1 R_ZERO Z,hz])
   (by simp [hr1 a8 Z,hs0,hr1 ay Z,hs2];repeat' apply And.intro <;> omega)
   (by simp;omega) (by simp [hr1 a8 Z,hs0,hr1 ay Z,hs2]) rfl) (le_refl _) ?_
  intro c2 ⟨hm2,hr2⟩
  refine ⟨hr1.trans hr2,?_,?_,?_⟩
  . rw [hm2,uN (by omega),hm1,uS]
  . rw [hm2,uS]
  . intro x hx;rw [hm2,uN (by omega),hm1,uN (by omega)]
 dsimp only [e7,ag]
 refine ac.weaken (T:=4+(4+(1+(2+2 ^ H*(33+3))))) ?_ (by omega) (fun _ h => h)
 refine ac.seq (a9 (M:=M) (dst:=a8) (v:=2*S) Z Z hstd.z
  (by simp [hS];repeat' apply And.intro <;> omega) (by simp [hS]) (by omega)) ?_
 intro s1 ⟨hm1,hC,hr1⟩
 have hreg1 : a5 52 st s1:=fun r hr => hr1 r (by omega) (by dsimp only [a8];omega)
 refine ac.seq (a9 (M:=M) (dst:=am) (v:=3*S) Z Z
  (by rw [hreg1 R_ZERO Z,hstd.z]) (by simp [hreg1 ar Z,hS];repeat' apply And.intro <;> omega)
  (by simp [hreg1 ar Z,hS]) (by omega)) ?_
 intro s2 ⟨hm2,mc,hr2⟩
 have hreg2 : a5 52 st s2:=hreg1.trans (fun r hr => hr2 r (by omega) (by dsimp only [am];omega))
 have jA : s2.reg a8=2*S:=by rw [hr2 a8 Z Z,hC]
 have hc3 : ac M (aC ay 0) s2 1 fun s3 =>
   s3.mem=inputMemory n w∧a5 52 st s3∧s3.reg a8=2*S∧s3.reg am=3*S∧s3.reg ay=0 :=
  ⟨{ s2 with reg:=update s2.reg ay (0 % M) },1,Eval.const ay 0 s2,le_refl _,
   by rw [hm2,hm1,vG],
   hreg2.trans (fun r hr => by simp [uN (show r≠ay by dsimp only [ay];omega)]),
   by simp [uN (Z : a8≠ay),jA],
   by simp [uN (Z : am≠ay),mc],
   by simp [mLt (by omega : 0 < M)]⟩
 refine ac.seq hc3 ?_
 intro s3 ⟨hm3,m8,uj,k5,hk3⟩
 have gu:=bH (M:=M) (idx:=ay) (stop:=bJ) (rOne:=R_ONE)
  (body:=.ifLT ay cF (ag [
    ab aW (b8 (aa (a0 ay) (ad 1))),
    .ifLT R_ONE aW (ag [
     aO (a0 am) (a0 aW),
     aO (aa (a0 a8) (aw (ad 2) (a0 ay))) (a0 am),
     aO (aa (aa (a0 a8) (aw (ad 2) (a0 ay))) (ad 1)) (ad 1),
     bN am am R_ONE
    ]) (ag [
     aO (aa (a0 a8) (aw (ad 2) (a0 ay))) (a0 am),
     aO (aa (aa (a0 a8) (aw (ad 2) (a0 ay))) (ad 1)) (ad 0)
    ])
   ]) (ag [
    aO (aa (a0 a8) (aw (ad 2) (a0 ay))) (a0 am),
    aO (aa (aa (a0 a8) (aw (ad 2) (a0 ay))) (ad 1)) (ad 0)
   ]))
  (Inv:=fun k s =>
   a5 52 st s∧s.reg a8=2*S ∧
   s.reg am=3*S+aK (ae n w) k ∧
   (∀ j < k,s.mem (2*S+2*j)=3*S+aK (ae n w) j ∧
    s.mem (2*S+2*j+1)=((ae n w).getD j []).length ∧
    aX s.mem (3*S+aK (ae n w) j) ((ae n w).getD j [])) ∧
   (∀ x,(x < 2*S∨(2*S+2*k ≤ x∧x < 3*S)∨3*S+aK (ae n w) k ≤ x) →
    s.mem x=inputMemory n w x))
  (bound:=fun _ => 33) Z Z
  (by
   intro k s ⟨hreg,gQ,hN,j5,sk⟩ hk fE hlt _
   have fF : k < 2 ^ H:=by rw [hreg bJ Z,hcnt] at hlt;exact hlt
   have qT : k < (ae n w).length:=by rw [jE];exact fF
   have z3 : aK (ae n w) k ≤ 2 ^ H:=le_trans (dn _ k) nc
   have hz_s : s.reg R_ZERO=0:=by rw [hreg R_ZERO Z,hstd.z]
   have tC : s.reg cF=n*n:=by rw [hreg cF Z,hn2]
   by_cases hkn : k < n*n
   .
    have n0 : s.mem (k+1)=(bf n w).getD k 0:=by
     rw [sk (k+1) (Or.inl (by have:=aA (n*n);omega))]
     have:=(d9 n w).2.1 k (by rw [ca];exact hkn)
     rwa [show 1+k=k+1 by omega] at this
    have hw_le_B : (bf n w).getD k 0 < bQ C n:=by
     have jN : 0 < n:=Nat.pos_of_ne_zero (fun h0 => by subst h0;simp at hkn)
     have hi : k / n < n:=Nat.div_lt_of_lt_mul hkn
     have hj : k % n < n:=Nat.mod_lt k jN
     have hkeq : k=(k / n)*n+k % n:=by rw [mul_comm];exact (Nat.div_add_mod k n).symm
     have hg:=dh n w ⟨k / n,hi⟩ ⟨k % n,hj⟩
     dsimp only at hg;rw [← hkeq] at hg;rw [hg]
     exact lt_of_le_of_lt (hV.2.2 _ _) (dB C n)
    obtain ⟨sa,ha,hma,hda,hra⟩:=bv (M:=M) (dst:=aW)
     (e:=b8 (aa (a0 ay) (ad 1))) (st:=s) Z Z hz_s
     (by simp [hk];have:=aA (n*n);omega)
     (by simp only [eMem_eval,eAdd_eval,eReg_eval,eLit_eval,hk,n0];omega)
    have hda' : sa.reg aW=(bf n w).getD k 0:=by
     rw [hda];simp only [eMem_eval,eAdd_eval,eReg_eval,eLit_eval,hk,n0]
    have fL : a5 55 s sa:=fun r hr => hra r (by omega) (by dsimp only [aW];omega)
    by_cases hw1 : 1 < (bf n w).getD k 0
    .
     have jB : (ae n w).getD k []=[(bf n w).getD k 0]:=by
      rw [ku k fF,if_pos hw1]
     have gI : aK (ae n w) (k+1)=aK (ae n w) k+1:=by
      rw [cI qT,jB];simp
     have qU : ac M (ag [
       aO (a0 am) (a0 aW),
       aO (aa (a0 a8) (aw (ad 2) (a0 ay))) (a0 am),
       aO (aa (aa (a0 a8) (aw (ad 2) (a0 ay))) (ad 1)) (ad 1),
       bN am am R_ONE
      ]) sa 24 fun sb =>
       a5 52 sa sb∧sb.reg a8=2*S∧sb.reg am=3*S+aK (ae n w) k+1 ∧
       sb.reg ay=k ∧
       sb.mem (3*S+aK (ae n w) k)=(bf n w).getD k 0 ∧
       sb.mem (2*S+2*k)=3*S+aK (ae n w) k ∧
       sb.mem (2*S+2*k+1)=1 ∧
       (∀ x,x≠3*S+aK (ae n w) k->x≠2*S+2*k->x≠2*S+2*k+1->sb.mem x=sa.mem x):=by
      dsimp only [ag]
      refine ac.weaken (T:=3+(7+(9+1))) ?_ (by omega) (fun _ h => h)
      refine ac.seq (cM (M:=M) (av:=3*S+aK (ae n w) k) (vv:=(bf n w).getD k 0)
       Z Z (by rw [fL R_ZERO Z,hz_s])
       (by simp [fL am Z,hN];omega) (by simp only [eReg_safe,eReg_eval,hda'];omega)
       (by simp [fL am Z,hN]) (by simp only [eReg_eval,hda'])) ?_
      intro c1 ⟨hmc1,hrc1⟩
      refine ac.seq (cM (M:=M) (av:=2*S+2*k) (vv:=3*S+aK (ae n w) k)
       Z Z (by rw [hrc1 R_ZERO Z,fL R_ZERO Z,hz_s])
       (by simp [hrc1 a8 Z,fL a8 Z,gQ,hrc1 ay Z,fL ay Z,hk];repeat' apply And.intro <;> omega)
       (by simp [hrc1 am Z,fL am Z,hN];omega)
       (by simp [hrc1 a8 Z,fL a8 Z,gQ,hrc1 ay Z,fL ay Z,hk])
       (by simp [hrc1 am Z,fL am Z,hN])) ?_
      intro c2 ⟨hmc2,hrc2⟩
      refine ac.seq (cM (M:=M) (av:=2*S+2*k+1) (vv:=1)
       Z Z (by rw [hrc2 R_ZERO Z,hrc1 R_ZERO Z,fL R_ZERO Z,hz_s])
       (by simp [hrc2 a8 Z,hrc1 a8 Z,fL a8 Z,gQ,
          hrc2 ay Z,hrc1 ay Z,fL ay Z,hk];repeat' apply And.intro <;> omega)
       (by simp;omega)
       (by simp [hrc2 a8 Z,hrc1 a8 Z,fL a8 Z,gQ,
          hrc2 ay Z,hrc1 ay Z,fL ay Z,hk]) rfl) ?_
      intro c3 ⟨hmc3,hrc3⟩
      have hr03 : a5 100 sa c3:=hrc1.trans (hrc2.trans hrc3)
      have ha1 : ac M (bN am am R_ONE) c3 1 fun c4 =>
        c4.mem=c3.mem∧c4.reg am=3*S+aK (ae n w) k+1∧(∀ r,r≠am->c4.reg r=c3.reg r) :=
       ⟨{ c3 with reg:=update c3.reg am (wordOp M .add (c3.reg am) (c3.reg R_ONE)) },1,
        Eval.binop .add am am R_ONE c3,le_refl _,rfl,
        by simp [wordOp,hr03 am Z,fL am Z,hN,
         hr03 R_ONE Z,fL R_ONE Z,fE,
         mLt (by omega : 3*S+aK (ae n w) k+1 < M)],
        fun r hr => by simp [uN hr]⟩
      refine ac.weaken ha1 (le_refl _) ?_
      intro c4 ⟨hmc4,pB,hrc4⟩
      refine ⟨fun r hr => by rw [hrc4 r (by dsimp only [am];omega),hr03 r (by omega)],
       by rw [hrc4 a8 Z,hr03 a8 Z,fL a8 Z,gQ],pB,
       by rw [hrc4 ay Z,hr03 ay Z,fL ay Z,hk],
       by rw [hmc4,hmc3,uN (by omega),hmc2,uN (by omega),hmc1,uS],
       by rw [hmc4,hmc3,uN (by omega),hmc2,uS],
       by rw [hmc4,hmc3,uS],
       fun x hx1 hx2 hx3 => by rw [hmc4,hmc3,uN hx3,hmc2,uN hx2,hmc1,uN hx1]⟩
     obtain ⟨sb,tb,heb,htb,hrb,hs0b,hs1b,hk_b,hmp,hm0,hm1,hE⟩:=qU
     refine ⟨sb,_,Eval.ifLT_true (by rw [hk,tC];exact hkn) (Eval.seq ha (Eval.ifLT_true (by rw [fL R_ONE Z,fE,hda'];exact hw1) heb)),
      by dsimp [Expr.cost,b8,aa,a0,ad];omega,
      hk_b,by rw [hrb bJ Z,fL bJ Z],by rw [hrb R_ONE Z,fL R_ONE Z,fE],
      fun r hr => by simp only [uN (show r≠ay by dsimp only [ay];omega)];rw [hrb r hr,fL r (by omega),hreg r hr],
      by simp only [uN (Z : a8≠ay)];exact hs0b,
      by simp only [uN (Z : am≠ay)];rw [hs1b,gI];omega,
      ?_,?_⟩
     .
      intro j hj
      by_cases hjk : j=k
      .
       subst hjk;refine ⟨hm0,by rw [hm1,jB];rfl,fun i hi => by
        rw [jB] at hi ⊢;simp only [List.length_singleton] at hi
        have : i=0:=by omega
        subst this;simpa using hmp⟩
      .
       have gP : j < k:=by omega
       have hj_prev:=j5 j gP
       have hpo_j : aK (ae n w) j+((ae n w).getD j []).length ≤ aK (ae n w) k:=by
        rw [← cI (by omega : j < (ae n w).length)]
        have hsub : (ae n w).take k=(ae n w).take (j+1) ++ ((ae n w).drop (j+1)).take (k - (j+1)):=by
         rw [← List.take_add,show j+1+(k - (j+1))=k by omega]
        unfold aK;rw [hsub,List.map_append,List.sum_append];omega
       refine ⟨by rw [hE _ (by omega) (by omega) (by omega),hma];exact hj_prev.1,
        by rw [hE _ (by omega) (by omega) (by omega),hma];exact hj_prev.2.1,
        fun i hi => by rw [hE _ (by omega) (by omega) (by omega),hma];exact hj_prev.2.2 i hi⟩
     .
      intro x hx
      rw [gI] at hx
      rw [hE x (by rcases hx with h' | ⟨h1,h2⟩ | h' <;> omega) (by rcases hx with h' | ⟨h1,h2⟩ | h' <;> omega)
       (by rcases hx with h' | ⟨h1,h2⟩ | h' <;> omega),hma]
      exact sk x (by rcases hx with h' | ⟨h1,h2⟩ | h' <;> [exact Or.inl h';exact Or.inr (Or.inl ⟨by omega,h2⟩);exact Or.inr (Or.inr (by omega))])
    .
     have jB : (ae n w).getD k []=[]:=by rw [ku k fF,if_neg hw1]
     have gI : aK (ae n w) (k+1)=aK (ae n w) k:=by
      rw [cI qT,jB];simp
     obtain ⟨sb,tb,heb,htb,hrb,hm0,hm1,hE⟩:=n1 sa k (3*S+aK (ae n w) k)
      (by rw [fL R_ZERO Z,hz_s]) (by rw [fL a8 Z,gQ])
      (by rw [fL am Z,hN]) (by rw [fL ay Z,hk]) fF (by omega)
     refine ⟨sb,_,Eval.ifLT_true (by rw [hk,tC];exact hkn) (Eval.seq ha (Eval.ifLT_false (by rw [fL R_ONE Z,fE,hda'];exact hw1) heb)),
      by dsimp [Expr.cost,b8,aa,a0,ad];omega,
      by rw [hrb ay Z,fL ay Z,hk],
      by rw [hrb bJ Z,fL bJ Z],
      by rw [hrb R_ONE Z,fL R_ONE Z,fE],
      fun r hr => by simp only [uN (show r≠ay by dsimp only [ay];omega)];rw [hrb r (by omega),fL r (by omega),hreg r hr],
      by simp only [uN (Z : a8≠ay)];rw [hrb a8 Z,fL a8 Z,gQ],
      by simp only [uN (Z : am≠ay)];rw [hrb am Z,fL am Z,hN,gI],
      ?_,?_⟩
     .
      intro j hj
      by_cases hjk : j=k
      . subst hjk;refine ⟨hm0,by rw [hm1,jB];rfl,fun i hi => by rw [jB] at hi;simp at hi⟩
      .
       have hj_prev:=j5 j (by omega)
       refine ⟨by rw [hE _ (Or.inl (by omega)),hma];exact hj_prev.1,
        by rw [hE _ (Or.inl (by omega)),hma];exact hj_prev.2.1,
        fun i hi => by rw [hE _ (Or.inr (by omega)),hma];exact hj_prev.2.2 i hi⟩
     .
      intro x hx
      rw [gI] at hx
      rw [hE x (by rcases hx with h' | ⟨h1,h2⟩ | h' <;> omega),hma]
      exact sk x (by rcases hx with h' | ⟨h1,h2⟩ | h' <;> [exact Or.inl h';exact Or.inr (Or.inl ⟨by omega,h2⟩);exact Or.inr (Or.inr h')])
   .
    have wp : (bf n w).getD k 0=0:=by
     rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by rw [ca];omega)];rfl
    have jB : (ae n w).getD k []=[]:=by rw [ku k fF,wp];simp
    have gI : aK (ae n w) (k+1)=aK (ae n w) k:=by
     rw [cI qT,jB];simp
    obtain ⟨sb,tb,heb,htb,hrb,hm0,hm1,hE⟩:=n1 s k (3*S+aK (ae n w) k)
     hz_s gQ hN hk fF (by omega)
    refine ⟨sb,_,Eval.ifLT_false (by rw [hk,tC];exact hkn) heb,by omega,
     by rw [hrb ay Z,hk],by rw [hrb bJ Z],by rw [hrb R_ONE Z,fE],
     fun r hr => by simp only [uN (show r≠ay by dsimp only [ay];omega)];rw [hrb r (by omega),hreg r hr],
     by simp only [uN (Z : a8≠ay)];rw [hrb a8 Z,gQ],
     by simp only [uN (Z : am≠ay)];rw [hrb am Z,hN,gI],
     ?_,?_⟩
    .
     intro j hj
     by_cases hjk : j=k
     . subst hjk;refine ⟨hm0,by rw [hm1,jB];rfl,fun i hi => by rw [jB] at hi;simp at hi⟩
     .
      have hj_prev:=j5 j (by omega)
      refine ⟨by rw [hE _ (Or.inl (by omega))];exact hj_prev.1,
       by rw [hE _ (Or.inl (by omega))];exact hj_prev.2.1,
       fun i hi => by rw [hE _ (Or.inr (by omega))];exact hj_prev.2.2 i hi⟩
    .
     intro x hx
     rw [gI] at hx
     rw [hE x (by rcases hx with h' | ⟨h1,h2⟩ | h' <;> omega)]
     exact sk x (by rcases hx with h' | ⟨h1,h2⟩ | h' <;> [exact Or.inl h';exact Or.inr (Or.inl ⟨by omega,h2⟩);exact Or.inr (Or.inr h')]) )
  (lo:=0) (hi:=2 ^ H) (st:=s3) (Nat.zero_le _) (by omega) hk3
  (by rw [m8 bJ Z,hcnt]) (by rw [m8 R_ONE Z,hstd.one])
  ⟨m8,uj,by simpa [er] using k5,fun j hj => by omega,fun x _ => by rw [hm3]⟩
 obtain ⟨s4,t4,he4,ht4,_,_,_,hreg4,_,_,ys,yB⟩:=gu
 refine ⟨s4,t4,he4,?_,hreg4.mono Z,fun j hj => ys j (by rw [jE] at hj;exact hj),?_⟩
 . simp only [Finset.sum_const,Nat.card_Ico,Nat.sub_zero,smul_eq_mul] at ht4;exact ht4
 .
  intro x hx
  have hpo_all : aK (ae n w) (2 ^ H) ≤ 2 ^ H:=le_trans (dn _ _) nc
  exact yB x (by rcases hx with h' | h' <;> [exact Or.inl h';exact Or.inr (Or.inr (by omega))])
def ea : EStmt :=
 bA [
  .basic (ag [
   ab aV (aw (ad 6) (a0 ar)),
   ab a8 (a0 bc),
   ab am (b8 (aa (a0 aL) (ad 1)))
  ]),
  cv,
  .basic (ag [
   ab bK (aw (ad 6) (a0 ar)),
   ab bn (a0 bP),
   ab bb (a0 aE),
   aC bt 1,
   ab au (a0 cF)
  ]),
  da,
  .basic (ag [
   ab a8 (aw (ad 14) (a0 ar)),
   ab am (a0 ah),
   ab ay (a0 cF),
   ab aW (aw (ad 15) (a0 ar)),
   ab bz (aw (ad 16) (a0 ar)),
   ab bp (aw (ad 17) (a0 ar)),
   ab ef (aw (ad 18) (a0 ar))
  ]),
  .basic d0
 ]
lemma eO {eng : BigIntEngine} {prog : List Instr} {C n cMeta cPool base : ℕ}
  {w : Fin n->Fin n->ℕ} {st : State}
  (hV : ValidInput C w)
  (hstd : StdRegs (bQ C n) st)
  (hn : st.reg R_N=n) (hn2 : st.reg cF=n*n)
  (hS : st.reg ar=paramS C n) (hsb : st.reg az=paramS C n)
  (hcfg : cMeta=2*paramS C n∧cPool=3*paramS C n∨cMeta=4*paramS C n∧cPool=5*paramS C n)
  (hcm : st.reg aL=cMeta) (hcp : st.reg bc=cPool)
  (zP : st.mem (cMeta+1)=(aG n w).length)
  (zM : aX st.mem cPool (aG n w))
  (jD : ∀ x,(x < paramS C n∨18*paramS C n ≤ x)->st.mem x=inputMemory n w x) :
  let B:=bQ C n
  let S:=paramS C n
  let M:=e9 C n
  let H:=a6 (n*n)
  let L:=bd C n
  let hMax:=a6 (2*(2 ^ H*L ^ 2+1)+1)
  let hits:=an (aG n w) (bf n w)
  af eng prog M base ea st
   (aB eng.C hMax B*5 ^ pow3CeilExp (6*(2 ^ H*L ^ 2+1))) fun st' =>
   a5 11 st st' ∧
   (∀ x,(x < S∨19*S ≤ x)->st'.mem x=inputMemory n w x) ∧
   (∀ j < n*n,st'.mem (15*S+j)=(a7 hits j).length) ∧
   (∀ j < n*n,st'.mem (16*S+j)=((List.range j).map (fun k => (a7 hits k).length)).sum) ∧
   (∀ j < n*n,aX st'.mem (18*S+st'.mem (16*S+j)) (a7 hits j)):=by
 intro B S M H L hMax hits
 change StdRegs B st at hstd
 change st.reg ar=S at hS
 change st.reg az=S at hsb
 change cMeta=2*S∧cPool=3*S∨cMeta=4*S∧cPool=5*S at hcfg
 change ∀ x,(x < S∨18*S ≤ x)->st.mem x=inputMemory n w x at jD
 have hB : 32 ≤ B:=d3 C n
 have hM4 : B ^ 4+1000 < M:=cD C n
 have hM_S : 20*S+100 < M:=lt_trans (by omega) (cw C n)
 have hF : n ^ C < B:=dB C n
 have jd : 2*B+10 < M:=by
  have : 2*B ≤ B ^ 4:=by
   have h3 : 2 ≤ B ^ 3:=le_trans (by omega : 2 ≤ B) (le_trans (by simp) (pR (by omega : 1 ≤ B) (Z : 1 ≤ 3)))
   calc 2*B=B*2:=by ring
    _ ≤ B*B ^ 3:=mL B h3
    _ = B ^ 4:=by ring
  omega
 obtain ⟨kD,_,hO,gy,hU,jT,j7,_⟩:=ch C n
 let szMax:=2 ^ H*L ^ 2+1
 change 4*szMax+10 < S at hO
 change (hMax+1)*2 ^ hMax+10 < S at gy
 change 160*3 ^ pow3CeilExp (2 ^ hMax)+220 < S at hU
 change 2 ^ H*L+4*szMax+10 < S at jT
 change 2*2 ^ H+10 < S at j7
 have gM : 1 ≤ L:=by dsimp only [L,bd];omega
 have rQ : 1 ≤ 2 ^ H:=oP H 2 Z
 have k8 : 1 ≤ szMax:=by dsimp only [szMax];omega
 set G:=aG n w
 have hG_inv : aJ G∧(∀ g ∈ G,g ≤ n ^ C)∧G.length ≤ 2 ^ H*L:=by
  obtain ⟨xc,a00,_⟩:=cq hV H (le_refl H)
  have hlen1 : ((aj^[H]) (ae n w)).length=1:=by
   change ((aj^[H]) (ae n w)).length=2 ^ (H - H) at xc
   simpa using xc
  have q0 : G ∈ (aj^[H]) (ae n w):=by
   have h0 : ((aj^[H]) (ae n w)).getD 0 []=G:=by
    dsimp only [G,aG]
    change ((aj^[H]) (ae n w)).getD 0 []=((aj^[H]) (ae n w)).headD []
    cases ((aj^[H]) (ae n w)) <;> rfl
   rw [← h0];exact dA _ [] (by omega)
  have hi:=a00 G q0
  exact ⟨hi.1,hi.2.1,hi.2.2.2⟩
 have a08 : G.length ≤ szMax:=by
  have : 2 ^ H*L ≤ 2 ^ H*L ^ 2:=mL _ (by rw [sq];exact Nat.le_mul_of_pos_right L gM)
  dsimp only [szMax];omega
 have xn : ∀ g ∈ G,g < B:=fun g hg => lt_of_le_of_lt (hG_inv.2.1 g hg) hF
 have nw : ∀ x ∈ bf n w,x ≤ n ^ C:=by
  intro x hx
  simp only [bf,List.mem_flatMap,List.mem_singleton] at hx
  rcases hx with ⟨i,_,j,_,rfl⟩;exact hV.2.2 i j
 have xt : ∀ x ∈ bf n w,x < B:=fun x hx => lt_of_le_of_lt (nw x hx) hF
 have jQ : (bf n w).length=n*n:=ca n w
 have kA : n*n ≤ 2 ^ H:=aA (n*n)
 have fT : ∀ lvl ≤ a6 G.length,(ap G (bf n w) (a6 G.length) lvl).length ≤ szMax:=fun lvl hlvl => by
  have h1 : (ap G (bf n w) (a6 G.length) lvl).length ≤ (bf n w).length*L :=
   cz hG_inv.1 nw hlvl
  rw [jQ] at h1
  have h2 : n*n*L ≤ 2 ^ H*L:=mR L kA
  have h3 : 2 ^ H*L ≤ 2 ^ H*L ^ 2:=mL _ (by rw [sq];exact Nat.le_mul_of_pos_right L gM)
  dsimp only [szMax];omega
 have mT : hits.length ≤ szMax:=by
  dsimp only [hits];rw [← bw (aA G.length),List.length_map]
  exact le_trans (List.length_filter_le _ _) (fT 0 (Nat.zero_le _))
 let hG:=a6 G.length
 let p2G:=2 ^ hG
 let fO:=a6 (szMax+1)
 have tO : hG ≤ hMax:=cE (by omega)
 have nm : fO ≤ hMax:=cE (by omega)
 have sv : p2G ≤ 2 ^ hMax:=pR Z tO
 have mC : 2 ^ fO ≤ 2 ^ hMax:=pR Z nm
 have q7 : (hG+1)*p2G+10 < S:=lt_of_le_of_lt (aR (mM (by omega) sv) 10) gy
 have gE : (fO+1)*2 ^ fO+10 < S:=lt_of_le_of_lt (aR (mM (by omega) mC) 10) gy
 have yq : 160*3 ^ pow3CeilExp p2G+220 < S :=
  lt_of_le_of_lt (aR (mL 160 (pR Z (b6 sv))) 220) hU
 have j0 : 160*3 ^ pow3CeilExp (2 ^ fO)+220 < S :=
  lt_of_le_of_lt (aR (mL 160 (pR Z (b6 mC))) 220) hU
 have jy : S+(40*3 ^ pow3CeilExp p2G+220) ≤ 2*S:=by
  have h1 : 40*3 ^ pow3CeilExp p2G+220 < S :=
   lt_of_le_of_lt (aR (mR _ (Z : 40 ≤ 160)) 220) yq
  omega
 have kz : p2G < S:=by
  have h1 : 1*p2G ≤ (hG+1)*p2G:=mR p2G (by omega)
  rw [one_mul] at h1;exact lt_of_le_of_lt h1 (lt_trans (Nat.lt_add_of_pos_right Z) q7)
 have pE : hG < S:=lt_of_lt_of_le (Nat.lt_of_succ_le (be hG)) (le_of_lt kz)
 have ng : (hG+1)*p2G < S:=lt_trans (Nat.lt_add_of_pos_right Z) q7
 have htreeG_lt2 : (hG+1)*2 ^ hG < S:=ng
 have htreeG_raw : (a6 G.length+1)*2 ^ a6 G.length < S:=ng
 have th : p2G ≤ 6*szMax:=by
  by_cases h0 : G.length=0
  . dsimp only [p2G,hG];simp [h0,a6];omega
  . have:=cb G.length (by omega);dsimp only [p2G,hG];omega
 have wc : 5 ^ pow3CeilExp p2G ≤ 5 ^ pow3CeilExp (6*szMax) :=
  pR Z (b6 th)
 have kE : szMax ≤ 5 ^ pow3CeilExp (6*szMax) :=
  le_trans (by omega : szMax ≤ 6*szMax) (le_trans (bS _) (pL Z _))
 have m0 : 1 ≤ 5 ^ pow3CeilExp (6*szMax):=oP _ 5 Z
 have tg : n*n ≤ szMax:=by
  have : 2 ^ H ≤ 2 ^ H*L ^ 2:=Nat.le_mul_of_pos_right _ (Nat.pow_pos gM)
  dsimp only [szMax];omega
 have u7 :
   16+((6*eng.C+150)*(hG+1)*5 ^ pow3CeilExp p2G +
   (16+(((36*eng.C+1200)*(hG+1)*((fO+1)*(fO+4)*5 ^ pow3CeilExp (6*szMax)+5 ^ pow3CeilExp p2G) +
   (hG+1)*(szMax+(bf n w).length+1)*(20*((2*B).log2+1)+400)) +
   (32+(65*((bf n w).length+hits.length)+40))))) ≤
   aB eng.C hMax B*5 ^ pow3CeilExp (6*szMax):=by
  have hmb:=dQ eng.C hG 0 fO hMax B G.length (bf n w).length hits.length szMax
   (5 ^ pow3CeilExp p2G) 1 (5 ^ pow3CeilExp (6*szMax))
   tO (Nat.zero_le _) nm a08 (by rw [jQ];exact tg) mT wc m0 kE m0
  omega
 dsimp only [ea,bA]
 refine af.weaken ?_ u7 (fun _ h => h)
 have ty : ac M (ag [
   ab aV (aw (ad 6) (a0 ar)),
   ab a8 (a0 bc),
   ab am (b8 (aa (a0 aL) (ad 1)))
  ]) st 16 fun s1 =>
   s1.mem=st.mem∧a5 40 st s1∧s1.reg aV=6*S∧s1.reg a8=cPool∧s1.reg am=G.length:=by
  dsimp only [ag]
  refine ac.weaken (T:=4+(2+5)) ?_ (by omega) (fun _ h => h)
  refine ac.seq (a9 (M:=M) (dst:=aV) (v:=6*S) Z Z hstd.z
   (by simp [hS];repeat' apply And.intro <;> omega) (by simp [hS]) (by omega)) ?_
  intro c1 ⟨hm1,hpt1,hr1⟩
  have h1 : a5 40 st c1:=fun r hr => hr1 r (by omega) (by dsimp only [aV];omega)
  refine ac.seq (a9 (M:=M) (dst:=a8) (v:=cPool) Z Z
   (by rw [h1 R_ZERO Z,hstd.z])
   (by simp [h1 bc Z,hcp];rcases hcfg with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> omega)
   (by simp [h1 bc Z,hcp]) (by rcases hcfg with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> omega)) ?_
  intro c2 ⟨hm2,jA,hr2⟩
  have h2 : a5 40 st c2:=h1.trans (fun r hr => hr2 r (by omega) (by dsimp only [a8];omega))
  refine ac.weaken (a9 (M:=M) (dst:=am) (v:=G.length) Z Z
   (by rw [h2 R_ZERO Z,hstd.z])
   (by simp [h2 aL Z,hcm];rcases hcfg with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> omega)
   (by simp [h2 aL Z,hcm,hm2,hm1,zP]) (by omega)) (le_refl _) ?_
  intro c3 ⟨hm3,k5,hr3⟩
  exact ⟨by rw [hm3,hm2,hm1],h2.trans (fun r hr => hr3 r (by omega) (by dsimp only [am];omega)),
   by rw [hr3 aV Z Z,hr2 aV Z Z,hpt1],
   by rw [hr3 a8 Z Z,jA],k5⟩
 refine af.seq (af.ofBasic ty) ?_
 intro s1 ⟨hm01,hr01,hpt1,hC,ma⟩
 refine af.seq (cN (eng:=eng) (prog:=prog) (M:=M) (B:=B) (sb:=S)
  (ptBase:=6*S) (srcPtr:=cPool) (A:=G) (st:=s1)
  hB hM4 (hr01.std Z hstd) (by rw [hr01 az Z,hsb])
  hpt1 hC ma (by rw [hm01];exact zM) xn
  (Or.inl (by rcases hcfg with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> omega))
  (Or.inl (le_trans jy (by omega)))
  (by omega) (by rcases hcfg with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> omega)
  (lt_of_le_of_lt (aR jy 100) (by omega))) ?_
 intro s2 ⟨hr12,hh2,jI,mr,yg⟩
 change s2.reg bP=hG at hh2
 change s2.reg aE=p2G at jI
 have hr02 : a5 40 st s2:=hr01.trans (hr12.mono Z)
 have rY : ∀ x,(x < S∨18*S ≤ x)->s2.mem x=inputMemory n w x:=fun x hx => by
  have h1 : x < S∨S+(40*3 ^ pow3CeilExp p2G+220) ≤ x :=
   hx.elim Or.inl (fun h' => Or.inr (le_trans jy (by omega)))
  rw [mr x (by rcases hx with h' | h' <;> omega) h1,hm01]
  exact jD x hx
 have vB : ac M (ag [
   ab bK (aw (ad 6) (a0 ar)),
   ab bn (a0 bP),
   ab bb (a0 aE),
   aC bt 1,
   ab au (a0 cF)
  ]) s2 16 fun s3 =>
   s3.mem=s2.mem∧a5 28 s2 s3 ∧
   s3.reg bK=6*S∧s3.reg bn=hG∧s3.reg bb=p2G ∧
   s3.reg bt=1∧s3.reg au=(bf n w).length:=by
  dsimp only [ag]
  have hstd2:=hr02.std Z hstd
  refine ac.weaken (T:=4+(2+(2+(1+2)))) ?_ (by omega) (fun _ h => h)
  refine ac.seq (a9 (M:=M) (dst:=bK) (v:=6*S) Z Z hstd2.z
   (by simp [hr02 ar Z,hS];repeat' apply And.intro <;> omega)
   (by simp [hr02 ar Z,hS]) (by omega)) ?_
  intro c1 ⟨hm1,hpt1,hr1⟩
  have h1 : a5 28 s2 c1:=fun r hr => hr1 r (by omega) (by dsimp only [bK];omega)
  refine ac.seq (a9 (M:=M) (dst:=bn) (v:=hG) Z Z
   (by rw [h1 R_ZERO Z,hstd2.z]) (by simp [hr1 bP Z Z,hh2];exact lt_trans pE (by omega))
   (by simp [hr1 bP Z Z,hh2]) (lt_trans pE (by omega))) ?_
  intro c2 ⟨hm2,hh_2,hr2⟩
  have h2 : a5 28 s2 c2:=h1.trans (fun r hr => hr2 r (by omega) (by dsimp only [bn];omega))
  refine ac.seq (a9 (M:=M) (dst:=bb) (v:=p2G) Z Z
   (by rw [h2 R_ZERO Z,hstd2.z])
   (by simp [hr2 aE Z Z,hr1 aE Z Z,jI];exact lt_trans kz (by omega))
   (by simp [hr2 aE Z Z,hr1 aE Z Z,jI]) (lt_trans kz (by omega))) ?_
  intro c3 ⟨hm3,q8,hr3⟩
  have h3 : a5 28 s2 c3:=h2.trans (fun r hr => hr3 r (by omega) (by dsimp only [bb];omega))
  have hc4 : ac M (aC bt 1) c3 1 fun c4 =>
    c4.mem=c3.mem∧c4.reg bt=1∧(∀ r,r≠bt->c4.reg r=c3.reg r) :=
   ⟨{ c3 with reg:=update c3.reg bt (1 % M) },1,Eval.const bt 1 c3,le_refl _,rfl,
    by simp [mLt (by omega : 1 < M)],fun r hr => by simp [uN hr]⟩
  refine ac.seq hc4 ?_
  intro c4 ⟨hm4,hqp4,hr4⟩
  have h4 : a5 28 s2 c4:=h3.trans (fun r hr => hr4 r (by dsimp only [bt];omega))
  refine ac.weaken (a9 (M:=M) (dst:=au) (v:=(bf n w).length) Z Z
   (by rw [h4 R_ZERO Z,hstd2.z])
   (by simp [h4 cF Z,hr02 cF Z,hn2];omega)
   (by simp [h4 cF Z,hr02 cF Z,hn2,jQ]) (by omega)) (le_refl _) ?_
  intro c5 ⟨hm5,vE,hr5⟩
  exact ⟨by rw [hm5,hm4,hm3,hm2,hm1],h4.trans (fun r hr => hr5 r (by omega) (by dsimp only [au];omega)),
   by rw [hr5 bK Z Z,hr4 bK Z,hr3 bK Z Z,hr2 bK Z Z,hpt1],
   by rw [hr5 bn Z Z,hr4 bn Z,hr3 bn Z Z,hh_2],
   by rw [hr5 bb Z Z,hr4 bb Z,q8],
   by rw [hr5 bt Z Z,hqp4],vE⟩
 refine af.seq (af.ofBasic vB) ?_
 intro s3 ⟨hm23,hr23,hpt3,hh3,q8,hqp3,a0U⟩
 have hr03 : a5 28 st s3:=(hr02.mono Z).trans hr23
 have x0 : aX s3.mem 1 (bf n w):=fun j hj => by
  rw [hm23,rY (1+j) (Or.inl (by omega))]
  exact (d9 n w).2.1 j hj
 refine af.seq (du (eng:=eng) (prog:=prog) (M:=M) (B:=B) (S:=S)
  (ptA:=6*S) (hA:=hG) (qPtr:=1) (actCap:=szMax) (A:=G) (Q:=bf n w) (st:=s3)
  hB hM4 (hr03.std Z hstd) (by rw [hr03 ar Z,hS]) (by rw [hr03 az Z,hsb])
  hpt3 hh3 q8 hqp3 a0U (aA G.length) xn xt
  (by rw [hm23];exact yg) x0 fT
  (by omega) (by omega) (by omega) (Or.inl (by omega)) hM_S (by omega) hO gE j0) ?_
 intro s4 ⟨hr34,tN,tI,yX⟩
 change s4.reg ah=hits.length at tN
 have hr04 : a5 28 st s4:=hr03.trans hr34
 have wa : ∀ x,(x < S∨18*S ≤ x)->s4.mem x=inputMemory n w x:=fun x hx => by
  rw [tI x (by rcases hx with h' | h' <;> omega) (by rcases hx with h' | h' <;> omega),hm23]
  exact rY x hx
 have uz : ac M (ag [
   ab a8 (aw (ad 14) (a0 ar)),
   ab am (a0 ah),
   ab ay (a0 cF),
   ab aW (aw (ad 15) (a0 ar)),
   ab bz (aw (ad 16) (a0 ar)),
   ab bp (aw (ad 17) (a0 ar)),
   ab ef (aw (ad 18) (a0 ar))
  ]) s4 32 fun s5 =>
   s5.mem=s4.mem∧a5 40 s4 s5 ∧
   s5.reg a8=14*S∧s5.reg am=hits.length∧s5.reg ay=(bf n w).length ∧
   s5.reg aW=15*S∧s5.reg bz=16*S∧s5.reg bp=17*S∧s5.reg ef=18*S:=by
  dsimp only [ag]
  have hstd4:=hr04.std Z hstd
  have hS4 : s4.reg ar=S:=by rw [hr04 ar Z,hS]
  refine ac.weaken (T:=4+(2+(2+(4+(4+(4+4)))))) ?_ (by omega) (fun _ h => h)
  refine ac.seq (a9 (M:=M) (dst:=a8) (v:=14*S) Z Z hstd4.z
   (by simp [hS4];repeat' apply And.intro <;> omega) (by simp [hS4]) (by omega)) ?_
  intro c1 ⟨hm1,h0_1,hr1⟩
  have h1 : a5 52 s4 c1:=fun r hr => hr1 r (by omega) (by dsimp only [a8];omega)
  refine ac.seq (a9 (M:=M) (dst:=am) (v:=hits.length) Z Z
   (by rw [h1 R_ZERO Z,hstd4.z]) (by simp [h1 ah Z,tN];omega)
   (by simp [h1 ah Z,tN]) (by omega)) ?_
  intro c2 ⟨hm2,h1_2,hr2⟩
  have h2 : a5 52 s4 c2:=h1.trans (fun r hr => hr2 r (by omega) (by dsimp only [am];omega))
  refine ac.seq (a9 (M:=M) (dst:=ay) (v:=(bf n w).length) Z Z
   (by rw [h2 R_ZERO Z,hstd4.z]) (by simp [h2 cF Z,hr04 cF Z,hn2];omega)
   (by simp [h2 cF Z,hr04 cF Z,hn2,jQ]) (by omega)) ?_
  intro c3 ⟨hm3,h2_3,hr3⟩
  have h3 : a5 52 s4 c3:=h2.trans (fun r hr => hr3 r (by omega) (by dsimp only [ay];omega))
  refine ac.seq (a9 (M:=M) (dst:=aW) (v:=15*S) Z Z
   (by rw [h3 R_ZERO Z,hstd4.z]) (by simp [h3 ar Z,hS4];repeat' apply And.intro <;> omega)
   (by simp [h3 ar Z,hS4]) (by omega)) ?_
  intro c4 ⟨hm4,h3_4,hr4⟩
  have h4 : a5 52 s4 c4:=h3.trans (fun r hr => hr4 r (by omega) (by dsimp only [aW];omega))
  refine ac.seq (a9 (M:=M) (dst:=bz) (v:=16*S) Z Z
   (by rw [h4 R_ZERO Z,hstd4.z]) (by simp [h4 ar Z,hS4];repeat' apply And.intro <;> omega)
   (by simp [h4 ar Z,hS4]) (by omega)) ?_
  intro c5 ⟨hm5,h4_5,hr5⟩
  have h5 : a5 52 s4 c5:=h4.trans (fun r hr => hr5 r (by omega) (by dsimp only [bz];omega))
  refine ac.seq (a9 (M:=M) (dst:=bp) (v:=17*S) Z Z
   (by rw [h5 R_ZERO Z,hstd4.z]) (by simp [h5 ar Z,hS4];repeat' apply And.intro <;> omega)
   (by simp [h5 ar Z,hS4]) (by omega)) ?_
  intro c6 ⟨hm6,h5_6,hr6⟩
  have h6 : a5 52 s4 c6:=h5.trans (fun r hr => hr6 r (by omega) (by dsimp only [bp];omega))
  refine ac.weaken (a9 (M:=M) (dst:=ef) (v:=18*S) Z Z
   (by rw [h6 R_ZERO Z,hstd4.z]) (by simp [h6 ar Z,hS4];repeat' apply And.intro <;> omega)
   (by simp [h6 ar Z,hS4]) (by omega)) (le_refl _) ?_
  intro c7 ⟨hm7,h6_7,hr7⟩
  exact ⟨by rw [hm7,hm6,hm5,hm4,hm3,hm2,hm1],
   (h6.mono Z).trans (fun r hr => hr7 r (by omega) (by dsimp only [ef];omega)),
   by rw [hr7 a8 Z Z,hr6 a8 Z Z,hr5 a8 Z Z,
     hr4 a8 Z Z,hr3 a8 Z Z,hr2 a8 Z Z,h0_1],
   by rw [hr7 am Z Z,hr6 am Z Z,hr5 am Z Z,
     hr4 am Z Z,hr3 am Z Z,h1_2],
   by rw [hr7 ay Z Z,hr6 ay Z Z,hr5 ay Z Z,
     hr4 ay Z Z,h2_3],
   by rw [hr7 aW Z Z,hr6 aW Z Z,hr5 aW Z Z,h3_4],
   by rw [hr7 bz Z Z,hr6 bz Z Z,h4_5],
   by rw [hr7 bp Z Z,h5_6],h6_7⟩
 refine af.seq (af.ofBasic uz) ?_
 intro s5 ⟨hm45,hr45,h0_5,h1_5,h2_5,h3_5,h4_5,h5_5,h6_5⟩
 have hr05 : a5 28 st s5:=hr04.trans (hr45.mono Z)
 have gH : ∀ p ∈ hits,p.1 < (bf n w).length∧p.2 < B:=by
  intro p hp
  simp only [hits,an,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq] at hp
  rcases hp with ⟨i,_,j,⟨hj,hq1,_⟩,rfl⟩
  have qB : (bf n w).getD j 0 ∈ bf n w:=dA _ 0 hj
  exact ⟨hj,lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) (xt _ qB)⟩
 refine af.weaken (af.ofBasic (dr (M:=M) (B:=B)
  (fZ:=14*S) (mQ:=(bf n w).length) (cntPtr:=15*S) (offPtr:=16*S) (curPtr:=17*S)
  (outPtr:=18*S) (hits:=hits) (st:=s5)
  (hr05.std Z hstd) h0_5 h1_5 h2_5 h3_5 h4_5 h5_5 h6_5
  (by rw [hm45];exact yX) gH
  (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))) (le_refl _) ?_
 intro s6 ⟨hr56,vn,a23,a13,y1,_⟩
 refine ⟨(hr05.mono Z).trans (hr56.mono Z),
  fun x hx => by rw [vn x (by rcases hx with h' | h' <;> omega) (by rcases hx with h' | h' <;> omega)
   (by rcases hx with h' | h' <;> omega) (by rcases hx with h' | h' <;> omega),hm45];exact wa x (by rcases hx with h' | h' <;> omega),
  fun j hj => a23 j (by rw [jQ];exact hj),
  fun j hj => a13 j (by rw [jQ];exact hj),
  fun j hj => y1 j (by rw [jQ];exact hj)⟩
def d4 (n : ℕ) (w : Fin n->Fin n->ℕ) (k : ℕ) : List ℕ :=
 if (bf n w).getD k 0=0 then [0]
 else ((a7 (an (aG n w) (bf n w)) k).length+1) ::
  a7 (an (aG n w) (bf n w)) k
def e0 (n : ℕ) (w : Fin n->Fin n->ℕ) : List ℕ :=
 n :: (List.range (n*n)).flatMap (d4 n w)
lemma eX {α : Type*} (m n : ℕ) (g : ℕ->List α) :
  (List.range (m*n)).flatMap g =
   (List.range m).flatMap (fun i => (List.range n).flatMap (fun j => g (i*n+j))):=by
 induction m with
 | zero => simp
 | succ m ih =>
   rw [Nat.succ_mul,List.range_add,List.flatMap_append,ih,List.range_succ,List.flatMap_append]
   simp [List.flatMap_map,Function.comp_def]
lemma encFlat_eq_target (n : ℕ) (w : Fin n->Fin n->ℕ) :
  e0 n w =
   n :: (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j =>
    if w i j=0 then [0] else ((fac n w i j).length+1) :: fac n w i j)):=by
 unfold e0;congr 1
 rw [eX]
 have hfin : ∀ (f : Fin n->List ℕ) (g : ℕ->List ℕ),
   (∀ (i : Fin n),g i.val=f i)->(List.range n).flatMap g=(List.finRange n).flatMap f:=by
  intro f g hfg
  have hmap : (List.finRange n).map Fin.val=List.range n:=by
   apply List.ext_getElem
   . simp
   . intro i h1 h2;simp
  rw [← hmap,List.flatMap_map]
  exact List.flatMap_congr (fun i _ => hfg i)
 apply hfin
 intro i
 apply hfin
 intro j
 unfold d4
 rw [dh n w i j,dC n w i j]
def dX : Stmt :=
 ag [
  ab dj (aw (ad 19) (a0 ar)),
  aO (a0 dj) (a0 R_N),
  ab a8 (aa (a0 dj) (ad 1)),
  aC am 0,
  cn am cF R_ONE (ag [
   ab ay (b8 (aa (a0 am) (ad 1))),
   .ifLT R_ZERO ay (ag [
    ab aW (b8 (aa (aw (ad 15) (a0 ar)) (a0 am))),
    ab bz (b8 (aa (aw (ad 16) (a0 ar)) (a0 am))),
    aO (a0 a8) (aa (a0 aW) (ad 1)),
    bN a8 a8 R_ONE,
    aC bp 0,
    cn bp aW R_ONE (ag [
     aO (a0 a8) (b8 (aa (aa (aw (ad 18) (a0 ar)) (a0 bz)) (a0 bp))),
     bN a8 a8 R_ONE
    ])
   ]) (ag [
    aO (a0 a8) (ad 0),
    bN a8 a8 R_ONE
   ])
  ])
 ]
lemma eK {C n : ℕ} {w : Fin n->Fin n->ℕ} {st : State}
  (hV : ValidInput C w)
  (hstd : StdRegs (bQ C n) st)
  (hn : st.reg R_N=n) (hn2 : st.reg cF=n*n)
  (hS : st.reg ar=paramS C n)
  (jD : ∀ x,(x < paramS C n∨19*paramS C n ≤ x)->st.mem x=inputMemory n w x)
  (hcnt : ∀ j < n*n,st.mem (15*paramS C n+j)=(a7 (an (aG n w) (bf n w)) j).length)
  (hoff : ∀ j < n*n,st.mem (16*paramS C n+j)=((List.range j).map (fun k => (a7 (an (aG n w) (bf n w)) k).length)).sum)
  (xH : ∀ j < n*n,aX st.mem (18*paramS C n+st.mem (16*paramS C n+j)) (a7 (an (aG n w) (bf n w)) j)) :
  let S:=paramS C n
  let M:=e9 C n
  let hits:=an (aG n w) (bf n w)
  ac M dX st (35*(n*n+hits.length)+30) fun st' =>
   st'.reg dj=19*S ∧
   ∀ a : ℕ,st'.mem (19*S+a)=(e0 n w).getD a 0:=by
 intro S M hits
 change st.reg ar=S at hS
 change ∀ x,(x < S∨19*S ≤ x)->st.mem x=inputMemory n w x at jD
 change ∀ j < n*n,st.mem (15*S+j)=(a7 hits j).length at hcnt
 change ∀ j < n*n,st.mem (16*S+j)=((List.range j).map (fun k => (a7 hits k).length)).sum at hoff
 change ∀ j < n*n,aX st.mem (18*S+st.mem (16*S+j)) (a7 hits j) at xH
 have hM_S : 20*S+100 < M:=lt_trans (by omega) (cw C n)
 obtain ⟨_,_,hO,_,_,_,j7,_⟩:=ch C n
 have gM : 1 ≤ bd C n:=by unfold bd;omega
 have kA : n*n ≤ 2 ^ a6 (n*n):=aA (n*n)
 have uv : hits.length ≤ 2 ^ a6 (n*n)*(bd C n) ^ 2+1:=by
  obtain ⟨hG_bas,_,_⟩:=dc n w
  have nw : ∀ x ∈ bf n w,x ≤ n ^ C:=by
   intro x hx;simp only [bf,List.mem_flatMap,List.mem_singleton] at hx
   rcases hx with ⟨i,_,j,_,rfl⟩;exact hV.2.2 i j
  have hact:=cz hG_bas nw (gb:=a6 (aG n w).length) (Nat.zero_le _)
  rw [ca] at hact
  have h1 : hits.length ≤ (ap (aG n w) (bf n w) (a6 (aG n w).length) 0).length:=by
   dsimp only [hits];rw [← bw (aA _),List.length_map]
   exact List.length_filter_le _ _
  have h2 : n*n*bd C n ≤ 2 ^ a6 (n*n)*bd C n:=mR _ kA
  have h3 : 2 ^ a6 (n*n)*bd C n ≤ 2 ^ a6 (n*n)*(bd C n) ^ 2 :=
   mL _ (by rw [sq];exact Nat.le_mul_of_pos_right _ gM)
  omega
 have mA : ((List.range (n*n)).map (fun k => (a7 hits k).length)).sum=hits.length:=by
  have h1:=cW (hits:=hits) (mQ:=(bf n w).length) (fun p hp => by
   simp only [hits,an,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range] at hp
   rcases hp with ⟨_,_,j,⟨hj,_⟩,rfl⟩;exact hj)
  rwa [ca] at h1
 let pref:=fun k => (List.range k).flatMap (d4 n w)
 have gW : ∀ k ≤ n*n,(pref k).length ≤ k+((List.range k).map (fun j => (a7 hits j).length)).sum:=by
  intro k
  induction k with
  | zero => intro _;simp [pref]
  | succ k ih =>
    intro hk
    have hih:=ih (by omega)
    have h1 : (pref (k+1)).length=(pref k).length+(d4 n w k).length:=by
     dsimp only [pref];rw [List.range_succ,List.flatMap_append,List.length_append];simp
    have h2 : ((List.range (k+1)).map (fun j => (a7 hits j).length)).sum =
      ((List.range k).map (fun j => (a7 hits j).length)).sum+(a7 hits k).length:=by
     rw [List.range_succ,List.map_append,List.sum_append];simp
    have h3 : (d4 n w k).length ≤ 1+(a7 hits k).length:=by
     unfold d4;split_ifs <;> simp only [List.length_cons,List.length_nil]
     . omega
     . change (a7 hits k).length+1 ≤ 1+(a7 hits k).length;omega
    omega
 have kC : ∀ k ≤ n*n,((List.range k).map (fun j => (a7 hits j).length)).sum ≤ hits.length:=by
  intro k hk
  have hsp : List.range (n*n)=List.range k ++ (List.range (n*n - k)).map (fun t => k+t):=by
   have : n*n=k+(n*n - k):=by omega
   conv_lhs => rw [this,List.range_add]
  rw [← mA,hsp,List.map_append,List.sum_append];omega
 have jR : ∀ k ≤ n*n,1+(pref k).length+10 < S:=fun k hk => by
  have:=gW k hk;have:=kC k hk;omega
 have r3 : ∀ x,19*S ≤ x->st.mem x=0:=fun x hx => by
  rw [jD x (Or.inr hx)]
  exact (d9 n w).2.2 x (by omega)
 dsimp only [dX,ag]
 have hbound_sum : ∑ j ∈ Finset.Ico 0 (n*n),(32+16*(a7 hits j).length+3) ≤ 35*(n*n+hits.length):=by
  have gq : ∑ j ∈ Finset.Ico 0 (n*n),(32+16*(a7 hits j).length+3) =
    ∑ j ∈ Finset.Ico 0 (n*n),35+16*∑ j ∈ Finset.Ico 0 (n*n),(a7 hits j).length:=by
   rw [Finset.mul_sum,← Finset.sum_add_distrib]
   apply Finset.sum_congr rfl;intro j _;ring
  have sI : ∑ j ∈ Finset.Ico 0 (n*n),(a7 hits j).length=hits.length:=by
   rw [← mA]
   clear mA gW kC jR
   generalize n*n=m
   induction m with
   | zero => simp
   | succ m ih =>
     rw [Finset.sum_Ico_succ_top (Nat.zero_le _),ih,List.range_succ,List.map_append,List.sum_append]
     simp
  rw [gq,sI]
  simp only [Finset.sum_const,Nat.card_Ico,Nat.sub_zero,smul_eq_mul]
  omega
 refine ac.weaken (T:=4+(3+(4+(1+(2+∑ j ∈ Finset.Ico 0 (n*n),(32+16*(a7 hits j).length+3)))))) ?_
  (by omega) (fun _ h => h)
 refine ac.seq (a9 (M:=M) (dst:=dj) (v:=19*S) Z Z hstd.z
  (by simp [hS];repeat' apply And.intro <;> omega) (by simp [hS]) (by omega)) ?_
 intro s1 ⟨hm1,pY,hr1⟩
 have h1 : ∀ r < 100,r≠dj->s1.reg r=st.reg r:=hr1
 have wO : n < S:=by
  have : n ≤ n*n+1:=by cases n with | zero => omega | succ k => nlinarith
  omega
 refine ac.seq (cM (M:=M) (av:=19*S) (vv:=n) Z Z
  (by rw [h1 R_ZERO Z Z,hstd.z])
  (by simp [pY];omega) (by simp [h1 R_N Z Z,hn];omega)
  (by simp [pY]) (by simp [h1 R_N Z Z,hn])) ?_
 intro s2 ⟨hm2,hr2⟩
 refine ac.seq (a9 (M:=M) (dst:=a8) (v:=19*S+1) Z Z
  (by rw [hr2 R_ZERO Z,h1 R_ZERO Z Z,hstd.z])
  (by simp [hr2 dj Z,pY];omega) (by simp [hr2 dj Z,pY]) (by omega)) ?_
 intro s3 ⟨hm3,uj,hr3⟩
 have hc4 : ac M (aC am 0) s3 1 fun s4 =>
   s4.mem=update st.mem (19*S) n ∧
   (∀ r < 52,r≠dj->s4.reg r=st.reg r) ∧
   s4.reg dj=19*S∧s4.reg a8=19*S+1∧s4.reg am=0 :=
  ⟨{ s3 with reg:=update s3.reg am (0 % M) },1,Eval.const am 0 s3,le_refl _,
   by rw [hm3,hm2,hm1],
   fun r hr hne => by
    dsimp only
    rw [uN (show r≠am by dsimp only [am];omega),
      hr3 r (by omega) (by dsimp only [a8];omega),hr2 r (by omega),h1 r (by omega) hne],
   by simp [hr3 dj Z Z,hr2 dj Z,pY],
   by simp [uN (Z : a8≠am),uj],
   by simp [mLt (by omega : 0 < M)]⟩
 refine ac.seq hc4 ?_
 intro s4 ⟨hm4,hr4,a1N,kN,pB⟩
 have gu:=bH (M:=M) (idx:=am) (stop:=cF) (rOne:=R_ONE)
  (body:=ag [
   ab ay (b8 (aa (a0 am) (ad 1))),
   .ifLT R_ZERO ay (ag [
    ab aW (b8 (aa (aw (ad 15) (a0 ar)) (a0 am))),
    ab bz (b8 (aa (aw (ad 16) (a0 ar)) (a0 am))),
    aO (a0 a8) (aa (a0 aW) (ad 1)),
    bN a8 a8 R_ONE,
    aC bp 0,
    cn bp aW R_ONE (ag [
     aO (a0 a8) (b8 (aa (aa (aw (ad 18) (a0 ar)) (a0 bz)) (a0 bp))),
     bN a8 a8 R_ONE
    ])
   ]) (ag [
    aO (a0 a8) (ad 0),
    bN a8 a8 R_ONE
   ])
  ])
  (Inv:=fun k s =>
   (∀ r < 52,r≠dj->s.reg r=st.reg r) ∧
   s.reg dj=19*S ∧
   s.reg a8=19*S+1+(pref k).length ∧
   s.mem (19*S)=n ∧
   aX s.mem (19*S+1) (pref k) ∧
   (∀ x,(x < 19*S∨19*S+1+(pref k).length ≤ x)->s.mem x=st.mem x))
  (bound:=fun k => 32+16*(a7 hits k).length) Z Z
  (by
   intro k s ⟨hreg,pm,gQ,hmn,pF,fC⟩ hk fE hlt _
   have fF : k < n*n:=by rw [hreg cF Z Z,hn2] at hlt;exact hlt
   have hz_s : s.reg R_ZERO=0:=by rw [hreg R_ZERO Z Z,hstd.z]
   have hS_s : s.reg ar=S:=by rw [hreg ar Z Z,hS]
   have hpref_k_S:=jR k (by omega)
   have hpref_k1_S:=jR (k+1) (by omega)
   have n0 : s.mem (k+1)=(bf n w).getD k 0:=by
    rw [fC (k+1) (Or.inl (by omega)),jD (k+1) (Or.inl (by omega))]
    have:=(d9 n w).2.1 k (by rw [ca];exact fF)
    rwa [show 1+k=k+1 by omega] at this
   have hw_lt_M : (bf n w).getD k 0 < M:=by
    have h1 : (bf n w).getD k 0 < bQ C n:=by
     have jN : 0 < n:=Nat.pos_of_ne_zero (fun h0 => by subst h0;simp at fF)
     have hi : k / n < n:=Nat.div_lt_of_lt_mul fF
     have hj : k % n < n:=Nat.mod_lt k jN
     have hkeq : k=(k / n)*n+k % n:=by rw [mul_comm];exact (Nat.div_add_mod k n).symm
     have hg:=dh n w ⟨k / n,hi⟩ ⟨k % n,hj⟩
     dsimp only at hg;rw [← hkeq] at hg;rw [hg]
     exact lt_of_le_of_lt (hV.2.2 _ _) (dB C n)
    have h4:=cD C n;have hB:=d3 C n
    have : bQ C n ≤ (bQ C n) ^ 4:=le_trans (by simp) (pR (by omega) (Z : 1 ≤ 4))
    omega
   obtain ⟨sa,ha,hma,hda,hra⟩:=bv (M:=M) (dst:=ay)
    (e:=b8 (aa (a0 am) (ad 1))) (st:=s) Z Z hz_s
    (by simp [hk];omega) (by simp only [eMem_eval,eAdd_eval,eReg_eval,eLit_eval,hk,n0];omega)
   have hda' : sa.reg ay=(bf n w).getD k 0:=by
    rw [hda];simp only [eMem_eval,eAdd_eval,eReg_eval,eLit_eval,hk,n0]
   have fK : a5 54 s sa:=fun r hr => hra r (by omega) (by dsimp only [ay];omega)
   have fD : pref (k+1)=pref k ++ d4 n w k:=by
    dsimp only [pref];rw [List.range_succ,List.flatMap_append];simp
   by_cases hw0 : (bf n w).getD k 0=0
   .
    have hent : d4 n w k=[0]:=by unfold d4;rw [if_pos hw0]
    obtain ⟨sb,hb,hmb,hrb⟩:=bx (M:=M) (addr:=a0 a8) (val:=ad 0) (st:=sa)
     Z Z (by rw [fK R_ZERO Z,hz_s])
     (by simp [fK a8 Z,gQ];omega) (by simp;omega)
    have hinc : Eval M (bN a8 a8 R_ONE) sb
      { sb with reg:=update sb.reg a8 (wordOp M .add (sb.reg a8) (sb.reg R_ONE)) } 1 :=
     Eval.binop .add a8 a8 R_ONE sb
    set sc:={ sb with reg:=update sb.reg a8 (wordOp M .add (sb.reg a8) (sb.reg R_ONE)) }
    have wH : sc.reg a8=19*S+1+(pref (k+1)).length:=by
     simp only [sc,uS,wordOp,hrb a8 Z,fK a8 Z,gQ,
      hrb R_ONE Z,fK R_ONE Z,fE,fD,hent,List.length_append,List.length_singleton]
     rw [mLt (by omega)];omega
    have m5 : sc.mem=update s.mem (19*S+1+(pref k).length) 0:=by
     simp only [sc,hmb,eReg_eval,eLit_eval,fK a8 Z,gQ,hma]
    refine ⟨sc,_,Eval.seq ha (Eval.ifLT_false (by rw [fK R_ZERO Z,hz_s,hda',hw0];omega) (Eval.seq hb hinc)),
     by dsimp [Expr.cost,b8,aa,a0,ad];omega,
     by simp [sc,hrb am Z,fK am Z,hk],
     by simp [sc,hrb cF Z,fK cF Z],
     by simp [sc,hrb R_ONE Z,fK R_ONE Z,fE],
     fun r hr hne => by
      simp only [uN (show r≠am by dsimp only [am];omega),sc,
       uN (show r≠a8 by dsimp only [a8];omega)]
      rw [hrb r (by omega),fK r (by omega),hreg r hr hne],
     by simp [sc,hrb dj Z,fK dj Z,pm],
     by simp [wH],
     by rw [m5,uN (by omega)];exact hmn,
     ?_,?_⟩
    .
     rw [fD,hent]
     refine d6 (fun i hi => by rw [m5,uN (by omega)];exact pF i hi)
      (fun i hi => by
       simp only [List.length_singleton] at hi
       have hi0 : i=0:=by omega
       subst hi0
       rw [m5,show 19*S+1+(pref k).length+0=19*S+1+(pref k).length by omega,uS];rfl)
    .
     intro x hx
     rw [fD,hent,List.length_append,List.length_singleton] at hx
     rw [m5,uN (by rcases hx with h' | h' <;> omega)]
     exact fC x (by rcases hx with h' | h' <;> omega)
   .
    have yP : 0 < (bf n w).getD k 0:=by omega
    set bk:=a7 hits k
    have hent : d4 n w k=(bk.length+1) :: bk:=by unfold d4;rw [if_neg hw0]
    have hpref_k1_eq : (pref (k+1)).length=(pref k).length+bk.length+1:=by
     rw [fD,hent,List.length_append,List.length_cons];omega
    have mV : sa.mem (15*S+k)=bk.length:=by rw [hma,fC _ (Or.inl (by omega))];exact hcnt k fF
    have z8 : sa.mem (16*S+k)=((List.range k).map (fun j => (a7 hits j).length)).sum:=by
     rw [hma,fC _ (Or.inl (by omega))];exact hoff k fF
    set offk:=((List.range k).map (fun j => (a7 hits j).length)).sum
    have hoff_add_le : offk+bk.length ≤ hits.length:=by
     have h1 : offk+bk.length=((List.range (k+1)).map (fun j => (a7 hits j).length)).sum:=by
      rw [List.range_succ,List.map_append,List.sum_append];simp [offk,bk]
     rw [h1];exact kC (k+1) (by omega)
    have wJ : aX sa.mem (18*S+offk) bk:=fun t ht => by
     rw [hma,fC _ (Or.inl (by omega))]
     have hb0:=xH k fF
     rw [hoff k fF] at hb0
     exact hb0 t ht
    have sZ : ac M (ag [
      ab aW (b8 (aa (aw (ad 15) (a0 ar)) (a0 am))),
      ab bz (b8 (aa (aw (ad 16) (a0 ar)) (a0 am))),
      aO (a0 a8) (aa (a0 aW) (ad 1)),
      bN a8 a8 R_ONE,
      aC bp 0,
      cn bp aW R_ONE (ag [
       aO (a0 a8) (b8 (aa (aa (aw (ad 18) (a0 ar)) (a0 bz)) (a0 bp))),
       bN a8 a8 R_ONE
      ])
     ]) sa (24+16*bk.length) fun sc =>
      a5 52 sa sc∧sc.reg am=k∧sc.reg a8=19*S+1+(pref k).length+(bk.length+1) ∧
      sc.mem (19*S+1+(pref k).length)=bk.length+1 ∧
      aX sc.mem (19*S+1+(pref k).length+1) bk ∧
      bs (19*S+1+(pref k).length) (19*S+1+(pref k).length+(bk.length+1)) sa sc:=by
     dsimp only [ag]
     refine ac.weaken (T:=7+(7+(5+(1+(1+(2+bk.length*(13+3))))))) ?_ (by omega) (fun _ h => h)
     refine ac.seq (a9 (M:=M) (dst:=aW) (v:=bk.length) Z Z
      (by rw [fK R_ZERO Z,hz_s])
      (by simp [fK ar Z,hS_s,fK am Z,hk];repeat' apply And.intro <;> omega)
      (by simp [fK ar Z,hS_s,fK am Z,hk,mV]) (by omega)) ?_
     intro c1 ⟨hmc1,h3_1,hrc1⟩
     have hr1 : a5 55 sa c1:=fun r hr => hrc1 r (by omega) (by dsimp only [aW];omega)
     refine ac.seq (a9 (M:=M) (dst:=bz) (v:=offk) Z Z
      (by rw [hr1 R_ZERO Z,fK R_ZERO Z,hz_s])
      (by simp [hr1 ar Z,fK ar Z,hS_s,hr1 am Z,fK am Z,hk];repeat' apply And.intro <;> omega)
      (by simp [hr1 ar Z,fK ar Z,hS_s,hr1 am Z,fK am Z,hk,hmc1,z8]) (by omega)) ?_
     intro c2 ⟨hmc2,h4_2,hrc2⟩
     have hr2 : a5 55 sa c2:=hr1.trans (fun r hr => hrc2 r (by omega) (by dsimp only [bz];omega))
     have h3_2 : c2.reg aW=bk.length:=by rw [hrc2 aW Z Z,h3_1]
     refine ac.seq (cM (M:=M) (av:=19*S+1+(pref k).length) (vv:=bk.length+1) Z Z
      (by rw [hr2 R_ZERO Z,fK R_ZERO Z,hz_s])
      (by simp [hr2 a8 Z,fK a8 Z,gQ];omega)
      (by simp [h3_2];omega)
      (by simp [hr2 a8 Z,fK a8 Z,gQ]) (by simp [h3_2])) ?_
     intro c3 ⟨hmc3,hrc3⟩
     have ha4 : ac M (bN a8 a8 R_ONE) c3 1 fun c4 =>
       c4.mem=c3.mem∧c4.reg a8=19*S+1+(pref k).length+1∧(∀ r,r≠a8->c4.reg r=c3.reg r) :=
      ⟨{ c3 with reg:=update c3.reg a8 (wordOp M .add (c3.reg a8) (c3.reg R_ONE)) },1,
       Eval.binop .add a8 a8 R_ONE c3,le_refl _,rfl,
       by simp [wordOp,hrc3 a8 Z,hr2 a8 Z,fK a8 Z,gQ,
        hrc3 R_ONE Z,hr2 R_ONE Z,fK R_ONE Z,fE,
        mLt (by omega : 19*S+1+(pref k).length+1 < M)],
       fun r hr => by simp [uN hr]⟩
     refine ac.seq ha4 ?_
     intro c4 ⟨hmc4,kN',hrc4⟩
     have hc5 : ac M (aC bp 0) c4 1 fun c5 =>
       c5.mem=update sa.mem (19*S+1+(pref k).length) (bk.length+1) ∧
       a5 52 sa c5∧c5.reg a8=19*S+1+(pref k).length+1∧c5.reg am=k ∧
       c5.reg aW=bk.length∧c5.reg bz=offk∧c5.reg bp=0 :=
      ⟨{ c4 with reg:=update c4.reg bp (0 % M) },1,Eval.const bp 0 c4,le_refl _,
       by rw [hmc4,hmc3,hmc2,hmc1],
       fun r hr => by
        dsimp only
        rw [uN (show r≠bp by dsimp only [bp];omega),
         hrc4 r (by dsimp only [a8];omega),hrc3 r (by omega),hr2 r (by omega)],
       by simp [uN (Z : a8≠bp),kN'],
       by simp [uN (Z : am≠bp),hrc4 am Z,hrc3 am Z,hr2 am Z,fK am Z,hk],
       by simp [uN (Z : aW≠bp),hrc4 aW Z,hrc3 aW Z,h3_2],
       by simp [uN (Z : bz≠bp),hrc4 bz Z,hrc3 bz Z,h4_2],
       by simp [mLt (by omega : 0 < M)]⟩
     refine ac.seq hc5 ?_
     intro c5 ⟨hmc5,hrc5,a1e,hk_5,h3_5,h4_5,h5_5⟩
     have gr:=bH (M:=M) (idx:=bp) (stop:=aW) (rOne:=R_ONE)
      (body:=ag [
       aO (a0 a8) (b8 (aa (aa (aw (ad 18) (a0 ar)) (a0 bz)) (a0 bp))),
       bN a8 a8 R_ONE
      ])
      (Inv:=fun t si =>
       a5 52 sa si∧si.reg am=k∧si.reg aW=bk.length∧si.reg bz=offk ∧
       si.reg a8=19*S+1+(pref k).length+1+t ∧
       si.mem (19*S+1+(pref k).length)=bk.length+1 ∧
       (∀ j < t,si.mem (19*S+1+(pref k).length+1+j)=bk.getD j 0) ∧
       bs (19*S+1+(pref k).length) (19*S+1+(pref k).length+1+t) sa si)
      (bound:=fun _ => 13) Z Z
      (by
       intro t si ⟨hr_i,hk_i,h3_i,h4_i,tP,yr,vS,hm_i⟩ ht vM hlt _
       have rX : t < bk.length:=by rw [h3_i] at hlt;exact hlt
       have hz_i : si.reg R_ZERO=0:=by rw [hr_i R_ZERO Z,fK R_ZERO Z,hz_s]
       have hS_i : si.reg ar=S:=by rw [hr_i ar Z,fK ar Z,hS_s]
       have zx : si.mem (18*S+offk+t)=bk.getD t 0:=by
        rw [hm_i _ (Or.inl (by omega))];exact wJ t rX
       obtain ⟨si1,hsi1,a22,kq⟩:=bx (M:=M)
        (addr:=a0 a8) (val:=b8 (aa (aa (aw (ad 18) (a0 ar)) (a0 bz)) (a0 bp))) (st:=si)
        Z Z hz_i (by simp [tP];omega)
        (by simp [hS_i,h4_i,ht];repeat' apply And.intro <;> omega)
       have a0n : Eval M (bN a8 a8 R_ONE) si1
         { si1 with reg:=update si1.reg a8 (wordOp M .add (si1.reg a8) (si1.reg R_ONE)) } 1 :=
        Eval.binop .add a8 a8 R_ONE si1
       set si2:={ si1 with reg:=update si1.reg a8 (wordOp M .add (si1.reg a8) (si1.reg R_ONE)) }
       have sr : si2.mem=update si.mem (19*S+1+(pref k).length+1+t) (bk.getD t 0):=by
        simp only [si2,a22,eReg_eval,eMem_eval,eAdd_eval,eMul_eval,eLit_eval,tP,hS_i,h4_i,ht,zx]
       refine ⟨si2,_,Eval.seq hsi1 a0n,by dsimp [Expr.cost,a0,b8,aa,aw,ad];omega,
        by simp [si2,kq bp Z,ht],
        by simp [si2,kq aW Z],
        by simp [si2,kq R_ONE Z,vM],
        fun r hr => by simp only [uN (show r≠bp by dsimp only [bp];omega),si2,
         uN (show r≠a8 by dsimp only [a8];omega)];rw [kq r (by omega),hr_i r hr],
        by simp [si2,kq am Z,hk_i],
        by simp [si2,kq aW Z,h3_i],
        by simp [si2,kq bz Z,h4_i],
        by simp [si2,wordOp,kq a8 Z,tP,kq R_ONE Z,vM,
         mLt (by omega : 19*S+1+(pref k).length+1+t+1 < M)];omega,
        by rw [sr,uN (by omega)];exact yr,
        fun j hj => by
         by_cases hjt : j=t
         . subst hjt;rw [sr,uS]
         . rw [sr,uN (by omega)];exact vS j (by omega),
        fun x hx => by rw [sr,uN (by rcases hx with h' | h' <;> omega)];exact hm_i x (by rcases hx with h' | h' <;> omega)⟩)
      (lo:=0) (hi:=bk.length) (st:=c5) (Nat.zero_le _) (by omega) h5_5 h3_5
      (by rw [hrc5 R_ONE Z,fK R_ONE Z,fE])
      ⟨hrc5,hk_5,h3_5,h4_5,by simpa using a1e,by rw [hmc5,uS],
       fun j hj => by omega,fun x hx => by rw [hmc5,uN (by rcases hx with h' | h' <;> omega)]⟩
     obtain ⟨c6,t6,he6,ht6,_,_,_,hr6,hk6,_,_,xm,zY,ye,vV⟩:=gr
     refine ⟨c6,t6,he6,?_,hr6,hk6,by omega,zY,ye,fun x hx => vV x (by rcases hx with h' | h' <;> omega)⟩
     simp only [Finset.sum_const,Nat.card_Ico,Nat.sub_zero,smul_eq_mul] at ht6;exact ht6
    obtain ⟨sc,tc,hec,htc,hrc,hkc,a1C,yN,wR,nJ⟩:=sZ
    refine ⟨sc,_,Eval.seq ha (Eval.ifLT_true (by rw [fK R_ZERO Z,hz_s,hda'];exact yP) hec),
     by dsimp [Expr.cost,b8,aa,a0,ad];omega,
     hkc,by rw [hrc cF Z,fK cF Z],by rw [hrc R_ONE Z,fK R_ONE Z,fE],
     fun r hr hne => by simp only [uN (show r≠am by dsimp only [am];omega)];rw [hrc r hr,fK r (by omega),hreg r hr hne],
     by simp only [uN (Z : dj≠am)];rw [hrc dj Z,fK dj Z,pm],
     by simp only [uN (Z : a8≠am)];rw [a1C,fD,hent,List.length_append,List.length_cons];omega,
     by rw [nJ _ (Or.inl (by omega)),hma];exact hmn,
     ?_,?_⟩
    .
     rw [fD,hent]
     refine d6 (fun i hi => by rw [nJ _ (Or.inl (by omega)),hma];exact pF i hi) ?_
     intro i hi
     cases i with
     | zero => simpa using yN
     | succ i' =>
       simp only [List.length_cons] at hi
       have mX : 19*S+1+(pref k).length+(i'+1)=19*S+1+(pref k).length+1+i':=by omega
       rw [mX,wR i' (by omega)];rfl
    .
     intro x hx
     rw [fD,hent,List.length_append,List.length_cons] at hx
     rw [nJ x (by rcases hx with h' | h' <;> omega),hma]
     exact fC x (by rcases hx with h' | h' <;> omega))
  (lo:=0) (hi:=n*n) (st:=s4) (Nat.zero_le _) (by omega) pB
  (by rw [hr4 cF Z Z,hn2]) (by rw [hr4 R_ONE Z Z,hstd.one])
  ⟨hr4,a1N,by simpa [pref] using kN,by rw [hm4,uS],
   fun i hi => by simp [pref] at hi,fun x hx => by rw [hm4,uN (by rcases hx with h' | h' <;> omega)]⟩
 obtain ⟨s5,t5,he5,ht5,_,_,_,_,a1Z,_,hmn5,xK,wF⟩:=gu
 refine ⟨s5,t5,he5,ht5,a1Z,fun a => ?_⟩
 cases a with
 | zero => simp [e0,hmn5]
 | succ a' =>
   by_cases ha : a' < (pref (n*n)).length
   .
    have mX : 19*S+(a'+1)=19*S+1+a':=by omega
    rw [mX,xK a' ha]
    simp [e0,pref]
   .
    have vG : s5.mem (19*S+(a'+1))=0:=by
     rw [wF _ (Or.inr (by omega))]
     exact r3 _ (by omega)
    rw [vG]
    have hlen : (e0 n w).length ≤ a'+1:=by
     simp only [e0,List.length_cons]
     change (pref (n*n)).length+1 ≤ a'+1;omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none hlen]
def mainEStmt (C : ℕ) : EStmt :=
 bA [
  .basic (dS C),
  .basic e7,
  dz,
  ea,
  .basic dX
 ]
private lemma eL (engC hMax b1 b2 X : ℕ)
  (hX : 1 ≤ X) (hh : hMax+4 ≤ X) (hb1 : b1 ≤ X) (hb2 : b2 ≤ X) :
  (120*engC+5000)*(hMax+1)*(hMax+4) ^ 2 +
  (hMax+1)*(2*(b2*(10*b1+20)+45)+60*b1+2000)+80 ≤
  (150*engC+10000)*X ^ 3:=by
 have ht1 : (120*engC+5000)*(hMax+1)*(hMax+4) ^ 2 ≤ (120*engC+5000)*X ^ 3:=by
  have ha : (hMax+1)*(hMax+4) ^ 2 ≤ X*X ^ 2 :=
   mM (by omega) (pL hh 2)
  have hb : X*X ^ 2=X ^ 3:=by ring
  calc (120*engC+5000)*(hMax+1)*(hMax+4) ^ 2
    = (120*engC+5000)*((hMax+1)*(hMax+4) ^ 2):=by ring
   _ ≤ (120*engC+5000)*X ^ 3:=mL _ (hb ▸ ha)
 have ht2 : (hMax+1)*(2*(b2*(10*b1+20)+45)+60*b1+2000)+80 ≤ 5000*X ^ 3:=by
  have ha : 10*b1+20 ≤ 30*X:=by omega
  have hb : b2*(10*b1+20) ≤ 30*X ^ 2:=by
   calc b2*(10*b1+20) ≤ X*(30*X):=mM hb2 ha
    _ = 30*X ^ 2:=by ring
  have hc : 1 ≤ X ^ 2:=oP 2 X hX
  have hd : X ≤ X ^ 2:=by rw [sq];exact Nat.le_mul_of_pos_right X hX
  have gr : 2*(b2*(10*b1+20)+45)+60*b1+2000 ≤ 3000*X ^ 2:=by
   have e1 : 2*(b2*(10*b1+20)+45)+60*b1+2000=2*(b2*(10*b1+20))+60*b1+2090:=by ring
   rw [e1]
   have s1 : 2*(b2*(10*b1+20)) ≤ 60*X ^ 2:=by
    calc 2*(b2*(10*b1+20)) ≤ 2*(30*X ^ 2):=mL 2 hb
     _ = 60*X ^ 2:=by ring
   have s2 : 60*b1 ≤ 60*X ^ 2:=mL 60 (le_trans hb1 hd)
   have s3 : 2090 ≤ 2880*X ^ 2:=le_trans (Z : 2090 ≤ 2880*1) (mL 2880 hc)
   calc 2*(b2*(10*b1+20))+60*b1+2090
     ≤ 60*X ^ 2+60*X ^ 2+2880*X ^ 2:=Nat.add_le_add (Nat.add_le_add s1 s2) s3
    _ = 3000*X ^ 2:=by ring
  have kI : (hMax+1)*(2*(b2*(10*b1+20)+45)+60*b1+2000) ≤ 3000*X ^ 3:=by
   calc (hMax+1)*_ ≤ X*(3000*X ^ 2):=mM (by omega) gr
    _ = 3000*X ^ 3:=by ring
  have hX3 : 1 ≤ X ^ 3:=oP 3 X hX
  have h80 : 80 ≤ 2000*X ^ 3:=le_trans (Z : 80 ≤ 2000*1) (mL 2000 hX3)
  calc (hMax+1)*(2*(b2*(10*b1+20)+45)+60*b1+2000)+80
    ≤ 3000*X ^ 3+2000*X ^ 3:=Nat.add_le_add kI h80
   _ = 5000*X ^ 3:=by ring
 have a28 : (120*engC+5000)*X ^ 3+5000*X ^ 3 ≤ (150*engC+10000)*X ^ 3:=by
  have : 120*engC+5000+5000 ≤ 150*engC+10000:=by omega
  have h1 : (120*engC+5000)*X ^ 3+5000*X ^ 3=(120*engC+5000+5000)*X ^ 3:=by ring
  rw [h1];exact mR _ this
 rw [Nat.add_assoc]
 exact le_trans (Nat.add_le_add ht1 ht2) a28
lemma eb (engC C n : ℕ) :
  let B:=bQ C n
  let H:=a6 (n*n)
  let L:=bd C n
  let szMax:=2 ^ H*L ^ 2+1
  let hMax:=a6 (2*szMax+1)
  let logN:=(n+2).log2+1
  let T0:=(1000*engC+200000)*(4*C+25) ^ 4
  let K0:=24*(C+1) ^ 2
  (C+4*H+30)+((40*2 ^ H+20) +
   (4*(H+1)*(aB engC hMax B+80)*5 ^ pow3CeilExp (6*2 ^ H*L ^ 2) +
   (aB engC hMax B*5 ^ pow3CeilExp (6*szMax) +
   (35*(n*n+szMax)+30))))+1 ≤
  T0*logN ^ 4*5 ^ pow3CeilExp (K0*(n+2) ^ 2*logN ^ 2):=by
 intro B H L szMax hMax logN T0 K0
 have hlogN_ge2 : 2 ≤ logN:=by
  have : 1 ≤ (n+2).log2:=by rw [Nat.le_log2 (by omega)];omega
  dsimp only [logN];omega
 have kk : n+2 < 2 ^ logN:=(Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
 have hH_le : H ≤ 2*logN:=by
  apply cV
  calc n*n ≤ (n+2) ^ 2:=by rw [sq];exact mM (by omega) (by omega)
   _ ≤ (2 ^ logN) ^ 2:=pL (le_of_lt kk) 2
   _ = 2 ^ (2*logN):=by rw [← pow_mul,mul_comm]
 have yV : H+1 ≤ 3*logN:=by omega
 obtain ⟨kD,kG,_,_,_,_,_,uA⟩:=ch C n
 change szMax ≤ 2*(C+1) ^ 2*(n+2) ^ 4+1 at kG
 have xA : 6*szMax ≤ K0*(n+2) ^ 2*logN ^ 2:=by
  have h6_pos : 6 ≤ 12*(C+1) ^ 2*(n+2) ^ 2*logN ^ 2 :=
   le_trans (Z : 6 ≤ 12*1*1*1)
    (mM (mM (mL 12 (oP 2 _ (by omega)))
     (oP 2 _ (by omega))) (oP 2 _ (by omega)))
  have h6_2H : 6*2 ^ H*L ^ 2 ≤ 12*(C+1) ^ 2*(n+2) ^ 2*logN ^ 2:=uA
  have gq : 6*szMax=6*2 ^ H*L ^ 2+6:=by dsimp only [szMax];ring
  have hKsplit : K0*(n+2) ^ 2*logN ^ 2 =
    12*(C+1) ^ 2*(n+2) ^ 2*logN ^ 2+12*(C+1) ^ 2*(n+2) ^ 2*logN ^ 2:=by
   dsimp only [K0];ring
  omega
 have hhMax_le : hMax ≤ (2*C+12)*logN:=by
  apply cV
  have hC2 : (C+2) ^ 2 ≤ 2 ^ (2*C+4):=dG C
  have n2 : (C+1) ^ 2 ≤ (C+2) ^ 2:=pL (by omega) 2
  have hpos : 1 ≤ (C+2) ^ 2*(n+2) ^ 4 :=
   Nat.mul_pos (oP 2 _ (by omega)) (oP 4 _ (by omega))
  have h1 : 2*szMax+1 ≤ 16*(C+2) ^ 2*(n+2) ^ 4:=by
   have hsq : (C+1) ^ 2*(n+2) ^ 4 ≤ (C+2) ^ 2*(n+2) ^ 4:=mR _ n2
   have h4 : 2*(2*(C+1) ^ 2*(n+2) ^ 4+1)+1=4*((C+1) ^ 2*(n+2) ^ 4)+3:=by ring
   have h16 : 16*(C+2) ^ 2*(n+2) ^ 4=4*((C+2) ^ 2*(n+2) ^ 4)+12*((C+2) ^ 2*(n+2) ^ 4):=by ring
   omega
  have hn4 : (n+2) ^ 4 ≤ 2 ^ (4*logN):=by
   calc (n+2) ^ 4 ≤ (2 ^ logN) ^ 4:=pL (le_of_lt kk) 4
    _ = 2 ^ (4*logN):=by rw [← pow_mul,mul_comm]
  have hexp : 4+(2*C+4)+4*logN ≤ (2*C+12)*logN:=by
   have ha : 2*C+8 ≤ (2*C+8)*logN:=Nat.le_mul_of_pos_right _ (by omega)
   have hb : (2*C+12)*logN=(2*C+8)*logN+4*logN:=by ring
   omega
  calc 2*szMax+1 ≤ 16*(C+2) ^ 2*(n+2) ^ 4:=h1
   _ ≤ 2 ^ 4*2 ^ (2*C+4)*2 ^ (4*logN):=mM (mM (by norm_num) hC2) hn4
   _ = 2 ^ (4+(2*C+4)+4*logN):=by rw [← pow_add,← pow_add]
   _ ≤ 2 ^ ((2*C+12)*logN):=pR Z hexp
 have v9 : (2*B).log2+1 ≤ (C+6)*logN:=by
  have yw : 2*B < 2 ^ ((C+6)*logN):=by
   have h1 : (n+2) ^ (C+1) ≤ 2 ^ ((C+1)*logN):=by
    calc (n+2) ^ (C+1) ≤ (2 ^ logN) ^ (C+1):=pL (le_of_lt kk) _
     _ = 2 ^ ((C+1)*logN):=by rw [← pow_mul,mul_comm]
   have h5 : 5+(C+1)*logN < (C+6)*logN:=by
    have : (C+6)*logN=(C+1)*logN+5*logN:=by ring
    omega
   calc 2*B=2 ^ 5*(n+2) ^ (C+1):=by dsimp only [B,bQ];ring
    _ ≤ 2 ^ 5*2 ^ ((C+1)*logN):=mL _ h1
    _ = 2 ^ (5+(C+1)*logN):=(pow_add 2 _ _).symm
    _ < 2 ^ ((C+6)*logN):=Nat.pow_lt_pow_right Z h5
  have hlt:=(Nat.log2_lt (by have:=d3 C n;omega)).mpr yw
  omega
 have sW : B.log2+2 ≤ (C+7)*logN:=by
  have ja : B≠0:=by have:=d3 C n;omega
  have h1 : B.log2 ≤ (2*B).log2:=by
   rw [Nat.le_log2 (by omega)]
   exact le_trans ((Nat.le_log2 ja).mp (le_refl B.log2)) (by omega)
  have h2 : (C+7)*logN=(C+6)*logN+logN:=by ring
  omega
 let D:=4*C+25
 have a0Z : 25 ≤ D:=by dsimp only [D];omega
 have t7 : 1 ≤ D*logN:=Nat.mul_pos (by omega) (by omega)
 have hhM4 : hMax+4 ≤ D*logN:=by
  have : (2*C+12)*logN+4*logN ≤ D*logN:=by
   have ha : (2*C+12)*logN+4*logN=(2*C+16)*logN:=by ring
   rw [ha];exact mR logN (by dsimp only [D];omega)
  omega
 have w9 : (2*B).log2+1 ≤ D*logN :=
  le_trans v9 (mR logN (by dsimp only [D];omega))
 have uT : B.log2+2 ≤ D*logN :=
  le_trans sW (mR logN (by dsimp only [D];omega))
 have zq : aB engC hMax B+80 ≤ (150*engC+10000)*D ^ 3*logN ^ 3:=by
  unfold aB
  have hpow : (150*engC+10000)*(D*logN) ^ 3=(150*engC+10000)*D ^ 3*logN ^ 3:=by ring
  rw [← hpow]
  exact eL engC hMax ((2*B).log2+1) (B.log2+2) (D*logN) t7 hhM4 w9 uT
 let P5:=5 ^ pow3CeilExp (K0*(n+2) ^ 2*logN ^ 2)
 have kT : 1 ≤ P5:=oP _ 5 Z
 have a0V : 5 ^ pow3CeilExp (6*2 ^ H*L ^ 2) ≤ P5:=by
  have hle : 6*2 ^ H*L ^ 2 ≤ 6*szMax:=by
   have hsp : 6*szMax=6*2 ^ H*L ^ 2+6:=by dsimp only [szMax];ring
   rw [hsp];exact Nat.le_add_right _ 6
  exact pR Z (b6 (le_trans hle xA))
 have xk : 5 ^ pow3CeilExp (6*szMax) ≤ P5 :=
  pR Z (b6 xA)
 have tk : szMax ≤ P5 :=
  le_trans (by omega : szMax ≤ 6*szMax)
   (le_trans (bS _) (le_trans (pL Z _) xk))
 have sS : 2 ^ H ≤ P5:=by
  have : 1 ≤ L ^ 2:=oP 2 _ (by dsimp only [L,bd];omega)
  have : 2 ^ H ≤ szMax:=by
   have : 2 ^ H*1 ≤ 2 ^ H*L ^ 2:=mL _ this
   dsimp only [szMax];omega
  exact le_trans this tk
 have hn2_le_P5 : n*n ≤ P5:=le_trans (aA (n*n)) sS
 have h1 : 4*(H+1)*(aB engC hMax B+80)*5 ^ pow3CeilExp (6*2 ^ H*L ^ 2) ≤
   12*(150*engC+10000)*D ^ 3*logN ^ 4*P5:=by
  calc 4*(H+1)*(aB engC hMax B+80)*5 ^ pow3CeilExp (6*2 ^ H*L ^ 2)
    ≤ 4*(3*logN)*((150*engC+10000)*D ^ 3*logN ^ 3)*P5 :=
        mM (mM (mL 4 yV) zq) a0V
   _ = 12*(150*engC+10000)*D ^ 3*logN ^ 4*P5:=by ring
 have h2 : aB engC hMax B*5 ^ pow3CeilExp (6*szMax) ≤
   (150*engC+10000)*D ^ 3*logN ^ 4*P5:=by
  have hlg : logN ^ 3 ≤ logN ^ 4:=pR (by omega) Z
  calc aB engC hMax B*5 ^ pow3CeilExp (6*szMax)
    ≤ ((150*engC+10000)*D ^ 3*logN ^ 3)*P5:=mM (by omega) xk
   _ ≤ ((150*engC+10000)*D ^ 3*logN ^ 4)*P5 :=
        mR P5 (mL _ hlg)
 have hrest : (C+4*H+30)+(40*2 ^ H+20)+(35*(n*n+szMax)+30)+1 ≤
   200*D ^ 3*logN ^ 4*P5:=by
  have a0R : 1 ≤ D ^ 3*logN ^ 4 :=
   Nat.mul_pos (oP 3 _ (by omega)) (oP 4 _ (by omega))
  have hCH : C+4*H+81 ≤ 80*D*logN:=by
   have ha : C ≤ D*logN:=le_trans (by dsimp only [D];omega) (Nat.le_mul_of_pos_right D (by omega))
   have hb : 4*H ≤ 8*logN:=by omega
   have hc : 8*logN ≤ D*logN:=mR logN (by omega)
   have hd : 81 ≤ 78*(D*logN):=by omega
   have he : 80*D*logN=D*logN+D*logN+78*(D*logN):=by ring
   omega
  have a0w : D*logN ≤ D ^ 3*logN ^ 4:=by
   have ha : D ≤ D ^ 3:=le_trans (by simp) (pR (by omega) (Z : 1 ≤ 3))
   have hb : logN ≤ logN ^ 4:=le_trans (by simp) (pR (by omega) (Z : 1 ≤ 4))
   exact mM ha hb
  have h1' : C+4*H+81 ≤ 80*D ^ 3*logN ^ 4*P5:=by
   calc C+4*H+81 ≤ 80*(D*logN):=by rw [← mul_assoc];exact hCH
    _ ≤ 80*(D ^ 3*logN ^ 4):=mL 80 a0w
    _ = 80*D ^ 3*logN ^ 4*1:=by ring
    _ ≤ 80*D ^ 3*logN ^ 4*P5:=mL _ kT
  have h2' : 40*2 ^ H+35*(n*n)+35*szMax ≤ 110*D ^ 3*logN ^ 4*P5:=by
   have ha : 40*2 ^ H+35*(n*n)+35*szMax ≤ 110*P5:=by omega
   calc 40*2 ^ H+35*(n*n)+35*szMax ≤ 110*P5:=ha
    _ = 110*1*P5:=by ring
    _ ≤ 110*(D ^ 3*logN ^ 4)*P5:=mR P5 (mL 110 a0R)
    _ = 110*D ^ 3*logN ^ 4*P5:=by ring
  calc (C+4*H+30)+(40*2 ^ H+20)+(35*(n*n+szMax)+30)+1
    = (C+4*H+81)+(40*2 ^ H+35*(n*n)+35*szMax):=by ring
   _ ≤ 80*D ^ 3*logN ^ 4*P5+110*D ^ 3*logN ^ 4*P5:=Nat.add_le_add h1' h2'
   _ ≤ 200*D ^ 3*logN ^ 4*P5:=by
        have : 80*D ^ 3*logN ^ 4*P5+110*D ^ 3*logN ^ 4*P5=190*(D ^ 3*logN ^ 4*P5):=by ring
        have h200 : 200*D ^ 3*logN ^ 4*P5=200*(D ^ 3*logN ^ 4*P5):=by ring
        rw [this,h200];exact mR _ Z
 have zR : 12*(150*engC+10000)*D ^ 3*logN ^ 4*P5 +
   (150*engC+10000)*D ^ 3*logN ^ 4*P5+200*D ^ 3*logN ^ 4*P5 ≤
   T0*logN ^ 4*P5:=by
  have vt : 13*(150*engC+10000)+200 ≤ (1000*engC+200000)*D:=by
   have h25 : 25*(1000*engC+200000) ≤ (1000*engC+200000)*D:=by
    rw [mul_comm];exact mL _ a0Z
   have h13 : 13*(150*engC+10000)+200 ≤ 25*(1000*engC+200000):=by
    have e1 : 13*(150*engC+10000)+200=1950*engC+130200:=by ring
    have e2 : 25*(1000*engC+200000)=25000*engC+5000000:=by ring
    rw [e1,e2]
    exact Nat.add_le_add (mR engC Z) Z
   exact le_trans h13 h25
  calc 12*(150*engC+10000)*D ^ 3*logN ^ 4*P5 +
     (150*engC+10000)*D ^ 3*logN ^ 4*P5+200*D ^ 3*logN ^ 4*P5
    = (13*(150*engC+10000)+200)*(D ^ 3*logN ^ 4*P5):=by ring
   _ ≤ ((1000*engC+200000)*D)*(D ^ 3*logN ^ 4*P5):=mR _ vt
   _ = T0*logN ^ 4*P5:=by dsimp only [T0,D];ring
 calc (C+4*H+30)+((40*2 ^ H+20) +
    (4*(H+1)*(aB engC hMax B+80)*5 ^ pow3CeilExp (6*2 ^ H*L ^ 2) +
    (aB engC hMax B*5 ^ pow3CeilExp (6*szMax) +
    (35*(n*n+szMax)+30))))+1
   = (4*(H+1)*(aB engC hMax B+80)*5 ^ pow3CeilExp (6*2 ^ H*L ^ 2) +
     aB engC hMax B*5 ^ pow3CeilExp (6*szMax)) +
     ((C+4*H+30)+(40*2 ^ H+20)+(35*(n*n+szMax)+30)+1):=by ring
  _ ≤ (12*(150*engC+10000)*D ^ 3*logN ^ 4*P5 +
     (150*engC+10000)*D ^ 3*logN ^ 4*P5) +
     200*D ^ 3*logN ^ 4*P5:=Nat.add_le_add (Nat.add_le_add h1 h2) hrest
  _ ≤ T0*logN ^ 4*P5:=zR
lemma eval_mainEStmt (eng : BigIntEngine) (C n : ℕ) (w : Fin n->Fin n->ℕ) (hV : ValidInput C w) :
  let prog:=ecompile eng.L eng.c 0 (mainEStmt C) ++ [.halt]
  let st0 : State:=⟨fun _ => 0,inputMemory n w⟩
  let M:=e9 C n
  let T0:=(1000*eng.C+200000)*(4*C+25) ^ 4
  let K0:=24*(C+1) ^ 2
  af eng prog M 0 (mainEStmt C) st0
   (T0*((n+2).log2+1) ^ 4*5 ^ pow3CeilExp (K0*(n+2) ^ 2*((n+2).log2+1) ^ 2) - 1) fun st' =>
   st'.reg dj=19*paramS C n ∧
   ∀ a : ℕ,st'.mem (19*paramS C n+a)=(e0 n w).getD a 0:=by
 intro prog st0 M T0 K0
 have htot:=eb eng.C C n
 dsimp only at htot
 have vg : (C+4*a6 (n*n)+30)+((40*2 ^ a6 (n*n)+20) +
   (4*(a6 (n*n)+1)*(aB eng.C (a6 (2*(2 ^ a6 (n*n)*(bd C n) ^ 2+1)+1)) (bQ C n)+80) *
    5 ^ pow3CeilExp (6*2 ^ a6 (n*n)*(bd C n) ^ 2) +
   (aB eng.C (a6 (2*(2 ^ a6 (n*n)*(bd C n) ^ 2+1)+1)) (bQ C n) *
    5 ^ pow3CeilExp (6*(2 ^ a6 (n*n)*(bd C n) ^ 2+1)) +
   (35*(n*n+(an (aG n w) (bf n w)).length)+30)))) ≤
   T0*((n+2).log2+1) ^ 4*5 ^ pow3CeilExp (K0*(n+2) ^ 2*((n+2).log2+1) ^ 2) - 1:=by
  have uv : (an (aG n w) (bf n w)).length ≤ 2 ^ a6 (n*n)*(bd C n) ^ 2+1:=by
   obtain ⟨hG_bas,_,_⟩:=dc n w
   have nw : ∀ x ∈ bf n w,x ≤ n ^ C:=by
    intro x hx;simp only [bf,List.mem_flatMap,List.mem_singleton] at hx
    rcases hx with ⟨i,_,j,_,rfl⟩;exact hV.2.2 i j
   have hact:=cz hG_bas nw (gb:=a6 (aG n w).length) (Nat.zero_le _)
   rw [ca] at hact
   have h1 : (an (aG n w) (bf n w)).length ≤
     (ap (aG n w) (bf n w) (a6 (aG n w).length) 0).length:=by
    rw [← bw (aA _),List.length_map]
    exact List.length_filter_le _ _
   have h2 : n*n*bd C n ≤ 2 ^ a6 (n*n)*bd C n :=
    mR _ (aA (n*n))
   have h3 : 2 ^ a6 (n*n)*bd C n ≤ 2 ^ a6 (n*n)*(bd C n) ^ 2 :=
    mL _ (by rw [sq];exact Nat.le_mul_of_pos_right _ (by unfold bd;omega))
   omega
  dsimp only [T0,K0]
  omega
 dsimp only [mainEStmt,bA]
 refine af.weaken ?_ vg (fun _ h => h)
 refine af.seq (af.ofBasic (eM C n w)) ?_
 intro s1 ⟨hm1,hstd1,hn1,um,hH1,hS1,htb1,sw⟩
 refine af.seq (af.ofBasic (eQ hV hstd1 um hS1 sw hm1)) ?_
 intro s2 ⟨hr12,a21,zk⟩
 have hstd2:=hr12.std Z hstd1
 refine af.seq (eu (eng:=eng) (prog:=prog) hV hstd2
  (by rw [hr12 d5 Z,hH1]) (by rw [hr12 ar Z,hS1])
  (by rw [hr12 az Z,htb1]) (by rw [hr12 bJ Z,sw]) a21) ?_
 intro s3 ⟨hr23,⟨cMeta,cPool,hcfg,hcm3,hcp3,_,a1b,hG3⟩,qz⟩
 have hr13 : a5 11 s1 s3:=(hr12.mono Z).trans hr23
 have qz' : ∀ x,(x < paramS C n∨18*paramS C n ≤ x)->s3.mem x=inputMemory n w x:=fun x hx => by
  rw [qz x hx];exact zk x (by rcases hx with h' | h' <;> omega)
 refine af.seq (eO (eng:=eng) (prog:=prog) hV (hr13.std Z hstd1)
  (by rw [hr13 R_N Z,hn1]) (by rw [hr13 cF Z,um])
  (by rw [hr13 ar Z,hS1]) (by rw [hr13 az Z,htb1])
  hcfg hcm3 hcp3 a1b hG3 qz') ?_
 intro s4 ⟨hr34,xY,a0j,a2f,zF⟩
 have hr14 : a5 11 s1 s4:=hr13.trans hr34
 exact af.ofBasic (eK hV (hr14.std Z hstd1)
  (by rw [hr14 R_N Z,hn1]) (by rw [hr14 cF Z,um])
  (by rw [hr14 ar Z,hS1]) xY a0j a2f zF)
end P
theorem OMA.solution : OMA.R_mo_104415_R1_H2_R1_H1_R1.H2 := by
 rintro ⟨L_eng,C_eng,c_eng,hlen_eng,hspec_eng⟩ C
 let eng : P.BigIntEngine:=⟨L_eng,C_eng,c_eng,hlen_eng,hspec_eng⟩
 let T0:=(1000*eng.C+200000)*(4*C+25) ^ 4
 let K0:=24*(C+1) ^ 2
 obtain ⟨A,hA⟩:=P.subcubic_from_five_pow T0 K0 4
 let prog:=P.ecompile eng.L eng.c 0 (P.mainEStmt C) ++ [.halt]
 refine ⟨P.fac,prog,P.paramD C,A,?_,?_⟩
 . unfold P.paramD;omega
 .
  intro n w hV
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩:=P.fac_spec hV
  refine ⟨h1,h2,h3,h4,h5,h6,h7,?_⟩
  have hmain:=P.eval_mainEStmt eng C n w hV
  obtain ⟨st',t,ht,hrun,hout,hmem⟩:=P.eprogram_halt hmain
  change t ≤ T0*((n+2).log2+1) ^ 4*5 ^ P.pow3CeilExp (K0*(n+2) ^ 2*((n+2).log2+1) ^ 2) - 1 at ht
  have ht1 : t+1 ≤ T0*((n+2).log2+1) ^ 4*5 ^ P.pow3CeilExp (K0*(n+2) ^ 2*((n+2).log2+1) ^ 2):=by
   have hpos : 1 ≤ T0*((n+2).log2+1) ^ 4*5 ^ P.pow3CeilExp (K0*(n+2) ^ 2*((n+2).log2+1) ^ 2):=by
    have hT0 : 1 ≤ T0:=Nat.mul_pos (by omega) (Nat.one_le_pow 4 _ (by omega))
    have hL4 : 1 ≤ ((n+2).log2+1) ^ 4:=Nat.one_le_pow 4 _ (by omega)
    have h5 : 1 ≤ 5 ^ P.pow3CeilExp (K0*(n+2) ^ 2*((n+2).log2+1) ^ 2):=Nat.one_le_pow _ 5 (by decide)
    exact Nat.mul_pos (Nat.mul_pos hT0 hL4) h5
   omega
  refine ⟨t+1,hA n (t+1) ht1,?_⟩
  have hrun' : OMA.S_mo_104415.run prog (P.paramD C) n w (t+1) =
    ⟨(P.mainEStmt C).len eng.L,st'.reg,st'.mem,true⟩:=hrun
  dsimp only
  rw [hrun']
  refine ⟨rfl,fun a => ?_⟩
  dsimp only
  rw [show st'.reg 0=19*P.paramS C n from hout,hmem a,
   P.encFlat_eq_target n w]
