import OMAReductions.R_mo_104415_R1_H2_R1_H1_R1
import Mathlib.Tactic
namespace OMA.P_mo_104415_R1_H2_R1_H1
open Function
open OMA.S_mo_104415
open OMA.R_mo_104415_R1_H2_R1
inductive Stmt where
  | nop
  | instr (i : Instr)
  | seq (a b : Stmt)
  | ifLT (l r : ℕ) (thn els : Stmt)
  | whileLT (l r : ℕ) (body : Stmt)
def Stmt.len : Stmt → ℕ
  | .nop => 0
  | .instr _ => 1
  | .seq a b => a.len + b.len
  | .ifLT _ _ thn els => 2 + els.len + thn.len
  | .whileLT _ _ body => 3 + body.len
def compile (base : ℕ) : Stmt → List Instr
  | .nop => []
  | .instr i => [i]
  | .seq a b => compile base a ++ compile (base + a.len) b
  | .ifLT l r thn els =>
      let elsBase := base + 1
      let thnBase := base + 2 + els.len
      let endLabel := thnBase + thn.len
      [.jumpLT l r thnBase] ++ compile elsBase els ++ [.jump endLabel] ++ compile thnBase thn
  | .whileLT l r body =>
      let bodyBase := base + 2
      let endLabel := base + 3 + body.len
      [.jumpLT l r bodyBase, .jump endLabel] ++ compile bodyBase body ++ [.jump base]
lemma compile_length (base : ℕ) (s : Stmt) : (compile base s).length = s.len := by
  induction s generalizing base with
  | nop => rfl
  | instr _ => rfl
  | seq a b iha ihb => simp [compile, Stmt.len, iha, ihb]
  | ifLT l r thn els iht ihe =>
      simp only [compile, Stmt.len, List.length_append, List.length_cons, List.length_nil, iht, ihe]
      omega
  | whileLT l r body ihb =>
      simp only [compile, Stmt.len, List.length_append, List.length_cons, List.length_nil, ihb]
      omega
def CodeAt (prog : List Instr) (base : ℕ) (code : List Instr) : Prop :=
  ∀ i (hi : i < code.length), prog[base + i]? = some code[i]
lemma codeAt_self (code suffix : List Instr) : CodeAt (code ++ suffix) 0 code := by
  intro i hi
  simp only [Nat.zero_add]
  rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
lemma codeAt_append_left {prog : List Instr} {base : ℕ} {c1 c2 : List Instr}
    (h : CodeAt prog base (c1 ++ c2)) : CodeAt prog base c1 := by
  intro i hi
  have hi' : i < (c1 ++ c2).length := by simp; omega
  have h1 := h i hi'
  rw [List.getElem_append_left hi] at h1
  exact h1
lemma codeAt_append_right {prog : List Instr} {base : ℕ} {c1 c2 : List Instr}
    (h : CodeAt prog base (c1 ++ c2)) : CodeAt prog (base + c1.length) c2 := by
  intro i hi
  have hi' : c1.length + i < (c1 ++ c2).length := by simp; omega
  have h1 := h (c1.length + i) hi'
  rw [Nat.add_assoc]
  rw [List.getElem_append_right (Nat.le_add_right _ _)] at h1
  simpa using h1
lemma codeAt_get {prog : List Instr} {base : ℕ} {c : List Instr}
    (h : CodeAt prog base c) {i : ℕ} (hi : i < c.length) :
    prog[base + i]? = some c[i] := h i hi
structure State where
  reg : ℕ → ℕ
  mem : ℕ → ℕ
inductive Eval (M : ℕ) : Stmt → State → State → ℕ → Prop where
  | nop (st : State) : Eval M .nop st st 0
  | const (dst val : ℕ) (st : State) :
      Eval M (.instr (.const dst val)) st
        { st with reg := update st.reg dst (val % M) } 1
  | binop (op : WordOp) (dst l r : ℕ) (st : State) :
      Eval M (.instr (.calc op dst l r)) st
        { st with reg := update st.reg dst (wordOp M op (st.reg l) (st.reg r)) } 1
  | load (dst addr : ℕ) (st : State) :
      Eval M (.instr (.load dst addr)) st
        { st with reg := update st.reg dst (st.mem (st.reg addr)) } 1
  | store (addr src : ℕ) (st : State) :
      Eval M (.instr (.store addr src)) st
        { st with mem := update st.mem (st.reg addr) (st.reg src) } 1
  | seq {a b : Stmt} {st1 st2 st3 : State} {t1 t2 : ℕ} :
      Eval M a st1 st2 t1 → Eval M b st2 st3 t2 → Eval M (.seq a b) st1 st3 (t1 + t2)
  | ifLT_true {l r : ℕ} {thn els : Stmt} {st1 st2 : State} {t : ℕ} :
      st1.reg l < st1.reg r → Eval M thn st1 st2 t →
      Eval M (.ifLT l r thn els) st1 st2 (1 + t)
  | ifLT_false {l r : ℕ} {thn els : Stmt} {st1 st2 : State} {t : ℕ} :
      ¬ (st1.reg l < st1.reg r) → Eval M els st1 st2 t →
      Eval M (.ifLT l r thn els) st1 st2 (1 + t + 1)
  | whileLT_false {l r : ℕ} {body : Stmt} {st : State} :
      ¬ (st.reg l < st.reg r) → Eval M (.whileLT l r body) st st 2
  | whileLT_true {l r : ℕ} {body : Stmt} {st1 st2 st3 : State} {t1 t2 : ℕ} :
      st1.reg l < st1.reg r → Eval M body st1 st2 t1 →
      Eval M (.whileLT l r body) st2 st3 t2 →
      Eval M (.whileLT l r body) st1 st3 (1 + t1 + 1 + t2)
lemma eval_sound {M : ℕ} {s : Stmt} {st1 st2 : State} {t : ℕ}
    (h : Eval M s st1 st2 t) :
    ∀ (prog : List Instr) (base : ℕ), CodeAt prog base (compile base s) →
      (step prog M)^[t] ⟨base, st1.reg, st1.mem, false⟩ =
        ⟨base + s.len, st2.reg, st2.mem, false⟩ := by
  induction h with
  | nop st => intro prog base _; simp [Stmt.len]
  | const dst val st =>
      intro prog base hc
      have h0 := codeAt_get hc (i := 0) (by simp [compile])
      simp only [Nat.add_zero, compile, List.getElem_cons_zero] at h0
      simp [step, writeReg, h0, Stmt.len]
  | binop op dst l r st =>
      intro prog base hc
      have h0 := codeAt_get hc (i := 0) (by simp [compile])
      simp only [Nat.add_zero, compile, List.getElem_cons_zero] at h0
      simp [step, writeReg, h0, Stmt.len]
  | load dst addr st =>
      intro prog base hc
      have h0 := codeAt_get hc (i := 0) (by simp [compile])
      simp only [Nat.add_zero, compile, List.getElem_cons_zero] at h0
      simp [step, writeReg, h0, Stmt.len]
  | store addr src st =>
      intro prog base hc
      have h0 := codeAt_get hc (i := 0) (by simp [compile])
      simp only [Nat.add_zero, compile, List.getElem_cons_zero] at h0
      simp [step, h0, Stmt.len]
  | @seq a b st1 st2 st3 t1 t2 _ _ iha ihb =>
      intro prog base hc
      have hca : CodeAt prog base (compile base a) := codeAt_append_left hc
      have hcb : CodeAt prog (base + a.len) (compile (base + a.len) b) := by
        simpa [compile_length] using codeAt_append_right hc
      rw [Nat.add_comm t1 t2, Function.iterate_add_apply, iha prog base hca,
        ihb prog (base + a.len) hcb, Stmt.len, Nat.add_assoc]
  | @ifLT_true l r thn els st1 st2 t hlt _ iht =>
      intro prog base hc
      have hjump : prog[base]? = some (.jumpLT l r (base + 2 + els.len)) := by
        have h0 := codeAt_get hc (i := 0) (by simp [compile])
        simpa [compile] using h0
      have hct : CodeAt prog (base + 2 + els.len) (compile (base + 2 + els.len) thn) := by
        have h1 : CodeAt prog base (([.jumpLT l r (base + 2 + els.len)] ++
            compile (base + 1) els ++ [.jump (base + 2 + els.len + thn.len)]) ++
            compile (base + 2 + els.len) thn) := by
          simpa [compile, List.append_assoc] using hc
        have h2 := codeAt_append_right h1
        have hlen : ([Instr.jumpLT l r (base + 2 + els.len)] ++
            compile (base + 1) els ++ [Instr.jump (base + 2 + els.len + thn.len)]).length =
            2 + els.len := by
          simp [compile_length]; omega
        rw [hlen, ← Nat.add_assoc] at h2
        exact h2
      have hstep : step prog M ⟨base, st1.reg, st1.mem, false⟩ =
          ⟨base + 2 + els.len, st1.reg, st1.mem, false⟩ := by simp [step, hjump, hlt]
      rw [Nat.add_comm 1 t, Function.iterate_add_apply, Function.iterate_one, hstep,
        iht prog (base + 2 + els.len) hct]
      simp [Stmt.len, Nat.add_assoc]
  | @ifLT_false l r thn els st1 st2 t hge _ ihe =>
      intro prog base hc
      have hjump : prog[base]? = some (.jumpLT l r (base + 2 + els.len)) := by
        have h0 := codeAt_get hc (i := 0) (by simp [compile])
        simpa [compile] using h0
      have hce : CodeAt prog (base + 1) (compile (base + 1) els) := by
        have h1 : CodeAt prog base ([.jumpLT l r (base + 2 + els.len)] ++
            (compile (base + 1) els ++ ([.jump (base + 2 + els.len + thn.len)] ++
            compile (base + 2 + els.len) thn))) := by
          simpa [compile, List.append_assoc] using hc
        have h2 := codeAt_append_right h1
        simp only [List.length_singleton] at h2
        exact codeAt_append_left h2
      have hjend : prog[base + 1 + els.len]? = some (.jump (base + 2 + els.len + thn.len)) := by
        have h1 : CodeAt prog base (([.jumpLT l r (base + 2 + els.len)] ++
            compile (base + 1) els) ++ ([.jump (base + 2 + els.len + thn.len)] ++
            compile (base + 2 + els.len) thn)) := by
          simpa [compile, List.append_assoc] using hc
        have h2 := codeAt_append_right h1
        have hlen : ([Instr.jumpLT l r (base + 2 + els.len)] ++ compile (base + 1) els).length =
            1 + els.len := by simp [compile_length]; omega
        rw [hlen, ← Nat.add_assoc] at h2
        have h0 := codeAt_get h2 (i := 0) (by simp)
        simpa using h0
      have hstep1 : step prog M ⟨base, st1.reg, st1.mem, false⟩ =
          ⟨base + 1, st1.reg, st1.mem, false⟩ := by simp [step, hjump, hge]
      have hstep2 : step prog M ⟨base + 1 + els.len, st2.reg, st2.mem, false⟩ =
          ⟨base + 2 + els.len + thn.len, st2.reg, st2.mem, false⟩ := by simp [step, hjend]
      calc (step prog M)^[1 + t + 1] ⟨base, st1.reg, st1.mem, false⟩
          = step prog M ((step prog M)^[t] (step prog M ⟨base, st1.reg, st1.mem, false⟩)) := by
              rw [Function.iterate_succ_apply', Nat.add_comm 1 t, Function.iterate_add_apply,
                Function.iterate_one]
        _ = step prog M ((step prog M)^[t] ⟨base + 1, st1.reg, st1.mem, false⟩) := by rw [hstep1]
        _ = step prog M ⟨base + 1 + els.len, st2.reg, st2.mem, false⟩ := by rw [ihe prog _ hce]
        _ = ⟨base + 2 + els.len + thn.len, st2.reg, st2.mem, false⟩ := hstep2
        _ = ⟨base + (2 + els.len + thn.len), st2.reg, st2.mem, false⟩ := by simp [Nat.add_assoc]
  | @whileLT_false l r body st hge =>
      intro prog base hc
      have h0 := codeAt_get hc (i := 0) (by simp [compile])
      have h1 := codeAt_get hc (i := 1) (by simp [compile])
      simp only [Nat.add_zero, compile, List.cons_append, List.getElem_cons_zero] at h0
      simp only [compile, List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero] at h1
      have hs1 : step prog M ⟨base, st.reg, st.mem, false⟩ =
          ⟨base + 1, st.reg, st.mem, false⟩ := by simp [step, h0, hge]
      have hs2 : step prog M ⟨base + 1, st.reg, st.mem, false⟩ =
          ⟨base + (3 + body.len), st.reg, st.mem, false⟩ := by simp [step, h1, Nat.add_assoc]
      change step prog M (step prog M ⟨base, st.reg, st.mem, false⟩) = _
      rw [hs1, hs2]; rfl
  | @whileLT_true l r body st1 st2 st3 t1 t2 hlt _ _ ihb ihw =>
      intro prog base hc
      have h0 := codeAt_get hc (i := 0) (by simp [compile])
      simp only [Nat.add_zero, compile, List.cons_append, List.getElem_cons_zero] at h0
      have hcb : CodeAt prog (base + 2) (compile (base + 2) body) := by
        have h1 : CodeAt prog base ([.jumpLT l r (base + 2), .jump (base + 3 + body.len)] ++
            (compile (base + 2) body ++ [.jump base])) := by
          simpa [compile, List.append_assoc] using hc
        exact codeAt_append_left (by simpa using codeAt_append_right h1)
      have hjback : prog[base + 2 + body.len]? = some (.jump base) := by
        have h1 : CodeAt prog base (([.jumpLT l r (base + 2), .jump (base + 3 + body.len)] ++
            compile (base + 2) body) ++ [.jump base]) := by
          simpa [compile, List.append_assoc] using hc
        have h2 := codeAt_append_right h1
        have hlen : ([Instr.jumpLT l r (base + 2), Instr.jump (base + 3 + body.len)] ++
            compile (base + 2) body).length = 2 + body.len := by simp [compile_length]; omega
        rw [hlen, ← Nat.add_assoc] at h2
        have hb := codeAt_get h2 (i := 0) (by simp)
        simpa using hb
      have hstep1 : step prog M ⟨base, st1.reg, st1.mem, false⟩ =
          ⟨base + 2, st1.reg, st1.mem, false⟩ := by simp [step, h0, hlt]
      have hstep2 : step prog M ⟨base + 2 + body.len, st2.reg, st2.mem, false⟩ =
          ⟨base, st2.reg, st2.mem, false⟩ := by simp [step, hjback]
      calc (step prog M)^[1 + t1 + 1 + t2] ⟨base, st1.reg, st1.mem, false⟩
          = (step prog M)^[t2] (step prog M ((step prog M)^[t1]
              (step prog M ⟨base, st1.reg, st1.mem, false⟩))) := by
              rw [Nat.add_comm (1 + t1 + 1) t2, Function.iterate_add_apply,
                Function.iterate_succ_apply', Nat.add_comm 1 t1, Function.iterate_add_apply,
                Function.iterate_one]
        _ = (step prog M)^[t2] (step prog M ((step prog M)^[t1] ⟨base + 2, st1.reg, st1.mem, false⟩)) := by
              rw [hstep1]
        _ = (step prog M)^[t2] (step prog M ⟨base + 2 + body.len, st2.reg, st2.mem, false⟩) := by
              rw [ihb prog _ hcb]
        _ = (step prog M)^[t2] ⟨base, st2.reg, st2.mem, false⟩ := by rw [hstep2]
        _ = ⟨base + (3 + body.len), st3.reg, st3.mem, false⟩ := ihw prog base hc
theorem eval_program_halt {M : ℕ} {s : Stmt} {st0 st1 : State} {t : ℕ}
    (h : Eval M s st0 st1 t) :
    let prog := compile 0 s ++ [.halt]
    (step prog M)^[t + 1] ⟨0, st0.reg, st0.mem, false⟩ =
      ⟨s.len, st1.reg, st1.mem, true⟩ := by
  intro prog
  have hc : CodeAt prog 0 (compile 0 s) := codeAt_self _ _
  have hrun := eval_sound h prog 0 hc
  simp only [Nat.zero_add] at hrun
  have hhalt : prog[s.len]? = some .halt := by
    have hlen : (compile 0 s).length = s.len := compile_length 0 s
    rw [show prog = compile 0 s ++ [.halt] from rfl]
    rw [List.getElem?_append_right (by omega)]
    simp [hlen]
  rw [Function.iterate_succ_apply', hrun]
  simp [step, hhalt]
def stmts : List Stmt → Stmt
  | [] => .nop
  | [s] => s
  | s :: rest => .seq s (stmts rest)
def sConst (dst val : ℕ) : Stmt := .instr (.const dst val)
def sAdd (dst l r : ℕ) : Stmt := .instr (.calc .add dst l r)
def sSub (dst l r : ℕ) : Stmt := .instr (.calc .sub dst l r)
def sMul (dst l r : ℕ) : Stmt := .instr (.calc .mul dst l r)
def sDiv (dst l r : ℕ) : Stmt := .instr (.calc .div dst l r)
def sRem (dst l r : ℕ) : Stmt := .instr (.calc .rem dst l r)
def sLoad (dst addr : ℕ) : Stmt := .instr (.load dst addr)
def sStore (addr src : ℕ) : Stmt := .instr (.store addr src)
def ifLE (l r : ℕ) (thn els : Stmt) : Stmt := .ifLT r l els thn
def whileInc (idx stop rOne : ℕ) (body : Stmt) : Stmt :=
  .whileLT idx stop (.seq body (sAdd idx idx rOne))
lemma eval_whileInc {M idx stop rOne : ℕ} {body : Stmt}
    (Inv : ℕ → State → Prop) (bound : ℕ → ℕ)
    (hidx_ne_stop : idx ≠ stop) (hidx_ne_one : idx ≠ rOne)
    (hi_le : ∀ {i st}, Inv i st → st.reg idx = i → st.reg rOne = 1 →
      i < st.reg stop → st.reg stop < M →
      ∃ st' t, Eval M body st st' t ∧ t ≤ bound i ∧
        st'.reg idx = i ∧ st'.reg stop = st.reg stop ∧ st'.reg rOne = 1 ∧
        Inv (i + 1) { st' with reg := update st'.reg idx (i + 1) }) :
    ∀ {lo hi : ℕ} {st : State},
      lo ≤ hi → hi < M → st.reg idx = lo → st.reg stop = hi → st.reg rOne = 1 →
      Inv lo st →
      ∃ st' t, Eval M (whileInc idx stop rOne body) st st' t ∧
        t ≤ 2 + ∑ i ∈ Finset.Ico lo hi, (bound i + 3) ∧
        st'.reg idx = hi ∧ st'.reg stop = hi ∧ st'.reg rOne = 1 ∧ Inv hi st' := by
  intro lo hi
  suffices ∀ d (lo : ℕ) (st : State),
      lo + d = hi → hi < M → st.reg idx = lo → st.reg stop = hi → st.reg rOne = 1 →
      Inv lo st →
      ∃ st' t, Eval M (whileInc idx stop rOne body) st st' t ∧
        t ≤ 2 + ∑ i ∈ Finset.Ico lo hi, (bound i + 3) ∧
        st'.reg idx = hi ∧ st'.reg stop = hi ∧ st'.reg rOne = 1 ∧ Inv hi st' by
    intro st hle hhi hidx hstop hone hinv
    exact this (hi - lo) lo st (by omega) hhi hidx hstop hone hinv
  intro d
  induction d with
  | zero =>
      intro lo st heq hhi hidx hstop hone hinv
      subst heq
      refine ⟨st, 2, Eval.whileLT_false (by rw [hidx, hstop]; omega), by simp,
        hidx, hstop, hone, hinv⟩
  | succ d ih =>
      intro lo st heq hhi hidx hstop hone hinv
      have hlt : lo < st.reg stop := by rw [hstop]; omega
      obtain ⟨st1, t1, hb, ht1, hidx1, hstop1, hone1, hinv1⟩ :=
        hi_le hinv hidx hone hlt (by rw [hstop]; exact hhi)
      have hmod : (lo + 1) % M = lo + 1 := Nat.mod_eq_of_lt (by omega)
      have hinc : Eval M (sAdd idx idx rOne) st1
          { st1 with reg := update st1.reg idx (lo + 1) } 1 := by
        have h := Eval.binop (M := M) .add idx idx rOne st1
        simp only [wordOp, hidx1, hone1, hmod] at h
        exact h
      set st2 : State := { st1 with reg := update st1.reg idx (lo + 1) }
      have hidx2 : st2.reg idx = lo + 1 := by simp [st2]
      have hstop2 : st2.reg stop = hi := by
        simp [st2, update_of_ne (Ne.symm hidx_ne_stop), hstop1, hstop]
      have hone2 : st2.reg rOne = 1 := by
        simp [st2, update_of_ne (Ne.symm hidx_ne_one), hone1]
      obtain ⟨st3, t2, hw, ht2, hidx3, hstop3, hone3, hinv3⟩ :=
        ih (lo + 1) st2 (by omega) hhi hidx2 hstop2 hone2 hinv1
      have hsum : ∑ i ∈ Finset.Ico lo hi, (bound i + 3) =
          (bound lo + 3) + ∑ i ∈ Finset.Ico (lo + 1) hi, (bound i + 3) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      refine ⟨st3, 1 + (t1 + 1) + 1 + t2,
        Eval.whileLT_true (by rw [hidx, hstop]; omega) (Eval.seq hb hinc) hw, ?_,
        hidx3, hstop3, hone3, hinv3⟩
      omega
abbrev R_OUT : ℕ := 0
abbrev RZ : ℕ := 1
abbrev RO : ℕ := 2
abbrev RTW : ℕ := 3
abbrev RTH : ℕ := 4
abbrev R_B : ℕ := 5
abbrev R_N : ℕ := 6
abbrev R_N2 : ℕ := 7
abbrev R_LOGN : ℕ := 8
abbrev R_CAP : ℕ := 9
abbrev RTB : ℕ := 10
abbrev R_INV_BASE : ℕ := 11
abbrev R_PT_BASE : ℕ := 12
abbrev R_RT_BASE : ℕ := 13
abbrev R_DESC_BASE : ℕ := 14
abbrev R_MERGE_BASE : ℕ := 15
abbrev R_OUT_BASE : ℕ := 16
abbrev EXS : ℕ := 100
inductive Expr where
  | lit (v : ℕ)
  | reg (r : ℕ)
  | op (o : WordOp) (l r : Expr)
  | mem (addr : Expr)
def eC (v : ℕ) : Expr := .lit v
def eR (r : ℕ) : Expr := .reg r
def eA (l r : Expr) : Expr := .op .add l r
def eS (l r : Expr) : Expr := .op .sub l r
def eM (l r : Expr) : Expr := .op .mul l r
def eD (l r : Expr) : Expr := .op .div l r
def eQ (l r : Expr) : Expr := .op .rem l r
def eX (a : Expr) : Expr := .mem a
def Expr.eval (st : State) : Expr → ℕ
  | .lit v => v
  | .reg r => st.reg r
  | .op .add l r => l.eval st + r.eval st
  | .op .sub l r => l.eval st - r.eval st
  | .op .mul l r => l.eval st * r.eval st
  | .op .div l r => l.eval st / r.eval st
  | .op .rem l r => l.eval st % r.eval st
  | .mem a => st.mem (a.eval st)
def Expr.safe (M : ℕ) (st : State) : Expr → Prop
  | .lit v => v < M
  | .reg r => st.reg r < M
  | .op .add l r => l.safe M st ∧ r.safe M st ∧ l.eval st + r.eval st < M
  | .op .sub l r => l.safe M st ∧ r.safe M st ∧ r.eval st ≤ l.eval st ∧ l.eval st < M
  | .op .mul l r => l.safe M st ∧ r.safe M st ∧ l.eval st * r.eval st < M
  | .op .div l r => l.safe M st ∧ r.safe M st
  | .op .rem l r => l.safe M st ∧ r.safe M st
  | .mem a => a.safe M st
def Expr.usesLt (bound : ℕ) : Expr → Bool
  | .lit _ => true
  | .reg r => decide (r < bound)
  | .op _ l r => l.usesLt bound && r.usesLt bound
  | .mem a => a.usesLt bound
def Expr.cost : Expr → ℕ
  | .lit _ => 1
  | .reg _ => 1
  | .op _ l r => l.cost + r.cost + 1
  | .mem a => a.cost + 1
def compileExpr (dst : ℕ) : Expr → Stmt
  | .lit v => sConst dst v
  | .reg r => sAdd dst r RZ
  | .op o l r => stmts [compileExpr dst l, compileExpr (dst + 1) r, .instr (.calc o dst dst (dst + 1))]
  | .mem a => stmts [compileExpr dst a, sLoad dst dst]
lemma Expr.usesLt_mono {e : Expr} {b1 b2 : ℕ} (h : b1 ≤ b2) (hu : e.usesLt b1 = true) :
    e.usesLt b2 = true := by
  induction e with
  | lit _ => rfl
  | reg r => simp only [usesLt, decide_eq_true_eq] at hu ⊢; omega
  | op _ l r ihl ihr =>
      simp only [usesLt, Bool.and_eq_true] at hu ⊢
      exact ⟨ihl hu.1, ihr hu.2⟩
  | mem a iha => exact iha hu
lemma Expr.eval_congr {e : Expr} {s1 s2 : State} {b : ℕ}
    (hu : e.usesLt b = true) (hreg : ∀ r < b, s1.reg r = s2.reg r) (hmem : s1.mem = s2.mem) :
    e.eval s1 = e.eval s2 := by
  induction e with
  | lit _ => rfl
  | reg r =>
      simp only [usesLt, decide_eq_true_eq] at hu
      exact hreg r hu
  | op o l r ihl ihr =>
      simp only [usesLt, Bool.and_eq_true] at hu
      cases o <;> simp only [Expr.eval, ihl hu.1, ihr hu.2]
  | mem a iha =>
      simp only [Expr.eval, iha hu, hmem]
lemma Expr.safe_congr {M : ℕ} {e : Expr} {s1 s2 : State} {b : ℕ}
    (hu : e.usesLt b = true) (hreg : ∀ r < b, s1.reg r = s2.reg r) (hmem : s1.mem = s2.mem)
    (hs : e.safe M s1) : e.safe M s2 := by
  induction e with
  | lit _ => exact hs
  | reg r =>
      simp only [usesLt, decide_eq_true_eq] at hu
      simp only [Expr.safe] at hs ⊢
      rwa [← hreg r hu]
  | op o l r ihl ihr =>
      simp only [usesLt, Bool.and_eq_true] at hu
      have hel := Expr.eval_congr hu.1 hreg hmem
      have her := Expr.eval_congr hu.2 hreg hmem
      cases o with
      | add => exact ⟨ihl hu.1 hs.1, ihr hu.2 hs.2.1, by rw [← hel, ← her]; exact hs.2.2⟩
      | sub => exact ⟨ihl hu.1 hs.1, ihr hu.2 hs.2.1, by rw [← hel, ← her]; exact hs.2.2.1, by rw [← hel]; exact hs.2.2.2⟩
      | mul => exact ⟨ihl hu.1 hs.1, ihr hu.2 hs.2.1, by rw [← hel, ← her]; exact hs.2.2⟩
      | div => exact ⟨ihl hu.1 hs.1, ihr hu.2 hs.2⟩
      | rem => exact ⟨ihl hu.1 hs.1, ihr hu.2 hs.2⟩
  | mem a iha => exact iha hu hs
lemma eval_compileExpr {M : ℕ} :
    ∀ {e : Expr} {dst : ℕ} {st : State},
      RZ < dst → e.usesLt dst = true → st.reg RZ = 0 → e.safe M st →
      ∃ st', Eval M (compileExpr dst e) st st' e.cost ∧
        st'.mem = st.mem ∧
        st'.reg dst = e.eval st ∧
        (∀ r < dst, st'.reg r = st.reg r) := by
  intro e
  induction e with
  | lit v =>
      intro dst st _ _ _ hs
      refine ⟨{ st with reg := update st.reg dst (v % M) },
        Eval.const dst v st, rfl, ?_, fun r hr => by simp [update_of_ne (show r ≠ dst by omega)]⟩
      simp only [update_self, Expr.eval]
      exact Nat.mod_eq_of_lt hs
  | reg r0 =>
      intro dst st _ _ hz hs
      refine ⟨{ st with reg := update st.reg dst (wordOp M .add (st.reg r0) (st.reg RZ)) },
        Eval.binop .add dst r0 RZ st, rfl, ?_,
        fun r hr => by simp [update_of_ne (show r ≠ dst by omega)]⟩
      simp only [update_self, wordOp, hz, Nat.add_zero, Expr.eval]
      exact Nat.mod_eq_of_lt hs
  | op o l r ihl ihr =>
      intro dst st hzd hu hz hs
      simp only [Expr.usesLt, Bool.and_eq_true] at hu
      have hsl : l.safe M st := by cases o <;> exact hs.1
      have hsr : r.safe M st := by
        cases o with
        | add => exact hs.2.1
        | sub => exact hs.2.1
        | mul => exact hs.2.1
        | div => exact hs.2
        | rem => exact hs.2
      obtain ⟨s1, h1, hm1, hd1, hr1⟩ := ihl hzd hu.1 hz hsl
      have hsr1 : r.safe M s1 := Expr.safe_congr hu.2 (fun q hq => (hr1 q hq).symm) hm1.symm hsr
      have her1 : r.eval s1 = r.eval st := Expr.eval_congr hu.2 (fun q hq => hr1 q hq) hm1
      obtain ⟨s2, h2, hm2, hd2, hr2⟩ :=
        ihr (dst := dst + 1) (by omega) (Expr.usesLt_mono (by omega) hu.2) (by rw [hr1 RZ hzd, hz]) hsr1
      have h3 := Eval.binop (M := M) o dst dst (dst + 1) s2
      set s3 : State := { s2 with reg := update s2.reg dst (wordOp M o (s2.reg dst) (s2.reg (dst + 1))) }
      have hs2_dst : s2.reg dst = l.eval st := by rw [hr2 dst (by omega), hd1]
      have hs2_d1 : s2.reg (dst + 1) = r.eval st := by rw [hd2, her1]
      have hs3_dst : s3.reg dst = (Expr.op o l r).eval st := by
        cases o with
        | add =>
            simp only [s3, update_self, hs2_dst, hs2_d1, wordOp, Expr.eval]
            exact Nat.mod_eq_of_lt hs.2.2
        | sub =>
            simp only [s3, update_self, hs2_dst, hs2_d1, wordOp, Expr.eval]
            have hle := hs.2.2.1
            have hlt := hs.2.2.2
            have hsub : l.eval st + M - r.eval st = (l.eval st - r.eval st) + M := by omega
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        | mul =>
            simp only [s3, update_self, hs2_dst, hs2_d1, wordOp, Expr.eval]
            exact Nat.mod_eq_of_lt hs.2.2
        | div => simp only [s3, update_self, hs2_dst, hs2_d1, wordOp, Expr.eval]
        | rem => simp only [s3, update_self, hs2_dst, hs2_d1, wordOp, Expr.eval]
      have hcost : l.cost + (r.cost + 1) = (Expr.op o l r).cost := by simp [Expr.cost]; omega
      refine ⟨s3, by rw [← hcost]; exact Eval.seq h1 (Eval.seq h2 h3),
        by simp [s3, hm2, hm1], hs3_dst, fun q hq => by
          simp only [s3, update_of_ne (show q ≠ dst by omega)]
          rw [hr2 q (by omega), hr1 q hq]⟩
  | mem a iha =>
      intro dst st hzd hu hz hs
      obtain ⟨s1, h1, hm1, hd1, hr1⟩ := iha hzd hu hz hs
      have h2 := Eval.load (M := M) dst dst s1
      set s2 : State := { s1 with reg := update s1.reg dst (s1.mem (s1.reg dst)) }
      refine ⟨s2, Eval.seq h1 h2, by simp [s2, hm1],
        by simp [s2, hd1, hm1, Expr.eval],
        fun q hq => by simp [s2, update_of_ne (show q ≠ dst by omega), hr1 q hq]⟩
def hSet (dst : ℕ) (e : Expr) : Stmt :=
  stmts [compileExpr EXS e, sAdd dst EXS RZ]
lemma eval_hSet {M dst : ℕ} {e : Expr} {st : State}
    (_hdst : dst < 100) (hu : e.usesLt 100 = true)
    (hz : st.reg RZ = 0) (hs : e.safe M st) (hvalM : e.eval st < M) :
    ∃ st', Eval M (hSet dst e) st st' (e.cost + 1) ∧
      st'.mem = st.mem ∧
      st'.reg dst = e.eval st ∧
      (∀ r < 100, r ≠ dst → st'.reg r = st.reg r) := by
  obtain ⟨s1, h1, hm1, hd1, hr1⟩ := eval_compileExpr (by decide) hu hz hs
  have h2 := Eval.binop (M := M) .add dst EXS RZ s1
  set s2 : State := { s1 with reg := update s1.reg dst (wordOp M .add (s1.reg EXS) (s1.reg RZ)) }
  have hz1 : s1.reg RZ = 0 := by rw [hr1 RZ (by decide), hz]
  refine ⟨s2, Eval.seq h1 h2, by simp [s2, hm1], ?_, fun r hr hne => by
    simp [s2, update_of_ne hne, hr1 r hr]⟩
  simp only [s2, update_self, wordOp, hd1, hz1, Nat.add_zero]
  exact Nat.mod_eq_of_lt hvalM
def hStore (addr val : Expr) : Stmt :=
  stmts [compileExpr EXS addr, compileExpr (EXS + 1) val,
    sStore EXS (EXS + 1)]
lemma eval_hStore {M : ℕ} {addr val : Expr} {st : State}
    (hua : addr.usesLt 100 = true) (huv : val.usesLt 100 = true)
    (hz : st.reg RZ = 0) (hsa : addr.safe M st) (hsv : val.safe M st) :
    ∃ st', Eval M (hStore addr val) st st' (addr.cost + val.cost + 1) ∧
      st'.mem = update st.mem (addr.eval st) (val.eval st) ∧
      (∀ r < 100, st'.reg r = st.reg r) := by
  obtain ⟨s1, h1, hm1, hd1, hr1⟩ := eval_compileExpr (by decide) hua hz hsa
  have hsv1 : val.safe M s1 := Expr.safe_congr huv (fun q hq => (hr1 q hq).symm) hm1.symm hsv
  have hev1 : val.eval s1 = val.eval st := Expr.eval_congr huv (fun q hq => hr1 q hq) hm1
  obtain ⟨s2, h2, hm2, hd2, hr2⟩ :=
    eval_compileExpr (dst := EXS + 1) (by decide) (Expr.usesLt_mono (by decide) huv) (by rw [hr1 RZ (by decide), hz]) hsv1
  have h3 := Eval.store (M := M) EXS (EXS + 1) s2
  have hs2_a : s2.reg EXS = addr.eval st := by rw [hr2 EXS (by omega), hd1]
  have hs2_v : s2.reg (EXS + 1) = val.eval st := by rw [hd2, hev1]
  refine ⟨{ s2 with mem := update s2.mem (s2.reg EXS) (s2.reg (EXS + 1)) },
    by rw [Nat.add_assoc]; exact Eval.seq h1 (Eval.seq h2 h3),
    by simp [hs2_a, hs2_v, hm2, hm1],
    fun r hr => by
      have hr101 : r < EXS + 1 := by dsimp only [EXS]; omega
      simp [hr2 r hr101, hr1 r hr]⟩
def hIfLT (l r : Expr) (thn els : Stmt) : Stmt :=
  stmts [compileExpr EXS l, compileExpr (EXS + 1) r,
    .ifLT EXS (EXS + 1) thn els]
lemma eval_hIfLT {M : ℕ} {l r : Expr} {thn els : Stmt} {st : State} {P : State → Prop} {bt be : ℕ}
    (hul : l.usesLt 100 = true) (hur : r.usesLt 100 = true)
    (hz : st.reg RZ = 0) (hsl : l.safe M st) (hsr : r.safe M st)
    (hthn : l.eval st < r.eval st → ∀ s : State, s.mem = st.mem → (∀ q < 100, s.reg q = st.reg q) →
      ∃ s' t', Eval M thn s s' t' ∧ t' ≤ bt ∧ P s')
    (hels : ¬ (l.eval st < r.eval st) → ∀ s : State, s.mem = st.mem → (∀ q < 100, s.reg q = st.reg q) →
      ∃ s' t', Eval M els s s' t' ∧ t' ≤ be ∧ P s') :
    ∃ s' t', Eval M (hIfLT l r thn els) st s' t' ∧
      t' ≤ l.cost + r.cost + max bt be + 2 ∧ P s' := by
  obtain ⟨s1, h1, hm1, hd1, hr1⟩ := eval_compileExpr (by decide) hul hz hsl
  have hsr1 : r.safe M s1 := Expr.safe_congr hur (fun q hq => (hr1 q hq).symm) hm1.symm hsr
  have her1 : r.eval s1 = r.eval st := Expr.eval_congr hur (fun q hq => hr1 q hq) hm1
  obtain ⟨s2, h2, hm2, hd2, hr2⟩ :=
    eval_compileExpr (dst := EXS + 1) (by decide) (Expr.usesLt_mono (by decide) hur) (by rw [hr1 RZ (by decide), hz]) hsr1
  have hs2_l : s2.reg EXS = l.eval st := by rw [hr2 EXS (by omega), hd1]
  have hs2_r : s2.reg (EXS + 1) = r.eval st := by rw [hd2, her1]
  have hs2_m : s2.mem = st.mem := by rw [hm2, hm1]
  have hs2_reg : ∀ q < 100, s2.reg q = st.reg q := fun q hq => by
    have hq101 : q < EXS + 1 := by dsimp only [EXS]; omega
    rw [hr2 q hq101, hr1 q hq]
  by_cases hlt : l.eval st < r.eval st
  · obtain ⟨s3, t3, h3, ht3, hp⟩ := hthn hlt s2 hs2_m hs2_reg
    refine ⟨s3, l.cost + (r.cost + (1 + t3)),
      Eval.seq h1 (Eval.seq h2 (Eval.ifLT_true (by rw [hs2_l, hs2_r]; exact hlt) h3)),
      by omega, hp⟩
  · obtain ⟨s3, t3, h3, ht3, hp⟩ := hels hlt s2 hs2_m hs2_reg
    refine ⟨s3, l.cost + (r.cost + (1 + t3 + 1)),
      Eval.seq h1 (Eval.seq h2 (Eval.ifLT_false (by rw [hs2_l, hs2_r]; exact hlt) h3)),
      by omega, hp⟩
def oL (B : ℕ) (mem : ℕ → ℕ) (base len : ℕ) : ℕ :=
  ∑ i ∈ Finset.range len, mem (base + i) * B ^ i
def VL (B : ℕ) (mem : ℕ → ℕ) (base len : ℕ) : Prop :=
  ∀ i < len, mem (base + i) < B
lemma ofLimbs_zero (B : ℕ) (mem : ℕ → ℕ) (base : ℕ) : oL B mem base 0 = 0 := by
  simp [oL]
lemma ofLimbs_one (B : ℕ) (mem : ℕ → ℕ) (base : ℕ) : oL B mem base 1 = mem base := by
  simp [oL]
lemma oLS (B : ℕ) (mem : ℕ → ℕ) (base len : ℕ) :
    oL B mem base (len + 1) = oL B mem base len + mem (base + len) * B ^ len := by
  simp [oL, Finset.sum_range_succ]
lemma ofLimbs_add (B : ℕ) (mem : ℕ → ℕ) (base l1 l2 : ℕ) :
    oL B mem base (l1 + l2) =
      oL B mem base l1 + oL B mem (base + l1) l2 * B ^ l1 := by
  unfold oL
  rw [Finset.sum_range_add, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_assoc, mul_assoc, ← pow_add, Nat.add_comm i l1]
lemma oLCS {B : ℕ} {m1 m2 : ℕ → ℕ} {b1 b2 len : ℕ}
    (h : ∀ i < len, m1 (b1 + i) = m2 (b2 + i)) :
    oL B m1 b1 len = oL B m2 b2 len := by
  unfold oL
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]
lemma oLC {B : ℕ} {m1 m2 : ℕ → ℕ} {base len : ℕ}
    (h : ∀ i < len, m1 (base + i) = m2 (base + i)) :
    oL B m1 base len = oL B m2 base len :=
  oLCS h
lemma oLL {B : ℕ} {mem : ℕ → ℕ} {base len : ℕ} (hB : 1 ≤ B)
    (hv : VL B mem base len) :
    oL B mem base len < B ^ len := by
  induction len with
  | zero => simp [oL]
  | succ k ih =>
      rw [oLS, pow_succ]
      have h1 : oL B mem base k < B ^ k := ih (fun i hi => hv i (by omega))
      have h2 : mem (base + k) ≤ B - 1 := by have := hv k (by omega); omega
      have h3 : mem (base + k) * B ^ k ≤ (B - 1) * B ^ k := Nat.mul_le_mul_right _ h2
      have h4 : (B - 1) * B ^ k + B ^ k = B ^ k * B := by
        have h1 : (B - 1) * B ^ k + 1 * B ^ k = (B - 1 + 1) * B ^ k := (Nat.add_mul _ _ _).symm
        rw [one_mul, Nat.sub_add_cancel hB] at h1
        rw [h1, mul_comm]
      omega
lemma ofLimbs_ge_of_top_pos {B : ℕ} {mem : ℕ → ℕ} {base k : ℕ} (hk : 0 < k)
    (htop : 0 < mem (base + (k - 1))) :
    B ^ (k - 1) ≤ oL B mem base k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [oLS]
  rw [Nat.succ_sub_one] at htop ⊢
  have : 1 * B ^ m ≤ mem (base + m) * B ^ m := Nat.mul_le_mul_right _ htop
  omega
lemma oLZT {B : ℕ} {mem : ℕ → ℕ} {base l1 l2 : ℕ} (hle : l1 ≤ l2)
    (hz : ∀ i, l1 ≤ i → i < l2 → mem (base + i) = 0) :
    oL B mem base l2 = oL B mem base l1 := by
  have heq : l2 = l1 + (l2 - l1) := by omega
  rw [heq, ofLimbs_add]
  have h0 : oL B mem (base + l1) (l2 - l1) = 0 := by
    unfold oL
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [Nat.add_assoc, hz (l1 + i) (by omega) (by omega), zero_mul]
  rw [h0, zero_mul, Nat.add_zero]
lemma toom3_interp_exact (a0 a1 a2 b0 b1 b2 : ℕ) :
    let c0 := a0 * b0
    let c1 := a0 * b1 + a1 * b0
    let c2 := a0 * b2 + a1 * b1 + a2 * b0
    let c3 := a1 * b2 + a2 * b1
    let c4 := a2 * b2
    let r0 := a0 * b0
    let r1 := (a0 + a1 + a2) * (b0 + b1 + b2)
    let r2 := (a0 + 2 * a1 + 4 * a2) * (b0 + 2 * b1 + 4 * b2)
    let r3 := (a0 + 3 * a1 + 9 * a2) * (b0 + 3 * b1 + 9 * b2)
    let r4 := a2 * b2
    r0 = c0 ∧ r4 = c4 ∧
    r1 = c0 + c1 + c2 + c3 + c4 ∧
    r2 = c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 ∧
    r3 = c0 + 3 * c1 + 9 * c2 + 27 * c3 + 81 * c4 ∧
    let s1 := r1 - r0 - r4
    let s2 := r2 - r0 - 16 * r4
    let s3 := r3 - r0 - 81 * r4
    let t1 := s1
    let t2 := s2 / 2
    let t3 := s3 / 3
    let d1 := t2 - t1
    let d2 := t3 - t2
    let e := d2 - d1
    (r0 + r4 ≤ r1) ∧ (r0 + 16 * r4 ≤ r2) ∧ (r0 + 81 * r4 ≤ r3) ∧
    (2 ∣ s2) ∧ (3 ∣ s3) ∧ (t1 ≤ t2) ∧ (t2 ≤ t3) ∧ (d1 ≤ d2) ∧ (2 ∣ e) ∧
    (3 * (e / 2) ≤ d1) ∧ ((d1 - 3 * (e / 2)) + e / 2 ≤ t1) ∧
    e / 2 = c3 ∧ d1 - 3 * (e / 2) = c2 ∧ t1 - (d1 - 3 * (e / 2)) - e / 2 = c1 := by
  dsimp only
  have hr1 : (a0 + a1 + a2) * (b0 + b1 + b2) =
      a0 * b0 + (a0 * b1 + a1 * b0) + (a0 * b2 + a1 * b1 + a2 * b0) +
      (a1 * b2 + a2 * b1) + a2 * b2 := by ring
  have hr2 : (a0 + 2 * a1 + 4 * a2) * (b0 + 2 * b1 + 4 * b2) =
      a0 * b0 + 2 * (a0 * b1 + a1 * b0) + 4 * (a0 * b2 + a1 * b1 + a2 * b0) +
      8 * (a1 * b2 + a2 * b1) + 16 * (a2 * b2) := by ring
  have hr3 : (a0 + 3 * a1 + 9 * a2) * (b0 + 3 * b1 + 9 * b2) =
      a0 * b0 + 3 * (a0 * b1 + a1 * b0) + 9 * (a0 * b2 + a1 * b1 + a2 * b0) +
      27 * (a1 * b2 + a2 * b1) + 81 * (a2 * b2) := by ring
  refine ⟨rfl, rfl, hr1, hr2, hr3, ?_⟩
  rw [hr1, hr2, hr3]
  set c0 := a0 * b0
  set c1 := a0 * b1 + a1 * b0
  set c2 := a0 * b2 + a1 * b1 + a2 * b0
  set c3 := a1 * b2 + a2 * b1
  set c4 := a2 * b2
  have hs1 : c0 + c1 + c2 + c3 + c4 - c0 - c4 = c1 + c2 + c3 := by omega
  have hs2 : c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 - c0 - 16 * c4 = 2 * (c1 + 2 * c2 + 4 * c3) := by omega
  have hs3 : c0 + 3 * c1 + 9 * c2 + 27 * c3 + 81 * c4 - c0 - 81 * c4 = 3 * (c1 + 3 * c2 + 9 * c3) := by omega
  rw [hs1, hs2, hs3, Nat.mul_div_cancel_left _ (by omega : 0 < 2),
    Nat.mul_div_cancel_left _ (by omega : 0 < 3)]
  refine ⟨by omega, by omega, by omega, ⟨_, rfl⟩, ⟨_, rfl⟩, by omega, by omega, by omega,
    ⟨c3, by omega⟩, by omega, by omega, by omega, by omega, by omega⟩
lemma toom3_recombine (B m a0 a1 a2 b0 b1 b2 : ℕ) :
    (a0 + a1 * B ^ m + a2 * B ^ (2 * m)) * (b0 + b1 * B ^ m + b2 * B ^ (2 * m)) =
      a0 * b0 + (a0 * b1 + a1 * b0) * B ^ m + (a0 * b2 + a1 * b1 + a2 * b0) * B ^ (2 * m) +
      (a1 * b2 + a2 * b1) * B ^ (3 * m) + (a2 * b2) * B ^ (4 * m) := by
  have h2 : B ^ (2 * m) = B ^ m * B ^ m := by rw [two_mul, pow_add]
  have h3 : B ^ (3 * m) = B ^ m * B ^ m * B ^ m := by rw [show 3 * m = m + m + m by omega, pow_add, pow_add]
  have h4 : B ^ (4 * m) = B ^ m * B ^ m * B ^ m * B ^ m := by
    rw [show 4 * m = m + m + m + m by omega, pow_add, pow_add, pow_add]
  rw [h2, h3, h4]; ring
lemma newton_base_k3 {B k D dtop : ℕ} (hk : 3 ≤ k) (hB : 2 ≤ B)
    (hdlo : dtop * B ^ (k - 3) ≤ D) (hdhi : D < (dtop + 1) * B ^ (k - 3))
    (hdtop_ge : B ^ 2 ≤ dtop) :
    let q0 := B ^ 4 / (dtop + 1)
    q0 * D ≤ B ^ (k + 1) ∧ B ^ (k + 1) < (q0 + 2) * D := by
  dsimp only
  set q0 := B ^ 4 / (dtop + 1)
  have hpow : B ^ (k + 1) = B ^ 4 * B ^ (k - 3) := by
    rw [← pow_add, show 4 + (k - 3) = k + 1 by omega]
  have hpos : 0 < dtop + 1 := by omega
  have hq_mul : q0 * (dtop + 1) ≤ B ^ 4 := Nat.div_mul_le_self _ _
  have hq_succ : B ^ 4 < (q0 + 1) * (dtop + 1) := by
    have := Nat.lt_div_mul_add hpos (a := B ^ 4)
    rw [add_mul, one_mul]; omega
  constructor
  · calc q0 * D ≤ q0 * ((dtop + 1) * B ^ (k - 3)) := Nat.mul_le_mul_left _ (le_of_lt hdhi)
      _ = (q0 * (dtop + 1)) * B ^ (k - 3) := by ring
      _ ≤ B ^ 4 * B ^ (k - 3) := Nat.mul_le_mul_right _ hq_mul
      _ = B ^ (k + 1) := hpow.symm
  · have hq_lt : q0 < B ^ 2 := by
      rw [Nat.div_lt_iff_lt_mul hpos]
      calc B ^ 4 = B ^ 2 * B ^ 2 := by rw [← pow_add]
        _ < B ^ 2 * (dtop + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    have hgt : B ^ 4 < (q0 + 2) * dtop := by
      have : (q0 + 2) * dtop = (q0 + 1) * (dtop + 1) + (dtop - (q0 + 1)) := by
        have h1 : q0 + 1 ≤ dtop := by omega
        zify [h1]; ring
      omega
    have hBpos : 0 < B ^ (k - 3) := Nat.pos_of_ne_zero (by positivity)
    calc B ^ (k + 1) = B ^ 4 * B ^ (k - 3) := hpow
      _ < ((q0 + 2) * dtop) * B ^ (k - 3) := Nat.mul_lt_mul_of_pos_right hgt hBpos
      _ = (q0 + 2) * (dtop * B ^ (k - 3)) := by ring
      _ ≤ (q0 + 2) * D := Nat.mul_le_mul_left _ hdlo
lemma newton_step_exact {B k s D R E : ℕ} (hB : 1 ≤ B) (hD_lt : D < B ^ k)
    (hinv : R * D + E = B ^ (k + s)) (hE_lt : E < D) :
    let δ := E * R / B ^ k
    let R_cand := R * B ^ s + δ
    let E_cand := E * B ^ s - δ * D
    δ * D ≤ E * B ^ s ∧
    R_cand * D + E_cand = B ^ (k + 2 * s) ∧
    E_cand < 2 * D := by
  dsimp only
  set δ := E * R / B ^ k
  have hBk_pos : 0 < B ^ k := Nat.pos_of_ne_zero (by positivity)
  have hδ_le : δ * B ^ k ≤ E * R := Nat.div_mul_le_self _ _
  have hδ_gt : E * R < (δ + 1) * B ^ k := by
    have := Nat.lt_div_mul_add hBk_pos (a := E * R)
    rw [add_mul, one_mul]; omega
  have h1 : δ * D ≤ E * B ^ s := by
    have hmul : (δ * D) * B ^ k ≤ (E * B ^ s) * B ^ k := by
      calc (δ * D) * B ^ k = (δ * B ^ k) * D := by ring
        _ ≤ (E * R) * D := Nat.mul_le_mul_right D hδ_le
        _ = E * (R * D) := by ring
        _ ≤ E * B ^ (k + s) := Nat.mul_le_mul_left E (by omega)
        _ = (E * B ^ s) * B ^ k := by rw [pow_add]; ring
    exact Nat.le_of_mul_le_mul_right hmul hBk_pos
  have h2 : (R * B ^ s + δ) * D + (E * B ^ s - δ * D) = B ^ (k + 2 * s) := by
    have hsub : δ * D + (E * B ^ s - δ * D) = E * B ^ s := Nat.add_sub_of_le h1
    calc (R * B ^ s + δ) * D + (E * B ^ s - δ * D)
        = R * D * B ^ s + (δ * D + (E * B ^ s - δ * D)) := by ring
      _ = (R * D + E) * B ^ s := by rw [hsub]; ring
      _ = B ^ (k + s) * B ^ s := by rw [hinv]
      _ = B ^ (k + 2 * s) := by rw [← pow_add, show k + s + s = k + 2 * s by omega]
  have h3 : E * B ^ s - δ * D < 2 * D := by
    have hlt_mul : (E * B ^ s) * B ^ k < ((δ + 2) * D) * B ^ k := by
      have hEE : E * E < D * B ^ k := Nat.mul_lt_mul_of_lt_of_lt hE_lt (lt_trans hE_lt hD_lt)
      calc (E * B ^ s) * B ^ k = E * B ^ (k + s) := by rw [pow_add]; ring
        _ = E * (R * D + E) := by rw [hinv]
        _ = (E * R) * D + E * E := by ring
        _ < ((δ + 1) * B ^ k) * D + D * B ^ k :=
            Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right D (le_of_lt hδ_gt)) hEE
        _ = ((δ + 2) * D) * B ^ k := by ring
    have hlt : E * B ^ s < (δ + 2) * D := Nat.lt_of_mul_lt_mul_right hlt_mul
    rw [add_mul] at hlt
    omega
  exact ⟨h1, h2, h3⟩
lemma barrett_step_exact {B S D R X : ℕ} (hB : 1 ≤ B) (hD_pos : 0 < D)
    (hR_le : R * D ≤ B ^ S) (hR_gt : B ^ S < (R + 1) * D) (hX : X < B ^ S) :
    let q := X * R / B ^ S
    q * D ≤ X ∧ X - q * D < 2 * D := by
  dsimp only
  set q := X * R / B ^ S
  have hBS_pos : 0 < B ^ S := Nat.pos_of_ne_zero (by positivity)
  have hq_le : q * B ^ S ≤ X * R := Nat.div_mul_le_self _ _
  have hq_gt : X * R < (q + 1) * B ^ S := by
    have := Nat.lt_div_mul_add hBS_pos (a := X * R)
    rw [add_mul, one_mul]; omega
  constructor
  · have hmul : (q * D) * B ^ S ≤ X * B ^ S := by
      calc (q * D) * B ^ S = (q * B ^ S) * D := by ring
        _ ≤ (X * R) * D := Nat.mul_le_mul_right D hq_le
        _ = X * (R * D) := by ring
        _ ≤ X * B ^ S := Nat.mul_le_mul_left X hR_le
    exact Nat.le_of_mul_le_mul_right hmul hBS_pos
  · have hlt_mul : X * B ^ S < ((q + 2) * D) * B ^ S := by
      have hXD : X * D < D * B ^ S := by rw [mul_comm D (B ^ S)]; exact Nat.mul_lt_mul_of_pos_right hX hD_pos
      calc X * B ^ S ≤ X * ((R + 1) * D) := Nat.mul_le_mul_left X (le_of_lt hR_gt)
        _ = (X * R) * D + X * D := by ring
        _ < ((q + 1) * B ^ S) * D + D * B ^ S :=
            Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right D (le_of_lt hq_gt)) hXD
        _ = ((q + 2) * D) * B ^ S := by ring
    have hlt : X < (q + 2) * D := Nat.lt_of_mul_lt_mul_right hlt_mul
    rw [add_mul] at hlt
    omega
abbrev R5C : ℕ := 85
abbrev R5I : ℕ := 86
abbrev R50 : ℕ := 87
abbrev R51 : ℕ := 88
abbrev R52 : ℕ := 89
abbrev R53 : ℕ := 90
abbrev R54 : ℕ := 91
@[simp] lemma r_zero_lt100 : RZ < 100 := by decide
@[simp] lemma r_one_lt100 : RO < 100 := by decide
@[simp] lemma r_two_lt100 : RTW < 100 := by decide
@[simp] lemma r_three_lt100 : RTH < 100 := by decide
@[simp] lemma r_B_lt100 : R_B < 100 := by decide
@[simp] lemma r5_carry_lt100 : R5C < 100 := by decide
@[simp] lemma r5_i_lt100 : R5I < 100 := by decide
@[simp] lemma r5_t0_lt100 : R50 < 100 := by decide
@[simp] lemma r5_t1_lt100 : R51 < 100 := by decide
@[simp] lemma r5_t2_lt100 : R52 < 100 := by decide
@[simp] lemma r5_t3_lt100 : R53 < 100 := by decide
@[simp] lemma r5_t4_lt100 : R54 < 100 := by decide
def bZS (ptrReg lenReg : ℕ) : Stmt :=
  stmts [
    sConst R5I 0,
    whileInc R5I lenReg RO (hStore (eA (eR ptrReg) (eR R5I)) (eC 0))
  ]
lemma ebZS {M ptrReg lenReg ptr len : ℕ} {st : State}
    (hpr : ptrReg < 85) (hlr : lenReg < 85)
    (hz : st.reg RZ = 0) (hone : st.reg RO = 1)
    (hptr : st.reg ptrReg = ptr) (hlen : st.reg lenReg = len)
    (hM : ptr + len + 1 < M) :
    ∃ st' t, Eval M (bZS ptrReg lenReg) st st' t ∧
      t ≤ 8 * len + 4 ∧
      (∀ r < 85, st'.reg r = st.reg r) ∧
      (∀ a, st'.mem a = if ptr ≤ a ∧ a < ptr + len then 0 else st.mem a) := by
  have he0 := Eval.const (M := M) R5I 0 st
  set s0 : State := { st with reg := update st.reg R5I (0 % M) }
  have hloop := eval_whileInc (M := M) (idx := R5I) (stop := lenReg) (rOne := RO)
    (body := hStore (eA (eR ptrReg) (eR R5I)) (eC 0))
    (Inv := fun i s =>
      (∀ r < 85, s.reg r = st.reg r) ∧
      (∀ a, s.mem a = if ptr ≤ a ∧ a < ptr + i then 0 else st.mem a))
    (bound := fun _ => 5)
    (by dsimp only [R5I]; omega) (by decide)
    (by
      intro i s ⟨hreg, hmem⟩ hi hone_s hlt _
      have hi_lt : i < len := by rw [hreg lenReg hlr, hlen] at hlt; exact hlt
      have hpr_s : s.reg ptrReg = ptr := by rw [hreg ptrReg hpr, hptr]
      have hz_s : s.reg RZ = 0 := by rw [hreg RZ (by decide), hz]
      obtain ⟨s1, h1, hm1, hr1⟩ := eval_hStore (M := M)
        (addr := eA (eR ptrReg) (eR R5I)) (val := eC 0) (st := s)
        (by simp [eA, eR, Expr.usesLt]; omega) (by simp [eC, Expr.usesLt]) hz_s
        ⟨by simp [eR, Expr.safe, hpr_s]; omega, by simp [eR, Expr.safe, hi]; omega,
          by simp [eR, Expr.eval, hpr_s, hi]; omega⟩
        (by simp [eC, Expr.safe]; omega)
      refine ⟨s1, _, h1, by dsimp [Expr.cost, eA, eX, eR, eC]; omega,
        by rw [hr1 R5I (by decide), hi],
        by rw [hr1 lenReg (by omega)],
        by rw [hr1 RO (by decide), hone_s],
        fun r hr => by
          simp only [update_of_ne (show r ≠ R5I by dsimp only [R5I]; omega)]
          rw [hr1 r (by omega), hreg r hr],
        fun a => by
          rw [hm1]; simp only [eA, eR, eC, Expr.eval, hpr_s, hi]
          by_cases ha : a = ptr + i
          · subst ha; simp
          · simp only [update_of_ne ha, hmem a]
            split_ifs <;> first | rfl | omega⟩)
    (lo := 0) (hi := len) (st := s0) (Nat.zero_le _) (by omega)
    (by simp [s0, Nat.mod_eq_of_lt (by omega : 0 < M)])
    (by simp [s0, update_of_ne (show lenReg ≠ R5I by dsimp only [R5I]; omega), hlen])
    (by simp [s0, hone])
    ⟨fun r hr => by simp [s0, update_of_ne (show r ≠ R5I by dsimp only [R5I]; omega)],
     fun a => by simp [s0]⟩
  obtain ⟨s1, t1, h1, ht1, _, _, _, hreg1, hmem1⟩ := hloop
  refine ⟨s1, 1 + t1, Eval.seq he0 h1, ?_, hreg1, hmem1⟩
  simp only [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul] at ht1; omega
def bCS (srcReg dstReg lenReg : ℕ) : Stmt :=
  stmts [
    sConst R5I 0,
    whileInc R5I lenReg RO
      (hStore (eA (eR dstReg) (eR R5I)) (eX (eA (eR srcReg) (eR R5I))))
  ]
lemma ebCS {M srcReg dstReg lenReg src dst len : ℕ} {st : State}
    (hsr : srcReg < 85) (hdr : dstReg < 85) (hlr : lenReg < 85)
    (hz : st.reg RZ = 0) (hone : st.reg RO = 1)
    (hsrc : st.reg srcReg = src) (hdst : st.reg dstReg = dst) (hlen : st.reg lenReg = len)
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src)
    (hM : max (src + len) (dst + len) + 1 < M) :
    ∃ st' t, Eval M (bCS srcReg dstReg lenReg) st st' t ∧
      t ≤ 12 * len + 4 ∧
      (∀ r < 85, st'.reg r = st.reg r) ∧
      (∀ a, st'.mem a = if dst ≤ a ∧ a < dst + len then st.mem (src + (a - dst)) else st.mem a) := by
  have he0 := Eval.const (M := M) R5I 0 st
  set s0 : State := { st with reg := update st.reg R5I (0 % M) }
  have hloop := eval_whileInc (M := M) (idx := R5I) (stop := lenReg) (rOne := RO)
    (body := hStore (eA (eR dstReg) (eR R5I)) (eX (eA (eR srcReg) (eR R5I))))
    (Inv := fun i s =>
      (∀ r < 85, s.reg r = st.reg r) ∧
      (∀ a, s.mem a = if dst ≤ a ∧ a < dst + i then st.mem (src + (a - dst)) else st.mem a))
    (bound := fun _ => 9)
    (by dsimp only [R5I]; omega) (by decide)
    (by
      intro i s ⟨hreg, hmem⟩ hi hone_s hlt _
      have hi_lt : i < len := by rw [hreg lenReg hlr, hlen] at hlt; exact hlt
      have hsr_s : s.reg srcReg = src := by rw [hreg srcReg hsr, hsrc]
      have hdr_s : s.reg dstReg = dst := by rw [hreg dstReg hdr, hdst]
      have hz_s : s.reg RZ = 0 := by rw [hreg RZ (by decide), hz]
      obtain ⟨s1, h1, hm1, hr1⟩ := eval_hStore (M := M)
        (addr := eA (eR dstReg) (eR R5I)) (val := eX (eA (eR srcReg) (eR R5I))) (st := s)
        (by simp [eA, eR, Expr.usesLt]; omega) (by simp [eX, eA, eR, Expr.usesLt]; omega) hz_s
        ⟨by simp [eR, Expr.safe, hdr_s]; omega, by simp [eR, Expr.safe, hi]; omega,
          by simp [eR, Expr.eval, hdr_s, hi]; omega⟩
        ⟨by simp [eR, Expr.safe, hsr_s]; omega, by simp [eR, Expr.safe, hi]; omega,
          by simp [eR, Expr.eval, hsr_s, hi]; omega⟩
      have hsrc_mem : s.mem (src + i) = st.mem (src + i) := by
        rw [hmem (src + i)]
        have hnot : ¬ (dst ≤ src + i ∧ src + i < dst + i) := by omega
        simp only [hnot, ↓reduceIte]
      refine ⟨s1, _, h1, by dsimp [Expr.cost, eA, eX, eR, eC]; omega,
        by rw [hr1 R5I (by decide), hi],
        by rw [hr1 lenReg (by omega)],
        by rw [hr1 RO (by decide), hone_s],
        fun r hr => by
          simp only [update_of_ne (show r ≠ R5I by dsimp only [R5I]; omega)]
          rw [hr1 r (by omega), hreg r hr],
        fun a => by
          rw [hm1]; simp only [eX, eA, eR, Expr.eval, hsr_s, hdr_s, hi, hsrc_mem]
          by_cases ha : a = dst + i
          · subst ha; simp
          · simp only [update_of_ne ha, hmem a]
            split_ifs <;> first | rfl | omega⟩)
    (lo := 0) (hi := len) (st := s0) (Nat.zero_le _) (by omega)
    (by simp [s0, Nat.mod_eq_of_lt (by omega : 0 < M)])
    (by simp [s0, update_of_ne (show lenReg ≠ R5I by dsimp only [R5I]; omega), hlen])
    (by simp [s0, hone])
    ⟨fun r hr => by simp [s0, update_of_ne (show r ≠ R5I by dsimp only [R5I]; omega)],
     fun a => by simp [s0]⟩
  obtain ⟨s1, t1, h1, ht1, _, _, _, hreg1, hmem1⟩ := hloop
  refine ⟨s1, 1 + t1, Eval.seq he0 h1, ?_, hreg1, hmem1⟩
  simp only [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul] at ht1; omega
def biNormLenStmt (ptrReg lenReg outReg : ℕ) : Stmt :=
  stmts [
    sConst outReg 0,
    sConst R5I 0,
    whileInc R5I lenReg RO
      (hIfLT (eC 0) (eX (eA (eR ptrReg) (eR R5I)))
        (hSet outReg (eA (eR R5I) (eC 1))) .nop)
  ]
lemma eval_biNormLenStmt {M ptrReg lenReg outReg ptr len : ℕ} {st : State}
    (hpr : ptrReg < 85) (hlr : lenReg < 85) (hor : outReg < 85)
    (hne1 : outReg ≠ ptrReg) (hne2 : outReg ≠ lenReg) (hne3 : outReg ≠ RZ) (hne4 : outReg ≠ RO)
    (hz : st.reg RZ = 0) (hone : st.reg RO = 1)
    (hptr : st.reg ptrReg = ptr) (hlen : st.reg lenReg = len)
    (hM : ptr + len + 2 < M) :
    ∃ st' t, Eval M (biNormLenStmt ptrReg lenReg outReg) st st' t ∧
      t ≤ 16 * len + 6 ∧
      st'.mem = st.mem ∧
      (∀ r < 85, r ≠ outReg → st'.reg r = st.reg r) ∧
      st'.reg outReg ≤ len ∧
      (st'.reg outReg = 0 ∨ 0 < st.mem (ptr + (st'.reg outReg - 1))) ∧
      (∀ i, st'.reg outReg ≤ i → i < len → st.mem (ptr + i) = 0) := by
  have he0 := Eval.const (M := M) outReg 0 st
  set s0 : State := { st with reg := update st.reg outReg (0 % M) }
  have he1 := Eval.const (M := M) R5I 0 s0
  set s1 : State := { s0 with reg := update s0.reg R5I (0 % M) }
  have hloop := eval_whileInc (M := M) (idx := R5I) (stop := lenReg) (rOne := RO)
    (body := hIfLT (eC 0) (eX (eA (eR ptrReg) (eR R5I)))
      (hSet outReg (eA (eR R5I) (eC 1))) .nop)
    (Inv := fun i s =>
      s.mem = st.mem ∧
      (∀ r < 85, r ≠ outReg → s.reg r = st.reg r) ∧
      s.reg outReg ≤ i ∧
      (s.reg outReg = 0 ∨ 0 < st.mem (ptr + (s.reg outReg - 1))) ∧
      (∀ k, s.reg outReg ≤ k → k < i → st.mem (ptr + k) = 0))
    (bound := fun _ => 13)
    (by dsimp only [R5I]; omega) (by decide)
    (by
      intro i s ⟨hmem, hreg, hle, htop, hzero⟩ hi hone_s hlt _
      have hi_lt : i < len := by rw [hreg lenReg hlr (Ne.symm hne2), hlen] at hlt; exact hlt
      have hpr_s : s.reg ptrReg = ptr := by rw [hreg ptrReg hpr (Ne.symm hne1), hptr]
      have hz_s : s.reg RZ = 0 := by rw [hreg RZ (by decide) (Ne.symm hne3), hz]
      obtain ⟨s', t', h', ht', hm', hreg', hi', hle', htop', hzero'⟩ :=
        eval_hIfLT (M := M) (l := eC 0) (r := eX (eA (eR ptrReg) (eR R5I)))
          (thn := hSet outReg (eA (eR R5I) (eC 1))) (els := .nop) (st := s) (bt := 4) (be := 0)
          (P := fun s' =>
            s'.mem = st.mem ∧
            (∀ r < 85, r ≠ outReg → s'.reg r = st.reg r) ∧
            s'.reg R5I = i ∧
            s'.reg outReg ≤ i + 1 ∧
            (s'.reg outReg = 0 ∨ 0 < st.mem (ptr + (s'.reg outReg - 1))) ∧
            (∀ k, s'.reg outReg ≤ k → k < i + 1 → st.mem (ptr + k) = 0))
          (by simp [eC, Expr.usesLt]) (by simp [eX, eA, eR, Expr.usesLt]; omega) hz_s
          (by simp [eC, Expr.safe]; omega)
          ⟨by simp [eR, Expr.safe, hpr_s]; omega, by simp [eR, Expr.safe, hi]; omega,
            by simp [eR, Expr.eval, hpr_s, hi]; omega⟩
          (fun hpos sa hma hra => by
            simp only [eC, eX, eA, eR, Expr.eval, hpr_s, hi, hmem] at hpos
            obtain ⟨sb, hb, hmb, hdb, hrb⟩ := eval_hSet (M := M) (dst := outReg)
              (e := eA (eR R5I) (eC 1)) (st := sa) (by omega)
              (by simp [eA, eR, eC, Expr.usesLt])
              (by rw [hra RZ (by decide), hz_s])
              ⟨by simp [eR, Expr.safe, hra R5I (by decide), hi]; omega,
                by simp [eC, Expr.safe]; omega,
                by simp [eR, eC, Expr.eval, hra R5I (by decide), hi]; omega⟩
              (by simp [eA, eR, eC, Expr.eval, hra R5I (by decide), hi]; omega)
            have hdb' : sb.reg outReg = i + 1 := by
              rw [hdb]; simp [eA, eR, eC, Expr.eval, hra R5I (by decide), hi]
            refine ⟨sb, _, hb, by decide, by rw [hmb, hma, hmem],
              fun r hr hne => by rw [hrb r (by omega) hne, hra r (by omega), hreg r hr hne],
              by rw [hrb R5I (by decide) (by dsimp only [R5I]; omega), hra R5I (by decide), hi],
              by omega, Or.inr (by rw [hdb']; simpa using hpos), fun k hk1 hk2 => by omega⟩)
          (fun h0 sa hma hra => by
            simp only [eC, eX, eA, eR, Expr.eval, hpr_s, hi, hmem] at h0
            refine ⟨sa, 0, Eval.nop sa, by omega, by rw [hma, hmem],
              fun r hr hne => by rw [hra r (by omega), hreg r hr hne],
              by rw [hra R5I (by decide), hi],
              by rw [hra outReg (by omega)]; omega,
              by rw [hra outReg (by omega)]; exact htop,
              fun k hk1 hk2 => by
                rw [hra outReg (by omega)] at hk1
                by_cases hki : k = i
                · subst hki; omega
                · exact hzero k hk1 (by omega)⟩)
      refine ⟨s', t', h', by dsimp [Expr.cost, eC, eX, eA, eR] at ht'; omega,
        hi',
        by rw [hreg' lenReg hlr (Ne.symm hne2), hreg lenReg hlr (Ne.symm hne2)],
        by rw [hreg' RO (by decide) (Ne.symm hne4), hone],
        hm',
        fun r hr hne => by
          simp only [update_of_ne (show r ≠ R5I by dsimp only [R5I]; omega)]
          exact hreg' r hr hne,
        by simp only [update_of_ne (show outReg ≠ R5I by dsimp only [R5I]; omega)]; exact hle',
        by simp only [update_of_ne (show outReg ≠ R5I by dsimp only [R5I]; omega)]; exact htop',
        fun k hk1 hk2 => by
          simp only [update_of_ne (show outReg ≠ R5I by dsimp only [R5I]; omega)] at hk1
          exact hzero' k hk1 hk2⟩)
    (lo := 0) (hi := len) (st := s1) (Nat.zero_le _) (by omega)
    (by simp [s1, Nat.mod_eq_of_lt (by omega : 0 < M)])
    (by simp [s1, s0, update_of_ne (show lenReg ≠ R5I by dsimp only [R5I]; omega),
          update_of_ne (Ne.symm hne2), hlen])
    (by simp [s1, s0, update_of_ne (Ne.symm hne4), hone])
    ⟨rfl,
     fun r hr hne => by simp [s1, s0, update_of_ne (show r ≠ R5I by dsimp only [R5I]; omega),
       update_of_ne hne],
     by simp [s1, s0, update_of_ne (show outReg ≠ R5I by dsimp only [R5I]; omega),
       Nat.mod_eq_of_lt (by omega : 0 < M)],
     Or.inl (by simp [s1, s0, update_of_ne (show outReg ≠ R5I by dsimp only [R5I]; omega),
       Nat.mod_eq_of_lt (by omega : 0 < M)]),
     fun _ _ hk => by omega⟩
  obtain ⟨s2, t2, h2, ht2, _, _, _, hm2, hreg2, hle2, htop2, hzero2⟩ := hloop
  refine ⟨s2, 1 + (1 + t2), Eval.seq he0 (Eval.seq he1 h2), ?_, hm2, hreg2, hle2, htop2, hzero2⟩
  simp only [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul] at ht2; omega
def bKS (aReg bReg lenReg outReg : ℕ) : Stmt :=
  stmts [
    sConst outReg 0,
    sConst R5I 0,
    whileInc R5I lenReg RO (stmts [
      hSet R50 (eX (eA (eR aReg) (eR R5I))),
      hSet R51 (eX (eA (eR bReg) (eR R5I))),
      .ifLT R50 R51 (sConst outReg 1)
        (.ifLT R51 R50 (sConst outReg 0) .nop)
    ])
  ]
lemma ebKS {M B aReg bReg lenReg outReg aPtr bPtr len : ℕ} {st : State}
    (hB : 1 ≤ B) (har : aReg < 85) (hbr : bReg < 85) (hlr : lenReg < 85) (hor : outReg < 85)
    (hne1 : outReg ≠ aReg) (hne2 : outReg ≠ bReg) (hne3 : outReg ≠ lenReg)
    (hne4 : outReg ≠ RZ) (hne5 : outReg ≠ RO)
    (hz : st.reg RZ = 0) (hone : st.reg RO = 1)
    (ha : st.reg aReg = aPtr) (hb : st.reg bReg = bPtr) (hlen : st.reg lenReg = len)
    (hva : VL B st.mem aPtr len) (hvb : VL B st.mem bPtr len)
    (hBM : B < M) (hM : max (aPtr + len) (bPtr + len) + 2 < M) :
    ∃ st' t, Eval M (bKS aReg bReg lenReg outReg) st st' t ∧
      t ≤ 20 * len + 6 ∧
      st'.mem = st.mem ∧
      (∀ r < 85, r ≠ outReg → st'.reg r = st.reg r) ∧
      st'.reg outReg = (if oL B st.mem aPtr len < oL B st.mem bPtr len then 1 else 0) := by
  have he0 := Eval.const (M := M) outReg 0 st
  set s0 : State := { st with reg := update st.reg outReg (0 % M) }
  have he1 := Eval.const (M := M) R5I 0 s0
  set s1 : State := { s0 with reg := update s0.reg R5I (0 % M) }
  have hloop := eval_whileInc (M := M) (idx := R5I) (stop := lenReg) (rOne := RO)
    (body := stmts [
      hSet R50 (eX (eA (eR aReg) (eR R5I))),
      hSet R51 (eX (eA (eR bReg) (eR R5I))),
      .ifLT R50 R51 (sConst outReg 1) (.ifLT R51 R50 (sConst outReg 0) .nop)
    ])
    (Inv := fun i s =>
      s.mem = st.mem ∧
      (∀ r < 85, r ≠ outReg → s.reg r = st.reg r) ∧
      s.reg outReg = (if oL B st.mem aPtr i < oL B st.mem bPtr i then 1 else 0))
    (bound := fun _ => 17)
    (by dsimp only [R5I]; omega) (by decide)
    (by
      intro i s ⟨hmem, hreg, hout⟩ hi hone_s hlt _
      have hi_lt : i < len := by rw [hreg lenReg hlr (Ne.symm hne3), hlen] at hlt; exact hlt
      have ha_s : s.reg aReg = aPtr := by rw [hreg aReg har (Ne.symm hne1), ha]
      have hb_s : s.reg bReg = bPtr := by rw [hreg bReg hbr (Ne.symm hne2), hb]
      have hz_s : s.reg RZ = 0 := by rw [hreg RZ (by decide) (Ne.symm hne4), hz]
      have hai_lt : st.mem (aPtr + i) < B := hva i hi_lt
      have hbi_lt : st.mem (bPtr + i) < B := hvb i hi_lt
      obtain ⟨ta, hta, hma, hda, hra⟩ := eval_hSet (M := M) (dst := R50)
        (e := eX (eA (eR aReg) (eR R5I))) (st := s) (by decide)
        (by simp [eX, eA, eR, Expr.usesLt]; omega) hz_s
        ⟨by simp [eR, Expr.safe, ha_s]; omega, by simp [eR, Expr.safe, hi]; omega,
          by simp [eR, Expr.eval, ha_s, hi]; omega⟩
        (by simp [eX, eA, eR, Expr.eval, ha_s, hi, hmem]; omega)
      have hda' : ta.reg R50 = st.mem (aPtr + i) := by
        rw [hda]; simp [eX, eA, eR, Expr.eval, ha_s, hi, hmem]
      have hbi_ta : ta.reg bReg = bPtr := by rw [hra bReg (by omega) (by dsimp only [R50]; omega), hb_s]
      have hi_ta : ta.reg R5I = i := by rw [hra R5I (by decide) (by decide), hi]
      obtain ⟨tb, htb, hmb, hdb, hrb⟩ := eval_hSet (M := M) (dst := R51)
        (e := eX (eA (eR bReg) (eR R5I))) (st := ta) (by decide)
        (by simp [eX, eA, eR, Expr.usesLt]; omega)
        (by rw [hra RZ (by decide) (by decide), hz_s])
        ⟨by simp [eR, Expr.safe, hbi_ta]; omega, by simp [eR, Expr.safe, hi_ta]; omega,
          by simp [eR, Expr.eval, hbi_ta, hi_ta]; omega⟩
        (by simp [eX, eA, eR, Expr.eval, hbi_ta, hi_ta, hma, hmem]; omega)
      have hdb' : tb.reg R51 = st.mem (bPtr + i) := by
        rw [hdb]; simp [eX, eA, eR, Expr.eval, hbi_ta, hi_ta, hma, hmem]
      have ht0_tb : tb.reg R50 = st.mem (aPtr + i) := by rw [hrb R50 (by decide) (by decide), hda']
      have htb_m : tb.mem = st.mem := by rw [hmb, hma, hmem]
      have htb_reg : ∀ r < 87, tb.reg r = s.reg r := fun r hr => by
        rw [hrb r (by omega) (by dsimp only [R51]; omega), hra r (by omega) (by dsimp only [R50]; omega)]
      have hloA : oL B st.mem aPtr i < B ^ i := oLL hB (fun j hj => hva j (by omega))
      have hloB : oL B st.mem bPtr i < B ^ i := oLL hB (fun j hj => hvb j (by omega))
      by_cases hlt1 : st.mem (aPtr + i) < st.mem (bPtr + i)
      · have hc := Eval.const (M := M) outReg 1 tb
        set tc : State := { tb with reg := update tb.reg outReg (1 % M) }
        have hlt_succ : oL B st.mem aPtr (i + 1) < oL B st.mem bPtr (i + 1) := by
          rw [oLS, oLS]
          have h1 : (st.mem (aPtr + i) + 1) * B ^ i ≤ st.mem (bPtr + i) * B ^ i :=
            Nat.mul_le_mul_right _ (by omega)
          rw [add_mul, one_mul] at h1; omega
        refine ⟨tc, _ + (_ + (1 + 1)),
          Eval.seq hta (Eval.seq htb (Eval.ifLT_true (by rw [ht0_tb, hdb']; exact hlt1) hc)),
          by dsimp [Expr.cost, eX, eA, eR]; omega,
          by simp [tc, update_of_ne (show R5I ≠ outReg by dsimp only [R5I]; omega), htb_reg R5I (by decide), hi],
          by simp [tc, update_of_ne (Ne.symm hne3), htb_reg lenReg (by omega)],
          by simp [tc, update_of_ne (Ne.symm hne5), htb_reg RO (by decide), hone_s],
          htb_m,
          fun r hr hne => by
            simp only [update_of_ne (show r ≠ R5I by dsimp only [R5I]; omega),
              tc, update_of_ne hne, htb_reg r (by omega), hreg r hr hne],
          by simp only [update_of_ne (show outReg ≠ R5I by dsimp only [R5I]; omega),
               tc, update_self, Nat.mod_eq_of_lt (by omega : 1 < M), hlt_succ, ↓reduceIte]⟩
      · by_cases hlt2 : st.mem (bPtr + i) < st.mem (aPtr + i)
        · have hc := Eval.const (M := M) outReg 0 tb
          set tc : State := { tb with reg := update tb.reg outReg (0 % M) }
          have hge_succ : ¬ (oL B st.mem aPtr (i + 1) < oL B st.mem bPtr (i + 1)) := by
            rw [oLS, oLS]
            have h1 : (st.mem (bPtr + i) + 1) * B ^ i ≤ st.mem (aPtr + i) * B ^ i :=
              Nat.mul_le_mul_right _ (by omega)
            rw [add_mul, one_mul] at h1; omega
          refine ⟨tc, _ + (_ + (1 + (1 + 1) + 1)),
            Eval.seq hta (Eval.seq htb (Eval.ifLT_false (by rw [ht0_tb, hdb']; exact hlt1)
              (Eval.ifLT_true (by rw [ht0_tb, hdb']; exact hlt2) hc))),
            by dsimp [Expr.cost, eX, eA, eR]; omega,
            by simp [tc, update_of_ne (show R5I ≠ outReg by dsimp only [R5I]; omega), htb_reg R5I (by decide), hi],
            by simp [tc, update_of_ne (Ne.symm hne3), htb_reg lenReg (by omega)],
            by simp [tc, update_of_ne (Ne.symm hne5), htb_reg RO (by decide), hone_s],
            htb_m,
            fun r hr hne => by
              simp only [update_of_ne (show r ≠ R5I by dsimp only [R5I]; omega),
                tc, update_of_ne hne, htb_reg r (by omega), hreg r hr hne],
            by simp only [update_of_ne (show outReg ≠ R5I by dsimp only [R5I]; omega),
                 tc, update_self, Nat.mod_eq_of_lt (by omega : 0 < M), hge_succ, ↓reduceIte]⟩
        · have heq : st.mem (aPtr + i) = st.mem (bPtr + i) := by omega
          have hiff : (oL B st.mem aPtr (i + 1) < oL B st.mem bPtr (i + 1)) ↔
              (oL B st.mem aPtr i < oL B st.mem bPtr i) := by
            rw [oLS, oLS, heq]; omega
          refine ⟨tb, _ + (_ + (1 + (1 + 0 + 1) + 1)),
            Eval.seq hta (Eval.seq htb (Eval.ifLT_false (by rw [ht0_tb, hdb']; exact hlt1)
              (Eval.ifLT_false (by rw [ht0_tb, hdb']; exact hlt2) (Eval.nop tb)))),
            by dsimp [Expr.cost, eX, eA, eR]; omega,
            by rw [htb_reg R5I (by decide), hi],
            by rw [htb_reg lenReg (by omega)],
            by rw [htb_reg RO (by decide), hone_s],
            htb_m,
            fun r hr hne => by
              simp only [update_of_ne (show r ≠ R5I by dsimp only [R5I]; omega),
                htb_reg r (by omega), hreg r hr hne],
            by simp only [update_of_ne (show outReg ≠ R5I by dsimp only [R5I]; omega),
                 htb_reg outReg (by omega), hout, hiff]⟩)
    (lo := 0) (hi := len) (st := s1) (Nat.zero_le _) (by omega)
    (by simp [s1, Nat.mod_eq_of_lt (by omega : 0 < M)])
    (by simp [s1, s0, update_of_ne (show lenReg ≠ R5I by dsimp only [R5I]; omega),
          update_of_ne (Ne.symm hne3), hlen])
    (by simp [s1, s0, update_of_ne (Ne.symm hne5), hone])
    ⟨rfl,
     fun r hr hne => by simp [s1, s0, update_of_ne (show r ≠ R5I by dsimp only [R5I]; omega),
       update_of_ne hne],
     by simp [s1, s0, update_of_ne (show outReg ≠ R5I by dsimp only [R5I]; omega),
       Nat.mod_eq_of_lt (by omega : 0 < M), ofLimbs_zero]⟩
  obtain ⟨s2, t2, h2, ht2, _, _, _, hm2, hreg2, hout2⟩ := hloop
  refine ⟨s2, 1 + (1 + t2), Eval.seq he0 (Eval.seq he1 h2), ?_, hm2, hreg2, hout2⟩
  simp only [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul] at ht2; omega
def biAddStmt (aReg bReg dstReg lenReg carryReg : ℕ) : Stmt :=
  stmts [
    sConst carryReg 0,
    sConst R5I 0,
    whileInc R5I lenReg RO (stmts [
      hSet R50 (eA (eA (eX (eA (eR aReg) (eR R5I))) (eX (eA (eR bReg) (eR R5I)))) (eR carryReg)),
      hStore (eA (eR dstReg) (eR R5I)) (eQ (eR R50) (eR R_B)),
      hSet carryReg (eD (eR R50) (eR R_B))
    ])
  ]
lemma eval_biAddStmt {M B aReg bReg dstReg lenReg carryReg aPtr bPtr dstPtr len : ℕ} {st : State}
    (hB : 2 ≤ B) (har : aReg < 85) (hbr : bReg < 85) (hdr : dstReg < 85) (hlr : lenReg < 85) (hcr : carryReg ≤ 85)
    (hne1 : carryReg ≠ aReg) (hne2 : carryReg ≠ bReg) (hne3 : carryReg ≠ dstReg) (hne4 : carryReg ≠ lenReg)
    (hne5 : carryReg ≠ RZ) (hne6 : carryReg ≠ RO) (hne7 : carryReg ≠ R_B)
    (hz : st.reg RZ = 0) (hone : st.reg RO = 1) (hBreg : st.reg R_B = B)
    (ha : st.reg aReg = aPtr) (hb : st.reg bReg = bPtr) (hdst : st.reg dstReg = dstPtr) (hlen : st.reg lenReg = len)
    (hdisjA : aPtr = dstPtr ∨ aPtr + len ≤ dstPtr ∨ dstPtr + len ≤ aPtr)
    (hdisjB : bPtr = dstPtr ∨ bPtr + len ≤ dstPtr ∨ dstPtr + len ≤ bPtr)
    (hva : VL B st.mem aPtr len) (hvb : VL B st.mem bPtr len)
    (hM : 2 * B + 2 < M) (haddrM : max (max (aPtr + len) (bPtr + len)) (dstPtr + len) + 2 < M) :
    ∃ st' t, Eval M (biAddStmt aReg bReg dstReg lenReg carryReg) st st' t ∧
      t ≤ 28 * len + 6 ∧
      (∀ r < 85, r ≠ carryReg → st'.reg r = st.reg r) ∧
      (∀ a, a < dstPtr ∨ dstPtr + len ≤ a → st'.mem a = st.mem a) ∧
      VL B st'.mem dstPtr len ∧
      st'.reg carryReg ≤ 1 ∧
      oL B st'.mem dstPtr len + st'.reg carryReg * B ^ len =
        oL B st.mem aPtr len + oL B st.mem bPtr len := by
  have he0 := Eval.const (M := M) carryReg 0 st
  set s0 : State := { st with reg := update st.reg carryReg (0 % M) }
  have he1 := Eval.const (M := M) R5I 0 s0
  set s1 : State := { s0 with reg := update s0.reg R5I (0 % M) }
  have hloop := eval_whileInc (M := M) (idx := R5I) (stop := lenReg) (rOne := RO)
    (body := stmts [
      hSet R50 (eA (eA (eX (eA (eR aReg) (eR R5I))) (eX (eA (eR bReg) (eR R5I)))) (eR carryReg)),
      hStore (eA (eR dstReg) (eR R5I)) (eQ (eR R50) (eR R_B)),
      hSet carryReg (eD (eR R50) (eR R_B))
    ])
    (Inv := fun i s =>
      (∀ r < 85, r ≠ carryReg → s.reg r = st.reg r) ∧
      (∀ a, a < dstPtr ∨ dstPtr + i ≤ a → s.mem a = st.mem a) ∧
      VL B s.mem dstPtr i ∧
      s.reg carryReg ≤ 1 ∧
      oL B s.mem dstPtr i + s.reg carryReg * B ^ i =
        oL B st.mem aPtr i + oL B st.mem bPtr i)
    (bound := fun _ => 25)
    (by dsimp only [R5I]; omega) (by decide)
    (by
      intro i s ⟨hreg, hframe, hvd, hcle, hsum⟩ hi hone_s hlt _
      have hi_lt : i < len := by rw [hreg lenReg hlr (Ne.symm hne4), hlen] at hlt; exact hlt
      have ha_s : s.reg aReg = aPtr := by rw [hreg aReg har (Ne.symm hne1), ha]
      have hb_s : s.reg bReg = bPtr := by rw [hreg bReg hbr (Ne.symm hne2), hb]
      have hd_s : s.reg dstReg = dstPtr := by rw [hreg dstReg hdr (Ne.symm hne3), hdst]
      have hz_s : s.reg RZ = 0 := by rw [hreg RZ (by decide) (Ne.symm hne5), hz]
      have hB_s : s.reg R_B = B := by rw [hreg R_B (by decide) (Ne.symm hne7), hBreg]
      have hmemA : s.mem (aPtr + i) = st.mem (aPtr + i) :=
        hframe (aPtr + i) (by rcases hdisjA with rfl | h | h <;> [right; left; right] <;> omega)
      have hmemB : s.mem (bPtr + i) = st.mem (bPtr + i) :=
        hframe (bPtr + i) (by rcases hdisjB with rfl | h | h <;> [right; left; right] <;> omega)
      set av := st.mem (aPtr + i)
      set bv := st.mem (bPtr + i)
      set cv := s.reg carryReg
      have hav_lt : av < B := hva i hi_lt
      have hbv_lt : bv < B := hvb i hi_lt
      obtain ⟨t1, h1, hm1, hd1, hr1⟩ := eval_hSet (M := M) (dst := R50)
        (e := eA (eA (eX (eA (eR aReg) (eR R5I))) (eX (eA (eR bReg) (eR R5I)))) (eR carryReg))
        (st := s) (by decide)
        (by simp [eA, eX, eR, Expr.usesLt]; omega) hz_s
        ⟨⟨⟨by simp [eR, Expr.safe, ha_s]; omega, by simp [eR, Expr.safe, hi]; omega,
            by simp [eR, Expr.eval, ha_s, hi]; omega⟩,
          ⟨by simp [eR, Expr.safe, hb_s]; omega, by simp [eR, Expr.safe, hi]; omega,
            by simp [eR, Expr.eval, hb_s, hi]; omega⟩,
          by simp [eX, eA, eR, Expr.eval, ha_s, hb_s, hi, hmemA, hmemB]; omega⟩,
         by simp [eR, Expr.safe]; omega,
         by simp [eA, eX, eR, Expr.eval, ha_s, hb_s, hi, hmemA, hmemB]; omega⟩
        (by simp [eA, eX, eR, Expr.eval, ha_s, hb_s, hi, hmemA, hmemB]; omega)
      have hd1' : t1.reg R50 = av + bv + cv := by
        rw [hd1]; simp [eA, eX, eR, Expr.eval, ha_s, hb_s, hi, hmemA, hmemB, av, bv, cv]
      have ht1_d : t1.reg dstReg = dstPtr := by rw [hr1 dstReg (by omega) (by dsimp only [R50]; omega), hd_s]
      have ht1_i : t1.reg R5I = i := by rw [hr1 R5I (by decide) (by decide), hi]
      have ht1_B : t1.reg R_B = B := by rw [hr1 R_B (by decide) (by decide), hB_s]
      have ht1_z : t1.reg RZ = 0 := by rw [hr1 RZ (by decide) (by decide), hz_s]
      obtain ⟨t2, h2, hm2, hr2⟩ := eval_hStore (M := M)
        (addr := eA (eR dstReg) (eR R5I)) (val := eQ (eR R50) (eR R_B)) (st := t1)
        (by simp [eA, eR, Expr.usesLt]; omega) (by simp [eQ, eR, Expr.usesLt]) ht1_z
        ⟨by simp [eR, Expr.safe, ht1_d]; omega, by simp [eR, Expr.safe, ht1_i]; omega,
          by simp [eR, Expr.eval, ht1_d, ht1_i]; omega⟩
        ⟨by simp [eR, Expr.safe, hd1']; omega, by simp [eR, Expr.safe, ht1_B]; omega⟩
      have hm2' : t2.mem = update s.mem (dstPtr + i) ((av + bv + cv) % B) := by
        rw [hm2, hm1]; simp [eA, eQ, eR, Expr.eval, ht1_d, ht1_i, hd1', ht1_B]
      have ht2_t0 : t2.reg R50 = av + bv + cv := by rw [hr2 R50 (by decide), hd1']
      have ht2_B : t2.reg R_B = B := by rw [hr2 R_B (by decide), ht1_B]
      have ht2_z : t2.reg RZ = 0 := by rw [hr2 RZ (by decide), ht1_z]
      obtain ⟨t3, h3, hm3, hd3, hr3⟩ := eval_hSet (M := M) (dst := carryReg)
        (e := eD (eR R50) (eR R_B)) (st := t2) (by omega)
        (by simp [eD, eR, Expr.usesLt]) ht2_z
        ⟨by simp [eR, Expr.safe, ht2_t0]; omega, by simp [eR, Expr.safe, ht2_B]; omega⟩
        (by simp [eD, eR, Expr.eval, ht2_t0, ht2_B]; have := Nat.div_le_self (av + bv + cv) B; omega)
      have hd3' : t3.reg carryReg = (av + bv + cv) / B := by
        rw [hd3]; simp [eD, eR, Expr.eval, ht2_t0, ht2_B]
      have hdiv_le : (av + bv + cv) / B ≤ 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
      have hmod_lt : (av + bv + cv) % B < B := Nat.mod_lt _ (by omega)
      have hdm : (av + bv + cv) % B + ((av + bv + cv) / B) * B = av + bv + cv := by
        rw [mul_comm]; exact Nat.mod_add_div _ _
      have ht3_m : t3.mem = update s.mem (dstPtr + i) ((av + bv + cv) % B) := by rw [hm3, hm2']
      have ht3_reg : ∀ r < 87, r ≠ carryReg → t3.reg r = s.reg r := fun r hr hne => by
        rw [hr3 r (by omega) hne, hr2 r (by omega), hr1 r (by omega) (by dsimp only [R50]; omega)]
      refine ⟨t3, _ + (_ + _), Eval.seq h1 (Eval.seq h2 h3),
        by dsimp [Expr.cost, eA, eX, eQ, eD, eR]; omega,
        by rw [ht3_reg R5I (by decide) (by dsimp only [R5I]; omega), hi],
        by rw [ht3_reg lenReg (by omega) (Ne.symm hne4)],
        by rw [ht3_reg RO (by decide) (Ne.symm hne6), hone_s],
        fun r hr hne => by
          simp only [update_of_ne (show r ≠ R5I by dsimp only [R5I]; omega)]
          rw [ht3_reg r (by omega) hne, hreg r hr hne],
        fun a ha => by
          rw [ht3_m, update_of_ne (by omega : a ≠ dstPtr + i)]
          exact hframe a (by omega),
        fun j hj => by
          rw [ht3_m]
          by_cases hji : j = i
          · subst hji; simpa using hmod_lt
          · rw [update_of_ne (by omega : dstPtr + j ≠ dstPtr + i)]
            exact hvd j (by omega),
        by simp only [update_of_ne (show carryReg ≠ R5I by dsimp only [R5I]; omega), hd3']; exact hdiv_le,
        ?_⟩
      simp only [update_of_ne (show carryReg ≠ R5I by dsimp only [R5I]; omega), hd3']
      rw [oLS, oLS, oLS]
      have hcongr : oL B t3.mem dstPtr i = oL B s.mem dstPtr i := by
        apply oLC
        intro j hj
        rw [ht3_m, update_of_ne (by omega : dstPtr + j ≠ dstPtr + i)]
      have htop_eq : t3.mem (dstPtr + i) = (av + bv + cv) % B := by rw [ht3_m]; simp
      rw [hcongr, htop_eq, pow_succ]
      calc oL B s.mem dstPtr i + (av + bv + cv) % B * B ^ i + (av + bv + cv) / B * (B ^ i * B)
          = oL B s.mem dstPtr i + ((av + bv + cv) % B + (av + bv + cv) / B * B) * B ^ i := by ring
        _ = oL B s.mem dstPtr i + (av + bv + cv) * B ^ i := by rw [hdm]
        _ = (oL B s.mem dstPtr i + cv * B ^ i) + av * B ^ i + bv * B ^ i := by ring
        _ = oL B st.mem aPtr i + av * B ^ i + (oL B st.mem bPtr i + bv * B ^ i) := by rw [hsum]; ring)
    (lo := 0) (hi := len) (st := s1) (Nat.zero_le _) (by omega)
    (by simp [s1, Nat.mod_eq_of_lt (by omega : 0 < M)])
    (by simp [s1, s0, update_of_ne (show lenReg ≠ R5I by dsimp only [R5I]; omega),
          update_of_ne (Ne.symm hne4), hlen])
    (by simp [s1, s0, update_of_ne (Ne.symm hne6), hone])
    ⟨fun r hr hne => by simp [s1, s0, update_of_ne (show r ≠ R5I by dsimp only [R5I]; omega),
       update_of_ne hne],
     fun _ _ => rfl, fun _ hj => by omega,
     by simp [s1, s0, update_of_ne (show carryReg ≠ R5I by dsimp only [R5I]; omega),
       Nat.mod_eq_of_lt (by omega : 0 < M)],
     by simp [s1, s0, update_of_ne (show carryReg ≠ R5I by dsimp only [R5I]; omega),
       Nat.mod_eq_of_lt (by omega : 0 < M), ofLimbs_zero]⟩
  obtain ⟨s2, t2, h2, ht2, _, _, _, hreg2, hframe2, hvd2, hc2, hsum2⟩ := hloop
  refine ⟨s2, 1 + (1 + t2), Eval.seq he0 (Eval.seq he1 h2), ?_, hreg2, hframe2, hvd2, hc2, hsum2⟩
  simp only [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul] at ht2; omega
def biSubStmt (aReg bReg dstReg lenReg : ℕ) : Stmt :=
  stmts [
    sConst R5C 0,
    sConst R5I 0,
    whileInc R5I lenReg RO (stmts [
      hSet R50 (eX (eA (eR aReg) (eR R5I))),
      hSet R51 (eA (eX (eA (eR bReg) (eR R5I))) (eR R5C)),
      .ifLT R50 R51
        (stmts [
          hStore (eA (eR dstReg) (eR R5I)) (eS (eA (eR R50) (eR R_B)) (eR R51)),
          sConst R5C 1
        ])
        (stmts [
          hStore (eA (eR dstReg) (eR R5I)) (eS (eR R50) (eR R51)),
          sConst R5C 0
        ])
    ])
  ]
lemma eval_biSubStmt {M B aReg bReg dstReg lenReg aPtr bPtr dstPtr len : ℕ} {st : State}
    (hB : 2 ≤ B) (har : aReg < 85) (hbr : bReg < 85) (hdr : dstReg < 85) (hlr : lenReg < 85)
    (hz : st.reg RZ = 0) (hone : st.reg RO = 1) (hBreg : st.reg R_B = B)
    (ha : st.reg aReg = aPtr) (hb : st.reg bReg = bPtr) (hdst : st.reg dstReg = dstPtr) (hlen : st.reg lenReg = len)
    (hdisjA : aPtr = dstPtr ∨ aPtr + len ≤ dstPtr ∨ dstPtr + len ≤ aPtr)
    (hdisjB : bPtr = dstPtr ∨ bPtr + len ≤ dstPtr ∨ dstPtr + len ≤ bPtr)
    (hva : VL B st.mem aPtr len) (hvb : VL B st.mem bPtr len)
    (hle_ab : oL B st.mem bPtr len ≤ oL B st.mem aPtr len)
    (hM : 2 * B + 2 < M) (haddrM : max (max (aPtr + len) (bPtr + len)) (dstPtr + len) + 2 < M) :
    ∃ st' t, Eval M (biSubStmt aReg bReg dstReg lenReg) st st' t ∧
      t ≤ 32 * len + 6 ∧
      (∀ r < 85, st'.reg r = st.reg r) ∧
      (∀ a, a < dstPtr ∨ dstPtr + len ≤ a → st'.mem a = st.mem a) ∧
      VL B st'.mem dstPtr len ∧
      oL B st'.mem dstPtr len = oL B st.mem aPtr len - oL B st.mem bPtr len := by
  have he0 := Eval.const (M := M) R5C 0 st
  set s0 : State := { st with reg := update st.reg R5C (0 % M) }
  have he1 := Eval.const (M := M) R5I 0 s0
  set s1 : State := { s0 with reg := update s0.reg R5I (0 % M) }
  have hloop := eval_whileInc (M := M) (idx := R5I) (stop := lenReg) (rOne := RO)
    (body := stmts [
      hSet R50 (eX (eA (eR aReg) (eR R5I))),
      hSet R51 (eA (eX (eA (eR bReg) (eR R5I))) (eR R5C)),
      .ifLT R50 R51
        (stmts [hStore (eA (eR dstReg) (eR R5I)) (eS (eA (eR R50) (eR R_B)) (eR R51)), sConst R5C 1])
        (stmts [hStore (eA (eR dstReg) (eR R5I)) (eS (eR R50) (eR R51)), sConst R5C 0])
    ])
    (Inv := fun i s =>
      (∀ r < 85, s.reg r = st.reg r) ∧
      (∀ a, a < dstPtr ∨ dstPtr + i ≤ a → s.mem a = st.mem a) ∧
      VL B s.mem dstPtr i ∧
      s.reg R5C ≤ 1 ∧
      oL B s.mem dstPtr i + oL B st.mem bPtr i =
        oL B st.mem aPtr i + s.reg R5C * B ^ i)
    (bound := fun _ => 29)
    (by dsimp only [R5I]; omega) (by decide)
    (by
      intro i s ⟨hreg, hframe, hvd, hcle, hsum⟩ hi hone_s hlt _
      have hi_lt : i < len := by rw [hreg lenReg hlr, hlen] at hlt; exact hlt
      have ha_s : s.reg aReg = aPtr := by rw [hreg aReg har, ha]
      have hb_s : s.reg bReg = bPtr := by rw [hreg bReg hbr, hb]
      have hd_s : s.reg dstReg = dstPtr := by rw [hreg dstReg hdr, hdst]
      have hz_s : s.reg RZ = 0 := by rw [hreg RZ (by decide), hz]
      have hB_s : s.reg R_B = B := by rw [hreg R_B (by decide), hBreg]
      have hmemA : s.mem (aPtr + i) = st.mem (aPtr + i) :=
        hframe (aPtr + i) (by rcases hdisjA with rfl | h | h <;> [right; left; right] <;> omega)
      have hmemB : s.mem (bPtr + i) = st.mem (bPtr + i) :=
        hframe (bPtr + i) (by rcases hdisjB with rfl | h | h <;> [right; left; right] <;> omega)
      set av := st.mem (aPtr + i)
      set bv := st.mem (bPtr + i)
      set bw := s.reg R5C
      have hav_lt : av < B := hva i hi_lt
      have hbv_lt : bv < B := hvb i hi_lt
      obtain ⟨t1, h1, hm1, hd1, hr1⟩ := eval_hSet (M := M) (dst := R50)
        (e := eX (eA (eR aReg) (eR R5I))) (st := s) (by decide)
        (by simp [eX, eA, eR, Expr.usesLt]; omega) hz_s
        ⟨by simp [eR, Expr.safe, ha_s]; omega, by simp [eR, Expr.safe, hi]; omega,
          by simp [eR, Expr.eval, ha_s, hi]; omega⟩
        (by simp [eX, eA, eR, Expr.eval, ha_s, hi, hmemA]; omega)
      have hd1' : t1.reg R50 = av := by rw [hd1]; simp [eX, eA, eR, Expr.eval, ha_s, hi, hmemA, av]
      have ht1_b : t1.reg bReg = bPtr := by rw [hr1 bReg (by omega) (by dsimp only [R50]; omega), hb_s]
      have ht1_i : t1.reg R5I = i := by rw [hr1 R5I (by decide) (by decide), hi]
      have ht1_bw : t1.reg R5C = bw := by rw [hr1 R5C (by decide) (by decide)]
      have ht1_z : t1.reg RZ = 0 := by rw [hr1 RZ (by decide) (by decide), hz_s]
      obtain ⟨t2, h2, hm2, hd2, hr2⟩ := eval_hSet (M := M) (dst := R51)
        (e := eA (eX (eA (eR bReg) (eR R5I))) (eR R5C)) (st := t1) (by decide)
        (by simp [eA, eX, eR, Expr.usesLt]; omega) ht1_z
        ⟨⟨by simp [eR, Expr.safe, ht1_b]; omega, by simp [eR, Expr.safe, ht1_i]; omega,
           by simp [eR, Expr.eval, ht1_b, ht1_i]; omega⟩,
         by simp [eR, Expr.safe, ht1_bw]; omega,
         by simp [eX, eA, eR, Expr.eval, ht1_b, ht1_i, hm1, hmemB, ht1_bw]; omega⟩
        (by simp [eA, eX, eR, Expr.eval, ht1_b, ht1_i, hm1, hmemB, ht1_bw]; omega)
      have hd2' : t2.reg R51 = bv + bw := by
        rw [hd2]; simp [eA, eX, eR, Expr.eval, ht1_b, ht1_i, hm1, hmemB, ht1_bw, bv, bw]
      have ht2_t0 : t2.reg R50 = av := by rw [hr2 R50 (by decide) (by decide), hd1']
      have ht2_d : t2.reg dstReg = dstPtr := by
        rw [hr2 dstReg (by omega) (by dsimp only [R51]; omega), hr1 dstReg (by omega) (by dsimp only [R50]; omega), hd_s]
      have ht2_i : t2.reg R5I = i := by rw [hr2 R5I (by decide) (by decide), ht1_i]
      have ht2_B : t2.reg R_B = B := by rw [hr2 R_B (by decide) (by decide), hr1 R_B (by decide) (by decide), hB_s]
      have ht2_z : t2.reg RZ = 0 := by rw [hr2 RZ (by decide) (by decide), ht1_z]
      have ht2_m : t2.mem = s.mem := by rw [hm2, hm1]
      have ht2_reg : ∀ r < 85, t2.reg r = st.reg r := fun r hr => by
        rw [hr2 r (by omega) (by dsimp only [R51]; omega), hr1 r (by omega) (by dsimp only [R50]; omega), hreg r hr]
      by_cases hcmp : av < bv + bw
      · obtain ⟨t3, h3, hm3, hr3⟩ := eval_hStore (M := M)
          (addr := eA (eR dstReg) (eR R5I))
          (val := eS (eA (eR R50) (eR R_B)) (eR R51)) (st := t2)
          (by simp [eA, eR, Expr.usesLt]; omega) (by simp [eS, eA, eR, Expr.usesLt]) ht2_z
          ⟨by simp [eR, Expr.safe, ht2_d]; omega, by simp [eR, Expr.safe, ht2_i]; omega,
            by simp [eR, Expr.eval, ht2_d, ht2_i]; omega⟩
          ⟨⟨by simp [eR, Expr.safe, ht2_t0]; omega, by simp [eR, Expr.safe, ht2_B]; omega,
             by simp [eR, Expr.eval, ht2_t0, ht2_B]; omega⟩,
           by simp [eR, Expr.safe, hd2']; omega,
           by simp [eA, eR, Expr.eval, ht2_t0, ht2_B, hd2']; omega,
           by simp [eA, eR, Expr.eval, ht2_t0, ht2_B]; omega⟩
        have h4 := Eval.const (M := M) R5C 1 t3
        set t4 : State := { t3 with reg := update t3.reg R5C (1 % M) }
        have hm4 : t4.mem = update s.mem (dstPtr + i) (av + B - (bv + bw)) := by
          simp only [t4, hm3, ht2_m, eA, eS, eR, Expr.eval, ht2_d, ht2_i, ht2_t0, ht2_B, hd2']
        refine ⟨t4, _ + (_ + (1 + (_ + 1))),
          Eval.seq h1 (Eval.seq h2 (Eval.ifLT_true (by rw [ht2_t0, hd2']; exact hcmp) (Eval.seq h3 h4))),
          by dsimp [Expr.cost, eA, eS, eX, eR]; omega,
          by simp [t4, hr3 R5I (by decide), ht2_i],
          by simp [t4, update_of_ne (show lenReg ≠ R5C by dsimp only [R5C]; omega),
               hr3 lenReg (by omega), ht2_reg lenReg hlr, hreg lenReg hlr],
          by simp [t4, hr3 RO (by decide), ht2_reg RO (by decide), hone],
          fun r hr => by
            simp only [update_of_ne (show r ≠ R5I by dsimp only [R5I]; omega),
              t4, update_of_ne (show r ≠ R5C by dsimp only [R5C]; omega),
              hr3 r (by omega), ht2_reg r hr],
          fun a ha => by
            rw [hm4, update_of_ne (by omega : a ≠ dstPtr + i)]
            exact hframe a (by omega),
          fun j hj => by
            rw [hm4]
            by_cases hji : j = i
            · subst hji; simp; omega
            · rw [update_of_ne (by omega : dstPtr + j ≠ dstPtr + i)]; exact hvd j (by omega),
          by simp [t4, Nat.mod_eq_of_lt (by omega : 1 < M)],
          ?_⟩
        simp only [update_of_ne (by decide : R5C ≠ R5I), t4, update_self,
          Nat.mod_eq_of_lt (by omega : 1 < M)]
        rw [oLS, oLS, oLS, pow_succ]
        have hcongr : oL B t4.mem dstPtr i = oL B s.mem dstPtr i := by
          apply oLC; intro j hj; rw [hm4, update_of_ne (by omega : dstPtr + j ≠ dstPtr + i)]
        have htop : t4.mem (dstPtr + i) = av + B - (bv + bw) := by rw [hm4]; simp
        rw [hcongr, htop]
        have hdigit : (av + B - (bv + bw)) + (bv + bw) = av + B := by omega
        calc oL B s.mem dstPtr i + (av + B - (bv + bw)) * B ^ i + (oL B st.mem bPtr i + bv * B ^ i)
            = (oL B s.mem dstPtr i + oL B st.mem bPtr i) +
                ((av + B - (bv + bw)) + bv) * B ^ i := by ring
          _ = (oL B st.mem aPtr i + bw * B ^ i) + ((av + B - (bv + bw)) + bv) * B ^ i := by rw [hsum]
          _ = oL B st.mem aPtr i + ((av + B - (bv + bw)) + (bv + bw)) * B ^ i := by ring
          _ = oL B st.mem aPtr i + (av + B) * B ^ i := by rw [hdigit]
          _ = oL B st.mem aPtr i + av * B ^ i + 1 * (B ^ i * B) := by ring
      · obtain ⟨t3, h3, hm3, hr3⟩ := eval_hStore (M := M)
          (addr := eA (eR dstReg) (eR R5I))
          (val := eS (eR R50) (eR R51)) (st := t2)
          (by simp [eA, eR, Expr.usesLt]; omega) (by simp [eS, eR, Expr.usesLt]) ht2_z
          ⟨by simp [eR, Expr.safe, ht2_d]; omega, by simp [eR, Expr.safe, ht2_i]; omega,
            by simp [eR, Expr.eval, ht2_d, ht2_i]; omega⟩
          ⟨by simp [eR, Expr.safe, ht2_t0]; omega, by simp [eR, Expr.safe, hd2']; omega,
            by simp [eR, Expr.eval, ht2_t0, hd2']; omega, by simp [eR, Expr.eval, ht2_t0]; omega⟩
        have h4 := Eval.const (M := M) R5C 0 t3
        set t4 : State := { t3 with reg := update t3.reg R5C (0 % M) }
        have hm4 : t4.mem = update s.mem (dstPtr + i) (av - (bv + bw)) := by
          simp only [t4, hm3, ht2_m, eA, eS, eR, Expr.eval, ht2_d, ht2_i, ht2_t0, hd2']
        refine ⟨t4, _ + (_ + (1 + (_ + 1) + 1)),
          Eval.seq h1 (Eval.seq h2 (Eval.ifLT_false (by rw [ht2_t0, hd2']; exact hcmp) (Eval.seq h3 h4))),
          by dsimp [Expr.cost, eA, eS, eX, eR]; omega,
          by simp [t4, hr3 R5I (by decide), ht2_i],
          by simp [t4, update_of_ne (show lenReg ≠ R5C by dsimp only [R5C]; omega),
               hr3 lenReg (by omega), ht2_reg lenReg hlr, hreg lenReg hlr],
          by simp [t4, hr3 RO (by decide), ht2_reg RO (by decide), hone],
          fun r hr => by
            simp only [update_of_ne (show r ≠ R5I by dsimp only [R5I]; omega),
              t4, update_of_ne (show r ≠ R5C by dsimp only [R5C]; omega),
              hr3 r (by omega), ht2_reg r hr],
          fun a ha => by
            rw [hm4, update_of_ne (by omega : a ≠ dstPtr + i)]
            exact hframe a (by omega),
          fun j hj => by
            rw [hm4]
            by_cases hji : j = i
            · subst hji; simp; omega
            · rw [update_of_ne (by omega : dstPtr + j ≠ dstPtr + i)]; exact hvd j (by omega),
          by simp [t4, Nat.mod_eq_of_lt (by omega : 0 < M)],
          ?_⟩
        simp only [update_of_ne (by decide : R5C ≠ R5I), t4, update_self,
          Nat.mod_eq_of_lt (by omega : 0 < M)]
        rw [oLS, oLS, oLS]
        have hcongr : oL B t4.mem dstPtr i = oL B s.mem dstPtr i := by
          apply oLC; intro j hj; rw [hm4, update_of_ne (by omega : dstPtr + j ≠ dstPtr + i)]
        have htop : t4.mem (dstPtr + i) = av - (bv + bw) := by rw [hm4]; simp
        rw [hcongr, htop]
        have hdigit : (av - (bv + bw)) + (bv + bw) = av := by omega
        calc oL B s.mem dstPtr i + (av - (bv + bw)) * B ^ i + (oL B st.mem bPtr i + bv * B ^ i)
            = (oL B s.mem dstPtr i + oL B st.mem bPtr i) + ((av - (bv + bw)) + bv) * B ^ i := by ring
          _ = (oL B st.mem aPtr i + bw * B ^ i) + ((av - (bv + bw)) + bv) * B ^ i := by rw [hsum]
          _ = oL B st.mem aPtr i + ((av - (bv + bw)) + (bv + bw)) * B ^ i := by ring
          _ = oL B st.mem aPtr i + av * B ^ i + 0 * B ^ (i + 1) := by rw [hdigit]; ring)
    (lo := 0) (hi := len) (st := s1) (Nat.zero_le _) (by omega)
    (by simp [s1, Nat.mod_eq_of_lt (by omega : 0 < M)])
    (by simp [s1, s0, update_of_ne (show lenReg ≠ R5I by dsimp only [R5I]; omega),
          update_of_ne (show lenReg ≠ R5C by dsimp only [R5C]; omega), hlen])
    (by simp [s1, s0, hone])
    ⟨fun r hr => by simp [s1, s0, update_of_ne (show r ≠ R5I by dsimp only [R5I]; omega),
       update_of_ne (show r ≠ R5C by dsimp only [R5C]; omega)],
     fun _ _ => rfl, fun _ hj => by omega,
     by simp [s1, s0, Nat.mod_eq_of_lt (by omega : 0 < M)],
     by simp [s1, s0, Nat.mod_eq_of_lt (by omega : 0 < M), ofLimbs_zero]⟩
  obtain ⟨s2, t2, h2, ht2, _, _, _, hreg2, hframe2, hvd2, hc2, hsum2⟩ := hloop
  have hc0 : s2.reg R5C = 0 := by
    by_contra hne
    have h1 : s2.reg R5C = 1 := by omega
    rw [h1, one_mul] at hsum2
    have hltA : oL B st.mem aPtr len < B ^ len := oLL (by omega) hva
    have hltD : oL B s2.mem dstPtr len < B ^ len := oLL (by omega) hvd2
    omega
  rw [hc0, zero_mul, Nat.add_zero] at hsum2
  refine ⟨s2, 1 + (1 + t2), Eval.seq he0 (Eval.seq he1 h2), ?_, hreg2, hframe2, hvd2, by omega⟩
  simp only [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul] at ht2; omega
def biAddMulSmallStmt (srcReg dstReg lenReg cReg carryReg : ℕ) : Stmt :=
  stmts [
    sConst carryReg 0,
    sConst R5I 0,
    whileInc R5I lenReg RO (stmts [
      hSet R50 (eA (eA (eX (eA (eR dstReg) (eR R5I)))
        (eM (eR cReg) (eX (eA (eR srcReg) (eR R5I))))) (eR carryReg)),
      hStore (eA (eR dstReg) (eR R5I)) (eQ (eR R50) (eR R_B)),
      hSet carryReg (eD (eR R50) (eR R_B))
    ])
  ]
lemma eval_biAddMulSmallStmt {M B srcReg dstReg lenReg cReg carryReg srcPtr dstPtr len c : ℕ} {st : State}
    (hB : 2 ≤ B) (hsr : srcReg < 85) (hdr : dstReg < 85) (hlr : lenReg < 85) (hcr_arg : cReg < 85) (hcr : carryReg ≤ 85)
    (hne1 : carryReg ≠ srcReg) (hne2 : carryReg ≠ dstReg) (hne3 : carryReg ≠ lenReg) (hne4 : carryReg ≠ cReg)
    (hne5 : carryReg ≠ RZ) (hne6 : carryReg ≠ RO) (hne7 : carryReg ≠ R_B)
    (hz : st.reg RZ = 0) (hone : st.reg RO = 1) (hBreg : st.reg R_B = B)
    (hsrc : st.reg srcReg = srcPtr) (hdst : st.reg dstReg = dstPtr) (hlen : st.reg lenReg = len) (hc : st.reg cReg = c)
    (hdisj : srcPtr = dstPtr ∨ srcPtr + len ≤ dstPtr ∨ dstPtr + len ≤ srcPtr)
    (hvs : VL B st.mem srcPtr len) (hvd0 : VL B st.mem dstPtr len)
    (hM : (c + 2) * B + 2 < M) (haddrM : max (srcPtr + len) (dstPtr + len) + 2 < M) :
    ∃ st' t, Eval M (biAddMulSmallStmt srcReg dstReg lenReg cReg carryReg) st st' t ∧
      t ≤ 30 * len + 6 ∧
      (∀ r < 85, r ≠ carryReg → st'.reg r = st.reg r) ∧
      (∀ a, a < dstPtr ∨ dstPtr + len ≤ a → st'.mem a = st.mem a) ∧
      VL B st'.mem dstPtr len ∧
      st'.reg carryReg ≤ c ∧
      oL B st'.mem dstPtr len + st'.reg carryReg * B ^ len =
        oL B st.mem dstPtr len + c * oL B st.mem srcPtr len := by
  have he0 := Eval.const (M := M) carryReg 0 st
  set s0 : State := { st with reg := update st.reg carryReg (0 % M) }
  have he1 := Eval.const (M := M) R5I 0 s0
  set s1 : State := { s0 with reg := update s0.reg R5I (0 % M) }
  have hloop := eval_whileInc (M := M) (idx := R5I) (stop := lenReg) (rOne := RO)
    (body := stmts [
      hSet R50 (eA (eA (eX (eA (eR dstReg) (eR R5I)))
        (eM (eR cReg) (eX (eA (eR srcReg) (eR R5I))))) (eR carryReg)),
      hStore (eA (eR dstReg) (eR R5I)) (eQ (eR R50) (eR R_B)),
      hSet carryReg (eD (eR R50) (eR R_B))
    ])
    (Inv := fun i s =>
      (∀ r < 85, r ≠ carryReg → s.reg r = st.reg r) ∧
      (∀ a, a < dstPtr ∨ dstPtr + i ≤ a → s.mem a = st.mem a) ∧
      VL B s.mem dstPtr i ∧
      s.reg carryReg ≤ c ∧
      oL B s.mem dstPtr i + s.reg carryReg * B ^ i =
        oL B st.mem dstPtr i + c * oL B st.mem srcPtr i)
    (bound := fun _ => 27)
    (by dsimp only [R5I]; omega) (by decide)
    (by
      intro i s ⟨hreg, hframe, hvd, hcle, hsum⟩ hi hone_s hlt _
      have hi_lt : i < len := by rw [hreg lenReg hlr (Ne.symm hne3), hlen] at hlt; exact hlt
      have hs_s : s.reg srcReg = srcPtr := by rw [hreg srcReg hsr (Ne.symm hne1), hsrc]
      have hd_s : s.reg dstReg = dstPtr := by rw [hreg dstReg hdr (Ne.symm hne2), hdst]
      have hc_s : s.reg cReg = c := by rw [hreg cReg hcr_arg (Ne.symm hne4), hc]
      have hz_s : s.reg RZ = 0 := by rw [hreg RZ (by decide) (Ne.symm hne5), hz]
      have hB_s : s.reg R_B = B := by rw [hreg R_B (by decide) (Ne.symm hne7), hBreg]
      have hmemS : s.mem (srcPtr + i) = st.mem (srcPtr + i) :=
        hframe (srcPtr + i) (by rcases hdisj with rfl | h | h <;> [right; left; right] <;> omega)
      have hmemD : s.mem (dstPtr + i) = st.mem (dstPtr + i) := hframe (dstPtr + i) (by right; omega)
      set sv := st.mem (srcPtr + i)
      set dv := st.mem (dstPtr + i)
      set cv := s.reg carryReg
      have hsv_lt : sv < B := hvs i hi_lt
      have hdv_lt : dv < B := hvd0 i hi_lt
      have hcs_lt : c * sv ≤ c * (B - 1) := Nat.mul_le_mul_left c (by omega)
      have htot_le : dv + c * sv + cv ≤ (c + 1) * B - 1 := by
        have h1 : c * (B - 1) + c = c * B := by
          have : c * (B - 1) + c * 1 = c * (B - 1 + 1) := (Nat.mul_add _ _ _).symm
          rw [mul_one, Nat.sub_add_cancel (by omega : 1 ≤ B)] at this; exact this
        have h2 : (c + 1) * B = c * B + B := by rw [add_mul, one_mul]
        omega
      have hB_exp : (c + 2) * B = (c + 1) * B + B := by ring
      have hcM : c < M := by
        have : c * 1 ≤ c * B := Nat.mul_le_mul_left c (by omega)
        have : (c + 2) * B = c * B + 2 * B := by rw [add_mul]
        omega
      have hBM : B < M := by
        have : 2 * B ≤ (c + 2) * B := Nat.mul_le_mul_right B (by omega)
        omega
      have htotM : dv + c * sv + cv < M := by omega
      obtain ⟨t1, h1, hm1, hd1, hr1⟩ := eval_hSet (M := M) (dst := R50)
        (e := eA (eA (eX (eA (eR dstReg) (eR R5I)))
          (eM (eR cReg) (eX (eA (eR srcReg) (eR R5I))))) (eR carryReg))
        (st := s) (by decide)
        (by simp [eA, eM, eX, eR, Expr.usesLt]; omega) hz_s
        ⟨⟨⟨by simp [eR, Expr.safe, hd_s]; omega, by simp [eR, Expr.safe, hi]; omega,
            by simp [eR, Expr.eval, hd_s, hi]; omega⟩,
          ⟨by simp [eR, Expr.safe, hc_s]; omega,
            ⟨by simp [eR, Expr.safe, hs_s]; omega, by simp [eR, Expr.safe, hi]; omega,
              by simp [eR, Expr.eval, hs_s, hi]; omega⟩,
            by simp only [eX, eA, eR, Expr.eval, hc_s, hs_s, hi, hmemS]; change c * sv < M; omega⟩,
          by simp only [eM, eX, eA, eR, Expr.eval, hd_s, hc_s, hs_s, hi, hmemD, hmemS]; change dv + c * sv < M; omega⟩,
         by simp [eR, Expr.safe]; omega,
         by simp only [eA, eM, eX, eR, Expr.eval, hd_s, hc_s, hs_s, hi, hmemD, hmemS]; change dv + c * sv + cv < M; omega⟩
        (by simp only [eA, eM, eX, eR, Expr.eval, hd_s, hc_s, hs_s, hi, hmemD, hmemS]; change dv + c * sv + cv < M; omega)
      have hd1' : t1.reg R50 = dv + c * sv + cv := by
        rw [hd1]; simp only [eA, eM, eX, eR, Expr.eval, hd_s, hc_s, hs_s, hi, hmemD, hmemS, dv, sv, cv]
      have ht1_d : t1.reg dstReg = dstPtr := by rw [hr1 dstReg (by omega) (by dsimp only [R50]; omega), hd_s]
      have ht1_i : t1.reg R5I = i := by rw [hr1 R5I (by decide) (by decide), hi]
      have ht1_B : t1.reg R_B = B := by rw [hr1 R_B (by decide) (by decide), hB_s]
      have ht1_z : t1.reg RZ = 0 := by rw [hr1 RZ (by decide) (by decide), hz_s]
      obtain ⟨t2, h2, hm2, hr2⟩ := eval_hStore (M := M)
        (addr := eA (eR dstReg) (eR R5I)) (val := eQ (eR R50) (eR R_B)) (st := t1)
        (by simp [eA, eR, Expr.usesLt]; omega) (by simp [eQ, eR, Expr.usesLt]) ht1_z
        ⟨by simp [eR, Expr.safe, ht1_d]; omega, by simp [eR, Expr.safe, ht1_i]; omega,
          by simp [eR, Expr.eval, ht1_d, ht1_i]; omega⟩
        ⟨by simp [eR, Expr.safe, hd1', htotM], by simp [eR, Expr.safe, ht1_B, hBM]⟩
      have hm2' : t2.mem = update s.mem (dstPtr + i) ((dv + c * sv + cv) % B) := by
        rw [hm2, hm1]; simp [eA, eQ, eR, Expr.eval, ht1_d, ht1_i, hd1', ht1_B]
      have ht2_t0 : t2.reg R50 = dv + c * sv + cv := by rw [hr2 R50 (by decide), hd1']
      have ht2_B : t2.reg R_B = B := by rw [hr2 R_B (by decide), ht1_B]
      have ht2_z : t2.reg RZ = 0 := by rw [hr2 RZ (by decide), ht1_z]
      obtain ⟨t3, h3, hm3, hd3, hr3⟩ := eval_hSet (M := M) (dst := carryReg)
        (e := eD (eR R50) (eR R_B)) (st := t2) (by omega)
        (by simp [eD, eR, Expr.usesLt]) ht2_z
        ⟨by simp [eR, Expr.safe, ht2_t0, htotM], by simp [eR, Expr.safe, ht2_B, hBM]⟩
        (by simp only [eD, eR, Expr.eval, ht2_t0, ht2_B]; exact lt_of_le_of_lt (Nat.div_le_self _ _) htotM)
      have hd3' : t3.reg carryReg = (dv + c * sv + cv) / B := by
        rw [hd3]; simp [eD, eR, Expr.eval, ht2_t0, ht2_B]
      have hdiv_le : (dv + c * sv + cv) / B ≤ c := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega), mul_comm B c]
        have : c * B + (B - 1) = (c + 1) * B - 1 := by rw [add_mul, one_mul]; omega
        omega
      have hmod_lt : (dv + c * sv + cv) % B < B := Nat.mod_lt _ (by omega)
      have hdm : (dv + c * sv + cv) % B + ((dv + c * sv + cv) / B) * B = dv + c * sv + cv := by
        rw [mul_comm ((dv + c * sv + cv) / B) B]; exact Nat.mod_add_div _ _
      have ht3_m : t3.mem = update s.mem (dstPtr + i) ((dv + c * sv + cv) % B) := by rw [hm3, hm2']
      have ht3_reg : ∀ r < 87, r ≠ carryReg → t3.reg r = s.reg r := fun r hr hne => by
        rw [hr3 r (by omega) hne, hr2 r (by omega), hr1 r (by omega) (by dsimp only [R50]; omega)]
      refine ⟨t3, _ + (_ + _), Eval.seq h1 (Eval.seq h2 h3),
        by dsimp [Expr.cost, eA, eM, eX, eQ, eD, eR]; omega,
        by rw [ht3_reg R5I (by decide) (by dsimp only [R5I]; omega), hi],
        by rw [ht3_reg lenReg (by omega) (Ne.symm hne3)],
        by rw [ht3_reg RO (by decide) (Ne.symm hne6), hone_s],
        fun r hr hne => by
          simp only [update_of_ne (show r ≠ R5I by dsimp only [R5I]; omega)]
          rw [ht3_reg r (by omega) hne, hreg r hr hne],
        fun a ha => by
          rw [ht3_m, update_of_ne (by omega : a ≠ dstPtr + i)]
          exact hframe a (by omega),
        fun j hj => by
          rw [ht3_m]
          by_cases hji : j = i
          · subst hji; simpa using hmod_lt
          · rw [update_of_ne (by omega : dstPtr + j ≠ dstPtr + i)]; exact hvd j (by omega),
        by simp only [update_of_ne (show carryReg ≠ R5I by dsimp only [R5I]; omega), hd3']; exact hdiv_le,
        ?_⟩
      simp only [update_of_ne (show carryReg ≠ R5I by dsimp only [R5I]; omega), hd3']
      rw [oLS, oLS, oLS, pow_succ]
      have hcongr : oL B t3.mem dstPtr i = oL B s.mem dstPtr i := by
        apply oLC; intro j hj; rw [ht3_m, update_of_ne (by omega : dstPtr + j ≠ dstPtr + i)]
      have htop_eq : t3.mem (dstPtr + i) = (dv + c * sv + cv) % B := by rw [ht3_m]; simp
      rw [hcongr, htop_eq]
      calc oL B s.mem dstPtr i + (dv + c * sv + cv) % B * B ^ i + (dv + c * sv + cv) / B * (B ^ i * B)
          = oL B s.mem dstPtr i + ((dv + c * sv + cv) % B + (dv + c * sv + cv) / B * B) * B ^ i := by ring
        _ = oL B s.mem dstPtr i + (dv + c * sv + cv) * B ^ i := by rw [hdm]
        _ = (oL B s.mem dstPtr i + cv * B ^ i) + dv * B ^ i + c * sv * B ^ i := by ring
        _ = oL B st.mem dstPtr i + dv * B ^ i + c * (oL B st.mem srcPtr i + sv * B ^ i) := by
            rw [hsum]; ring)
    (lo := 0) (hi := len) (st := s1) (Nat.zero_le _) (by omega)
    (by simp [s1, Nat.mod_eq_of_lt (by omega : 0 < M)])
    (by simp [s1, s0, update_of_ne (show lenReg ≠ R5I by dsimp only [R5I]; omega),
          update_of_ne (Ne.symm hne3), hlen])
    (by simp [s1, s0, update_of_ne (Ne.symm hne6), hone])
    ⟨fun r hr hne => by simp [s1, s0, update_of_ne (show r ≠ R5I by dsimp only [R5I]; omega),
       update_of_ne hne],
     fun _ _ => rfl, fun _ hj => by omega,
     by simp [s1, s0, update_of_ne (show carryReg ≠ R5I by dsimp only [R5I]; omega),
       Nat.mod_eq_of_lt (by omega : 0 < M)],
     by simp [s1, s0, update_of_ne (show carryReg ≠ R5I by dsimp only [R5I]; omega),
       Nat.mod_eq_of_lt (by omega : 0 < M), ofLimbs_zero]⟩
  obtain ⟨s2, t2, h2, ht2, _, _, _, hreg2, hframe2, hvd2, hc2, hsum2⟩ := hloop
  refine ⟨s2, 1 + (1 + t2), Eval.seq he0 (Eval.seq he1 h2), ?_, hreg2, hframe2, hvd2, hc2, hsum2⟩
  simp only [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul] at ht2; omega
def biDivSmallStmt (bufReg lenReg dReg : ℕ) : Stmt :=
  stmts [
    sConst R5C 0,
    sConst R5I 0,
    whileInc R5I lenReg RO (stmts [
      hSet R51 (eS (eS (eR lenReg) (eC 1)) (eR R5I)),
      hSet R50 (eA (eM (eR R5C) (eR R_B)) (eX (eA (eR bufReg) (eR R51)))),
      hStore (eA (eR bufReg) (eR R51)) (eD (eR R50) (eR dReg)),
      hSet R5C (eQ (eR R50) (eR dReg))
    ])
  ]
lemma eval_biDivSmallStmt {M B bufReg lenReg dReg bufPtr len d : ℕ} {st : State}
    (hB : 2 ≤ B) (hd_pos : 1 ≤ d) (hbr : bufReg < 85) (hlr : lenReg < 85) (hdr : dReg < 85)
    (hz : st.reg RZ = 0) (hone : st.reg RO = 1) (hBreg : st.reg R_B = B)
    (hbuf : st.reg bufReg = bufPtr) (hlen : st.reg lenReg = len) (hd : st.reg dReg = d)
    (hv : VL B st.mem bufPtr len)
    (hdvd : d ∣ oL B st.mem bufPtr len)
    (hM : (d + 1) * B + 2 < M) (haddrM : bufPtr + len + 2 < M) :
    ∃ st' t, Eval M (biDivSmallStmt bufReg lenReg dReg) st st' t ∧
      t ≤ 36 * len + 6 ∧
      (∀ r < 85, st'.reg r = st.reg r) ∧
      (∀ a, a < bufPtr ∨ bufPtr + len ≤ a → st'.mem a = st.mem a) ∧
      VL B st'.mem bufPtr len ∧
      oL B st'.mem bufPtr len = oL B st.mem bufPtr len / d := by
  have he0 := Eval.const (M := M) R5C 0 st
  set s0 : State := { st with reg := update st.reg R5C (0 % M) }
  have he1 := Eval.const (M := M) R5I 0 s0
  set s1 : State := { s0 with reg := update s0.reg R5I (0 % M) }
  have hloop := eval_whileInc (M := M) (idx := R5I) (stop := lenReg) (rOne := RO)
    (body := stmts [
      hSet R51 (eS (eS (eR lenReg) (eC 1)) (eR R5I)),
      hSet R50 (eA (eM (eR R5C) (eR R_B)) (eX (eA (eR bufReg) (eR R51)))),
      hStore (eA (eR bufReg) (eR R51)) (eD (eR R50) (eR dReg)),
      hSet R5C (eQ (eR R50) (eR dReg))
    ])
    (Inv := fun i s =>
      (∀ r < 85, s.reg r = st.reg r) ∧
      (∀ a, a < bufPtr + (len - i) ∨ bufPtr + len ≤ a → s.mem a = st.mem a) ∧
      (∀ j, len - i ≤ j → j < len → s.mem (bufPtr + j) < B) ∧
      s.reg R5C < d ∧
      d * oL B s.mem (bufPtr + (len - i)) i + s.reg R5C =
        oL B st.mem (bufPtr + (len - i)) i)
    (bound := fun _ => 33)
    (by dsimp only [R5I]; omega) (by decide)
    (by
      intro i s ⟨hreg, hframe, hvd, hrem_lt, heq_top⟩ hi hone_s hlt _
      have hi_lt : i < len := by rw [hreg lenReg hlr, hlen] at hlt; exact hlt
      have hb_s : s.reg bufReg = bufPtr := by rw [hreg bufReg hbr, hbuf]
      have hl_s : s.reg lenReg = len := by rw [hreg lenReg hlr, hlen]
      have hd_s : s.reg dReg = d := by rw [hreg dReg hdr, hd]
      have hz_s : s.reg RZ = 0 := by rw [hreg RZ (by decide), hz]
      have hB_s : s.reg R_B = B := by rw [hreg R_B (by decide), hBreg]
      set pos := len - 1 - i
      have hpos_eq : len - (i + 1) = pos := by omega
      have hpos_succ : pos + 1 = len - i := by omega
      have hmem_pos : s.mem (bufPtr + pos) = st.mem (bufPtr + pos) := hframe (bufPtr + pos) (by left; omega)
      set dv := st.mem (bufPtr + pos)
      set rem := s.reg R5C
      have hdv_lt : dv < B := hv pos (by omega)
      have hrb_lt : rem * B + dv < d * B := by
        have h1 : rem * B ≤ (d - 1) * B := Nat.mul_le_mul_right B (by omega)
        have h2 : (d - 1) * B + B = d * B := by
          have := (Nat.add_mul (d - 1) 1 B).symm
          rw [one_mul, Nat.sub_add_cancel hd_pos] at this; exact this
        omega
      have hdB_exp : (d + 1) * B = d * B + B := by rw [add_mul, one_mul]
      have hdM : d < M := by
        have : d * 1 ≤ d * B := Nat.mul_le_mul_left d (by omega)
        omega
      have hBM : B < M := by omega
      have hrbM : rem * B + dv < M := by omega
      obtain ⟨t1, h1, hm1, hd1, hr1⟩ := eval_hSet (M := M) (dst := R51)
        (e := eS (eS (eR lenReg) (eC 1)) (eR R5I)) (st := s) (by decide)
        (by simp [eS, eR, eC, Expr.usesLt]; omega) hz_s
        ⟨⟨by simp [eR, Expr.safe, hl_s]; omega, by simp [eC, Expr.safe]; omega,
           by simp [eR, eC, Expr.eval, hl_s]; omega, by simp [eR, Expr.eval, hl_s]; omega⟩,
         by simp [eR, Expr.safe, hi]; omega,
         by simp [eS, eR, eC, Expr.eval, hl_s, hi]; omega,
         by simp [eS, eR, eC, Expr.eval, hl_s]; omega⟩
        (by simp [eS, eR, eC, Expr.eval, hl_s, hi]; omega)
      have hd1' : t1.reg R51 = pos := by rw [hd1]; simp [eS, eR, eC, Expr.eval, hl_s, hi, pos]
      have ht1_reg : ∀ r < 88, t1.reg r = s.reg r := fun r hr => hr1 r (by omega) (by dsimp only [R51]; omega)
      obtain ⟨t2, h2, hm2, hd2, hr2⟩ := eval_hSet (M := M) (dst := R50)
        (e := eA (eM (eR R5C) (eR R_B)) (eX (eA (eR bufReg) (eR R51))))
        (st := t1) (by decide)
        (by simp [eA, eM, eX, eR, Expr.usesLt]; omega)
        (by rw [ht1_reg RZ (by decide), hz_s])
        ⟨⟨by simp [eR, Expr.safe, ht1_reg R5C (by decide)]; omega,
          by simp [eR, Expr.safe, ht1_reg R_B (by decide), hB_s, hBM],
          by simp only [eR, Expr.eval, ht1_reg R5C (by decide), ht1_reg R_B (by decide), hB_s]; change rem * B < M; omega⟩,
         ⟨by simp [eR, Expr.safe, ht1_reg bufReg (by omega), hb_s]; omega,
          by simp [eR, Expr.safe, hd1']; omega,
          by simp [eR, Expr.eval, ht1_reg bufReg (by omega), hb_s, hd1']; omega⟩,
         by simp only [eM, eX, eA, eR, Expr.eval, ht1_reg R5C (by decide),
              ht1_reg R_B (by decide), hB_s, ht1_reg bufReg (by omega), hb_s, hd1', hm1, hmem_pos]; change rem * B + dv < M; omega⟩
        (by simp only [eA, eM, eX, eR, Expr.eval, ht1_reg R5C (by decide),
              ht1_reg R_B (by decide), hB_s, ht1_reg bufReg (by omega), hb_s, hd1', hm1, hmem_pos]; change rem * B + dv < M; omega)
      have hd2' : t2.reg R50 = rem * B + dv := by
        rw [hd2]; simp only [eA, eM, eX, eR, Expr.eval, ht1_reg R5C (by decide),
          ht1_reg R_B (by decide), hB_s, ht1_reg bufReg (by omega), hb_s, hd1', hm1, hmem_pos, rem, dv]
      have ht2_t1 : t2.reg R51 = pos := by rw [hr2 R51 (by decide) (by decide), hd1']
      have ht2_b : t2.reg bufReg = bufPtr := by rw [hr2 bufReg (by omega) (by dsimp only [R50]; omega), ht1_reg bufReg (by omega), hb_s]
      have ht2_d : t2.reg dReg = d := by rw [hr2 dReg (by omega) (by dsimp only [R50]; omega), ht1_reg dReg (by omega), hd_s]
      have ht2_z : t2.reg RZ = 0 := by rw [hr2 RZ (by decide) (by decide), ht1_reg RZ (by decide), hz_s]
      obtain ⟨t3, h3, hm3, hr3⟩ := eval_hStore (M := M)
        (addr := eA (eR bufReg) (eR R51)) (val := eD (eR R50) (eR dReg)) (st := t2)
        (by simp [eA, eR, Expr.usesLt]; omega) (by simp [eD, eR, Expr.usesLt]; omega) ht2_z
        ⟨by simp [eR, Expr.safe, ht2_b]; omega, by simp [eR, Expr.safe, ht2_t1]; omega,
          by simp [eR, Expr.eval, ht2_b, ht2_t1]; omega⟩
        ⟨by simp [eR, Expr.safe, hd2', hrbM], by simp [eR, Expr.safe, ht2_d, hdM]⟩
      have hm3' : t3.mem = update s.mem (bufPtr + pos) ((rem * B + dv) / d) := by
        rw [hm3, hm2, hm1]; simp [eA, eD, eR, Expr.eval, ht2_b, ht2_t1, hd2', ht2_d]
      have ht3_t0 : t3.reg R50 = rem * B + dv := by rw [hr3 R50 (by decide), hd2']
      have ht3_d : t3.reg dReg = d := by rw [hr3 dReg (by omega), ht2_d]
      have ht3_z : t3.reg RZ = 0 := by rw [hr3 RZ (by decide), ht2_z]
      obtain ⟨t4, h4, hm4, hd4, hr4⟩ := eval_hSet (M := M) (dst := R5C)
        (e := eQ (eR R50) (eR dReg)) (st := t3) (by decide)
        (by simp [eQ, eR, Expr.usesLt]; omega) ht3_z
        ⟨by simp [eR, Expr.safe, ht3_t0, hrbM], by simp [eR, Expr.safe, ht3_d, hdM]⟩
        (by simp only [eQ, eR, Expr.eval, ht3_t0, ht3_d]; exact lt_trans (Nat.mod_lt _ (by omega)) hdM)
      have hd4' : t4.reg R5C = (rem * B + dv) % d := by
        rw [hd4]; simp [eQ, eR, Expr.eval, ht3_t0, ht3_d]
      have ht4_m : t4.mem = update s.mem (bufPtr + pos) ((rem * B + dv) / d) := by rw [hm4, hm3']
      have ht4_reg85 : ∀ r < 85, t4.reg r = st.reg r := fun r hr => by
        rw [hr4 r (by omega) (by dsimp only [R5C]; omega), hr3 r (by omega),
          hr2 r (by omega) (by dsimp only [R50]; omega), ht1_reg r (by omega), hreg r hr]
      have hq_lt_B : (rem * B + dv) / d < B := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [mul_comm B d]; exact hrb_lt
      have hdm : d * ((rem * B + dv) / d) + (rem * B + dv) % d = rem * B + dv := Nat.div_add_mod _ _
      refine ⟨t4, _ + (_ + (_ + _)), Eval.seq h1 (Eval.seq h2 (Eval.seq h3 h4)),
        by dsimp [Expr.cost, eS, eA, eM, eX, eD, eQ, eR, eC]; omega,
        by rw [hr4 R5I (by decide) (by decide), hr3 R5I (by decide),
             hr2 R5I (by decide) (by decide), ht1_reg R5I (by decide), hi],
        by rw [ht4_reg85 lenReg hlr, hreg lenReg hlr],
        by rw [ht4_reg85 RO (by decide), hone],
        fun r hr => by
          simp only [update_of_ne (show r ≠ R5I by dsimp only [R5I]; omega), ht4_reg85 r hr],
        fun a ha => by
          rw [ht4_m, update_of_ne (by omega : a ≠ bufPtr + pos)]
          exact hframe a (by omega),
        fun j hj1 hj2 => by
          rw [ht4_m]
          by_cases hjp : j = pos
          · subst hjp; simpa using hq_lt_B
          · rw [update_of_ne (by omega : bufPtr + j ≠ bufPtr + pos)]; exact hvd j (by omega) hj2,
        by simp only [update_of_ne (by decide : R5C ≠ R5I), hd4']; exact Nat.mod_lt _ (by omega),
        ?_⟩
      simp only [update_of_ne (by decide : R5C ≠ R5I), hd4']
      rw [hpos_eq]
      have hsplit1 : oL B t4.mem (bufPtr + pos) (i + 1) =
          t4.mem (bufPtr + pos) + oL B t4.mem (bufPtr + (len - i)) i * B := by
        rw [show i + 1 = 1 + i by omega, ofLimbs_add, ofLimbs_one, pow_one,
          show bufPtr + pos + 1 = bufPtr + (len - i) by omega]
      have hsplit2 : oL B st.mem (bufPtr + pos) (i + 1) =
          dv + oL B st.mem (bufPtr + (len - i)) i * B := by
        rw [show i + 1 = 1 + i by omega, ofLimbs_add, ofLimbs_one, pow_one,
          show bufPtr + pos + 1 = bufPtr + (len - i) by omega]
      have hcongr : oL B t4.mem (bufPtr + (len - i)) i = oL B s.mem (bufPtr + (len - i)) i := by
        apply oLC; intro j hj
        rw [ht4_m, update_of_ne (by omega : bufPtr + (len - i) + j ≠ bufPtr + pos)]
      have htop_t4 : t4.mem (bufPtr + pos) = (rem * B + dv) / d := by rw [ht4_m]; simp
      rw [hsplit1, hsplit2, hcongr, htop_t4]
      calc d * ((rem * B + dv) / d + oL B s.mem (bufPtr + (len - i)) i * B) + (rem * B + dv) % d
          = (d * ((rem * B + dv) / d) + (rem * B + dv) % d) + (d * oL B s.mem (bufPtr + (len - i)) i) * B := by ring
        _ = (rem * B + dv) + (d * oL B s.mem (bufPtr + (len - i)) i) * B := by rw [hdm]
        _ = dv + (d * oL B s.mem (bufPtr + (len - i)) i + rem) * B := by ring
        _ = dv + oL B st.mem (bufPtr + (len - i)) i * B := by rw [heq_top])
    (lo := 0) (hi := len) (st := s1) (Nat.zero_le _) (by omega)
    (by simp [s1, Nat.mod_eq_of_lt (by omega : 0 < M)])
    (by simp [s1, s0, update_of_ne (show lenReg ≠ R5I by dsimp only [R5I]; omega),
          update_of_ne (show lenReg ≠ R5C by dsimp only [R5C]; omega), hlen])
    (by simp [s1, s0, hone])
    ⟨fun r hr => by simp [s1, s0, update_of_ne (show r ≠ R5I by dsimp only [R5I]; omega),
       update_of_ne (show r ≠ R5C by dsimp only [R5C]; omega)],
     fun _ _ => rfl, fun _ hj1 hj2 => by omega,
     by simp [s1, s0, Nat.mod_eq_of_lt (by omega : 0 < M)]; omega,
     by simp [s1, s0, Nat.mod_eq_of_lt (by omega : 0 < M), ofLimbs_zero]⟩
  obtain ⟨s2, t2, h2, ht2, _, _, _, hreg2, hframe2, hvd2, hrem2, heq2⟩ := hloop
  simp only [Nat.sub_self, Nat.add_zero] at hframe2 hvd2 heq2
  have hrem0 : s2.reg R5C = 0 := by
    obtain ⟨q, hq⟩ := hdvd
    have hmod : (d * oL B s2.mem bufPtr len + s2.reg R5C) % d = 0 := by
      rw [heq2, hq, Nat.mul_mod_right]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem2] at hmod
    exact hmod
  rw [hrem0, Nat.add_zero] at heq2
  refine ⟨s2, 1 + (1 + t2), Eval.seq he0 (Eval.seq he1 h2), ?_, hreg2, hframe2,
    fun j hj => hvd2 j (Nat.zero_le _) hj, ?_⟩
  · simp only [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul] at ht2; omega
  · rw [← heq2, Nat.mul_div_cancel_left _ (by omega)]
def biAddWordStmt (dstReg startReg lenReg valReg : ℕ) : Stmt :=
  stmts [
    hSet R5C (eR valReg),
    hSet R5I (eR startReg),
    whileInc R5I lenReg RO (stmts [
      hSet R50 (eA (eX (eA (eR dstReg) (eR R5I))) (eR R5C)),
      hStore (eA (eR dstReg) (eR R5I)) (eQ (eR R50) (eR R_B)),
      hSet R5C (eD (eR R50) (eR R_B))
    ])
  ]
lemma eval_biAddWordStmt {M B dstReg startReg lenReg valReg dstPtr start len val : ℕ} {st : State}
    (hB : 2 ≤ B) (hdr : dstReg < 85) (hsr : startReg < 85) (hlr : lenReg < 85) (hvr : valReg < 85)
    (hz : st.reg RZ = 0) (hone : st.reg RO = 1) (hBreg : st.reg R_B = B)
    (hdst : st.reg dstReg = dstPtr) (hstart : st.reg startReg = start)
    (hlen : st.reg lenReg = len) (hval : st.reg valReg = val)
    (hsle : start ≤ len) (hvd0 : VL B st.mem dstPtr len)
    (hno_ovf : oL B st.mem dstPtr len + val * B ^ start < B ^ len)
    (hM : val + B + 2 < M) (haddrM : dstPtr + len + 2 < M) :
    ∃ st' t, Eval M (biAddWordStmt dstReg startReg lenReg valReg) st st' t ∧
      t ≤ 26 * (len - start) + 10 ∧
      (∀ r < 85, st'.reg r = st.reg r) ∧
      (∀ a, a < dstPtr + start ∨ dstPtr + len ≤ a → st'.mem a = st.mem a) ∧
      VL B st'.mem dstPtr len ∧
      oL B st'.mem dstPtr len = oL B st.mem dstPtr len + val * B ^ start := by
  obtain ⟨s0, h0, hm0, hd0, hr0⟩ := eval_hSet (M := M) (dst := R5C) (e := eR valReg) (st := st)
    (by decide) (by simp [eR, Expr.usesLt]; omega) hz
    (by simp [eR, Expr.safe, hval]; omega) (by simp [eR, Expr.eval, hval]; omega)
  have hd0' : s0.reg R5C = val := by rw [hd0]; simp [eR, Expr.eval, hval]
  have hs0_sr : s0.reg startReg = start := by rw [hr0 startReg (by omega) (by dsimp only [R5C]; omega), hstart]
  obtain ⟨s1, h1, hm1, hd1, hr1⟩ := eval_hSet (M := M) (dst := R5I) (e := eR startReg) (st := s0)
    (by decide) (by simp [eR, Expr.usesLt]; omega)
    (by rw [hr0 RZ (by decide) (by decide), hz])
    (by simp [eR, Expr.safe, hs0_sr]; omega) (by simp [eR, Expr.eval, hs0_sr]; omega)
  have hd1' : s1.reg R5I = start := by rw [hd1]; simp [eR, Expr.eval, hs0_sr]
  have hloop := eval_whileInc (M := M) (idx := R5I) (stop := lenReg) (rOne := RO)
    (body := stmts [
      hSet R50 (eA (eX (eA (eR dstReg) (eR R5I))) (eR R5C)),
      hStore (eA (eR dstReg) (eR R5I)) (eQ (eR R50) (eR R_B)),
      hSet R5C (eD (eR R50) (eR R_B))
    ])
    (Inv := fun i s =>
      start ≤ i ∧
      (∀ r < 85, s.reg r = st.reg r) ∧
      (∀ a, a < dstPtr + start ∨ dstPtr + i ≤ a → s.mem a = st.mem a) ∧
      VL B s.mem dstPtr i ∧
      s.reg R5C ≤ max val 1 ∧
      oL B s.mem dstPtr i + s.reg R5C * B ^ i =
        oL B st.mem dstPtr i + val * B ^ start)
    (bound := fun _ => 23)
    (by dsimp only [R5I]; omega) (by decide)
    (by
      intro i s ⟨hsi, hreg, hframe, hvd, hcle, hsum⟩ hi hone_s hlt _
      have hi_lt : i < len := by rw [hreg lenReg hlr, hlen] at hlt; exact hlt
      have hd_s : s.reg dstReg = dstPtr := by rw [hreg dstReg hdr, hdst]
      have hz_s : s.reg RZ = 0 := by rw [hreg RZ (by decide), hz]
      have hB_s : s.reg R_B = B := by rw [hreg R_B (by decide), hBreg]
      have hmemD : s.mem (dstPtr + i) = st.mem (dstPtr + i) := hframe (dstPtr + i) (by right; omega)
      set dv := st.mem (dstPtr + i)
      set cv := s.reg R5C
      have hdv_lt : dv < B := hvd0 i hi_lt
      obtain ⟨t1, h1, hm1', hd1t, hr1'⟩ := eval_hSet (M := M) (dst := R50)
        (e := eA (eX (eA (eR dstReg) (eR R5I))) (eR R5C)) (st := s) (by decide)
        (by simp [eA, eX, eR, Expr.usesLt]; omega) hz_s
        ⟨⟨by simp [eR, Expr.safe, hd_s]; omega, by simp [eR, Expr.safe, hi]; omega,
           by simp [eR, Expr.eval, hd_s, hi]; omega⟩,
         by simp [eR, Expr.safe]; omega,
         by simp [eX, eA, eR, Expr.eval, hd_s, hi, hmemD]; omega⟩
        (by simp [eA, eX, eR, Expr.eval, hd_s, hi, hmemD]; omega)
      have hd1t' : t1.reg R50 = dv + cv := by
        rw [hd1t]; simp [eA, eX, eR, Expr.eval, hd_s, hi, hmemD, dv, cv]
      have ht1_d : t1.reg dstReg = dstPtr := by rw [hr1' dstReg (by omega) (by dsimp only [R50]; omega), hd_s]
      have ht1_i : t1.reg R5I = i := by rw [hr1' R5I (by decide) (by decide), hi]
      have ht1_B : t1.reg R_B = B := by rw [hr1' R_B (by decide) (by decide), hB_s]
      have ht1_z : t1.reg RZ = 0 := by rw [hr1' RZ (by decide) (by decide), hz_s]
      obtain ⟨t2, h2, hm2', hr2'⟩ := eval_hStore (M := M)
        (addr := eA (eR dstReg) (eR R5I)) (val := eQ (eR R50) (eR R_B)) (st := t1)
        (by simp [eA, eR, Expr.usesLt]; omega) (by simp [eQ, eR, Expr.usesLt]) ht1_z
        ⟨by simp [eR, Expr.safe, ht1_d]; omega, by simp [eR, Expr.safe, ht1_i]; omega,
          by simp [eR, Expr.eval, ht1_d, ht1_i]; omega⟩
        ⟨by simp [eR, Expr.safe, hd1t']; omega, by simp [eR, Expr.safe, ht1_B]; omega⟩
      have hm2'' : t2.mem = update s.mem (dstPtr + i) ((dv + cv) % B) := by
        rw [hm2', hm1']; simp [eA, eQ, eR, Expr.eval, ht1_d, ht1_i, hd1t', ht1_B]
      have ht2_t0 : t2.reg R50 = dv + cv := by rw [hr2' R50 (by decide), hd1t']
      have ht2_B : t2.reg R_B = B := by rw [hr2' R_B (by decide), ht1_B]
      have ht2_z : t2.reg RZ = 0 := by rw [hr2' RZ (by decide), ht1_z]
      obtain ⟨t3, h3, hm3', hd3t, hr3'⟩ := eval_hSet (M := M) (dst := R5C)
        (e := eD (eR R50) (eR R_B)) (st := t2) (by decide)
        (by simp [eD, eR, Expr.usesLt]) ht2_z
        ⟨by simp [eR, Expr.safe, ht2_t0]; omega, by simp [eR, Expr.safe, ht2_B]; omega⟩
        (by simp [eD, eR, Expr.eval, ht2_t0, ht2_B]; have := Nat.div_le_self (dv + cv) B; omega)
      have hd3t' : t3.reg R5C = (dv + cv) / B := by
        rw [hd3t]; simp [eD, eR, Expr.eval, ht2_t0, ht2_B]
      have hdiv_le : (dv + cv) / B ≤ max val 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega), mul_comm B (max val 1)]
        have h1 : max val 1 * 2 ≤ max val 1 * B := Nat.mul_le_mul_left (max val 1) hB
        omega
      have hmod_lt : (dv + cv) % B < B := Nat.mod_lt _ (by omega)
      have hdm : (dv + cv) % B + ((dv + cv) / B) * B = dv + cv := by rw [mul_comm]; exact Nat.mod_add_div _ _
      have ht3_m : t3.mem = update s.mem (dstPtr + i) ((dv + cv) % B) := by rw [hm3', hm2'']
      have ht3_reg85 : ∀ r < 85, t3.reg r = st.reg r := fun r hr => by
        rw [hr3' r (by omega) (by dsimp only [R5C]; omega), hr2' r (by omega),
          hr1' r (by omega) (by dsimp only [R50]; omega), hreg r hr]
      refine ⟨t3, _ + (_ + _), Eval.seq h1 (Eval.seq h2 h3),
        by dsimp [Expr.cost, eA, eX, eQ, eD, eR]; omega,
        by rw [hr3' R5I (by decide) (by decide), hr2' R5I (by decide), hr1' R5I (by decide) (by decide), hi],
        by rw [ht3_reg85 lenReg hlr, hreg lenReg hlr],
        by rw [ht3_reg85 RO (by decide), hone],
        by omega,
        fun r hr => by
          simp only [update_of_ne (show r ≠ R5I by dsimp only [R5I]; omega), ht3_reg85 r hr],
        fun a ha => by
          rw [ht3_m, update_of_ne (by omega : a ≠ dstPtr + i)]
          exact hframe a (by omega),
        fun j hj => by
          rw [ht3_m]
          by_cases hji : j = i
          · subst hji; simpa using hmod_lt
          · rw [update_of_ne (by omega : dstPtr + j ≠ dstPtr + i)]; exact hvd j (by omega),
        by simp only [update_of_ne (by decide : R5C ≠ R5I), hd3t']; exact hdiv_le,
        ?_⟩
      simp only [update_of_ne (by decide : R5C ≠ R5I), hd3t']
      rw [oLS, oLS, pow_succ]
      have hcongr : oL B t3.mem dstPtr i = oL B s.mem dstPtr i := by
        apply oLC; intro j hj; rw [ht3_m, update_of_ne (by omega : dstPtr + j ≠ dstPtr + i)]
      have htop : t3.mem (dstPtr + i) = (dv + cv) % B := by rw [ht3_m]; simp
      rw [hcongr, htop]
      calc oL B s.mem dstPtr i + (dv + cv) % B * B ^ i + (dv + cv) / B * (B ^ i * B)
          = oL B s.mem dstPtr i + ((dv + cv) % B + (dv + cv) / B * B) * B ^ i := by ring
        _ = oL B s.mem dstPtr i + (dv + cv) * B ^ i := by rw [hdm]
        _ = (oL B s.mem dstPtr i + cv * B ^ i) + dv * B ^ i := by ring
        _ = oL B st.mem dstPtr i + dv * B ^ i + val * B ^ start := by rw [hsum]; ring)
    (lo := start) (hi := len) (st := s1) hsle (by omega) hd1'
    (by rw [hr1 lenReg (by omega) (by dsimp only [R5I]; omega), hr0 lenReg (by omega) (by dsimp only [R5C]; omega), hlen])
    (by rw [hr1 RO (by decide) (by decide), hr0 RO (by decide) (by decide), hone])
    ⟨le_refl start,
     fun r hr => by rw [hr1 r (by omega) (by dsimp only [R5I]; omega), hr0 r (by omega) (by dsimp only [R5C]; omega)],
     fun _ _ => by rw [hm1, hm0],
     fun j hj => by rw [hm1, hm0]; exact hvd0 j (by omega),
     by rw [hr1 R5C (by decide) (by decide), hd0']; omega,
     by rw [hm1, hm0, hr1 R5C (by decide) (by decide), hd0']⟩
  obtain ⟨s2, t2, h2, ht2, _, _, _, _, hreg2, hframe2, hvd2, _, hsum2⟩ := hloop
  have hc0 : s2.reg R5C = 0 := by
    by_contra hne
    have h1 : B ^ len ≤ s2.reg R5C * B ^ len := by
      simpa using Nat.mul_le_mul_right (B ^ len) (by omega : 1 ≤ s2.reg R5C)
    omega
  rw [hc0, zero_mul, Nat.add_zero] at hsum2
  refine ⟨s2, _ + (_ + t2), Eval.seq h0 (Eval.seq h1 h2), ?_, hreg2, hframe2, hvd2, hsum2⟩
  simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul] at ht2
  dsimp [Expr.cost, eR] at *; omega
abbrev R4_SP : ℕ := 65
abbrev R4_A : ℕ := 66
abbrev R4_B : ℕ := 67
abbrev R4O : ℕ := 68
abbrev R4_L : ℕ := 69
abbrev R4W : ℕ := 70
abbrev R4_PHASE : ℕ := 71
abbrev R4_M : ℕ := 72
abbrev R4_W : ℕ := 73
abbrev R4H : ℕ := 74
abbrev R4_HIQ : ℕ := 75
abbrev R40 : ℕ := 76
abbrev R41 : ℕ := 77
abbrev R42 : ℕ := 78
abbrev R43 : ℕ := 79
abbrev R4_P4 : ℕ := 80
abbrev R4_X0 : ℕ := 81
abbrev R4_X1 : ℕ := 82
abbrev R4_X2 : ℕ := 83
abbrev R4_X3 : ℕ := 84
@[simp] lemma r_toom_base_lt100 : RTB < 100 := by decide
@[simp] lemma r4_sp_lt100 : R4_SP < 100 := by decide
@[simp] lemma r4_a_lt100 : R4_A < 100 := by decide
@[simp] lemma r4_b_lt100 : R4_B < 100 := by decide
@[simp] lemma r4_out_lt100 : R4O < 100 := by decide
@[simp] lemma r4_l_lt100 : R4_L < 100 := by decide
@[simp] lemma r4_work_lt100 : R4W < 100 := by decide
@[simp] lemma r4_phase_lt100 : R4_PHASE < 100 := by decide
@[simp] lemma r4_m_lt100 : R4_M < 100 := by decide
@[simp] lemma r4_w_lt100 : R4_W < 100 := by decide
@[simp] lemma r4_hip_lt100 : R4H < 100 := by decide
@[simp] lemma r4_hiq_lt100 : R4_HIQ < 100 := by decide
@[simp] lemma r4_p0_lt100 : R40 < 100 := by decide
@[simp] lemma r4_p1_lt100 : R41 < 100 := by decide
@[simp] lemma r4_p2_lt100 : R42 < 100 := by decide
@[simp] lemma r4_p3_lt100 : R43 < 100 := by decide
@[simp] lemma r4_p4_lt100 : R4_P4 < 100 := by decide
@[simp] lemma r4_x0_lt100 : R4_X0 < 100 := by decide
@[simp] lemma r4_x1_lt100 : R4_X1 < 100 := by decide
@[simp] lemma r4_x2_lt100 : R4_X2 < 100 := by decide
@[simp] lemma r4_x3_lt100 : R4_X3 < 100 := by decide
def toomEvalOneStmt (srcReg dstReg hiReg : ℕ) (x : ℕ) : Stmt :=
  stmts [
    bCS srcReg dstReg R4_M,
    hSet R40 (eA (eR srcReg) (eR R4_M)),
    sConst R4_X0 x,
    biAddMulSmallStmt R40 dstReg R4_M R4_X0 R4_X1,
    hSet R40 (eA (eR R40) (eR R4_M)),
    sConst R4_X0 (x * x),
    biAddMulSmallStmt R40 dstReg R4_M R4_X0 R4_X2,
    hSet hiReg (eA (eR R4_X1) (eR R4_X2))
  ]
lemma eval_toomEvalOneStmt {M B srcReg dstReg hiReg src dst m x : ℕ} {st : State}
    (hB : 32 ≤ B) (hx : x ≤ 3)
    (hsr : srcReg < 76) (hdr : dstReg < 76) (hhr : hiReg < 76)
    (_hne1 : hiReg ≠ RZ) (_hne2 : hiReg ≠ RO) (_hne3 : hiReg ≠ R_B) (_hne4 : hiReg ≠ R4_M)
    (hz : st.reg RZ = 0) (hone : st.reg RO = 1) (hBreg : st.reg R_B = B)
    (hsrc : st.reg srcReg = src) (hdst : st.reg dstReg = dst) (hm : st.reg R4_M = m)
    (hdisj : src + 3 * m ≤ dst ∨ dst + m ≤ src)
    (hvs : VL B st.mem src (3 * m))
    (hM : 100 * B + 10 < M) (haddrM : max (src + 3 * m) (dst + m) + 10 < M) :
    ∃ st' t, Eval M (toomEvalOneStmt srcReg dstReg hiReg x) st st' t ∧
      t ≤ 80 * m + 40 ∧
      (∀ r < 76, r ≠ hiReg → st'.reg r = st.reg r) ∧
      (∀ a, a < dst ∨ dst + m ≤ a → st'.mem a = st.mem a) ∧
      VL B st'.mem dst m ∧
      st'.reg hiReg ≤ x + x * x ∧
      oL B st'.mem dst m + st'.reg hiReg * B ^ m =
        oL B st.mem src m + x * oL B st.mem (src + m) m +
        (x * x) * oL B st.mem (src + 2 * m) m := by
  have hxx_le : x * x ≤ 9 := Nat.mul_le_mul hx hx
  have hxB : (x + 2) * B + 2 < M := by
    have : (x + 2) * B ≤ 100 * B := Nat.mul_le_mul_right B (by omega); omega
  have hxxB : (x * x + 2) * B + 2 < M := by
    have : (x * x + 2) * B ≤ 100 * B := Nat.mul_le_mul_right B (by omega); omega
  obtain ⟨s1, t1, h1, ht1, hr1, hm1⟩ := ebCS (M := M) (srcReg := srcReg) (dstReg := dstReg)
    (lenReg := R4_M) (src := src) (dst := dst) (len := m)
    (by omega) (by omega) (by decide) hz hone hsrc hdst hm (by omega) (by omega)
  have hvs1 : VL B s1.mem dst m := fun i hi => by
    rw [hm1 (dst + i)]; simp only [show dst ≤ dst + i ∧ dst + i < dst + m by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]; exact hvs i (by omega)
  have hvs_a1 : VL B s1.mem (src + m) m := fun i hi => by
    rw [hm1 (src + m + i)]; simp only [show ¬ (dst ≤ src + m + i ∧ src + m + i < dst + m) by omega, ↓reduceIte]
    rw [Nat.add_assoc]; exact hvs (m + i) (by omega)
  have hvs_a2 : VL B s1.mem (src + 2 * m) m := fun i hi => by
    rw [hm1 (src + 2 * m + i)]; simp only [show ¬ (dst ≤ src + 2 * m + i ∧ src + 2 * m + i < dst + m) by omega, ↓reduceIte]
    rw [Nat.add_assoc]; exact hvs (2 * m + i) (by omega)
  have hdst_eq1 : oL B s1.mem dst m = oL B st.mem src m := by
    apply oLCS; intro i hi
    rw [hm1 (dst + i)]; simp [show dst ≤ dst + i ∧ dst + i < dst + m by omega]
  have ha1_eq1 : oL B s1.mem (src + m) m = oL B st.mem (src + m) m := by
    apply oLC; intro i hi
    rw [hm1 (src + m + i)]; simp only [show ¬ (dst ≤ src + m + i ∧ src + m + i < dst + m) by omega, ↓reduceIte]
  have ha2_eq1 : oL B s1.mem (src + 2 * m) m = oL B st.mem (src + 2 * m) m := by
    apply oLC; intro i hi
    rw [hm1 (src + 2 * m + i)]; simp only [show ¬ (dst ≤ src + 2 * m + i ∧ src + 2 * m + i < dst + m) by omega, ↓reduceIte]
  obtain ⟨s2, h2, hm2, hd2, hr2⟩ := eval_hSet (M := M) (dst := R40) (e := eA (eR srcReg) (eR R4_M)) (st := s1)
    (by decide) (by simp [eA, eR, Expr.usesLt]; omega)
    (by rw [hr1 RZ (by decide), hz])
    ⟨by simp [eR, Expr.safe, hr1 srcReg (by omega), hsrc]; omega,
     by simp [eR, Expr.safe, hr1 R4_M (by decide), hm]; omega,
     by simp [eR, Expr.eval, hr1 srcReg (by omega), hsrc, hr1 R4_M (by decide), hm]; omega⟩
    (by simp [eA, eR, Expr.eval, hr1 srcReg (by omega), hsrc, hr1 R4_M (by decide), hm]; omega)
  have hd2' : s2.reg R40 = src + m := by
    rw [hd2]; simp [eA, eR, Expr.eval, hr1 srcReg (by omega), hsrc, hr1 R4_M (by decide), hm]
  have h3 := Eval.const (M := M) R4_X0 x s2
  set s3 : State := { s2 with reg := update s2.reg R4_X0 (x % M) }
  have hs3_reg : ∀ r < 76, s3.reg r = st.reg r := fun r hr => by
    simp [s3, update_of_ne (show r ≠ R4_X0 by dsimp only [R4_X0]; omega),
      hr2 r (by omega) (by dsimp only [R40]; omega), hr1 r (by omega)]
  have hs3_p0 : s3.reg R40 = src + m := by simp [s3, hd2']
  have hs3_x0 : s3.reg R4_X0 = x := by simp [s3, Nat.mod_eq_of_lt (by omega : x < M)]
  have hs3_m : s3.mem = s1.mem := hm2
  obtain ⟨s4, t4, h4, ht4, hr4, hfr4, hvd4, hc4, hsum4⟩ :=
    eval_biAddMulSmallStmt (M := M) (B := B) (srcReg := R40) (dstReg := dstReg)
      (lenReg := R4_M) (cReg := R4_X0) (carryReg := R4_X1)
      (srcPtr := src + m) (dstPtr := dst) (len := m) (c := x)
      (st := s3) (by omega) (by decide) (by omega) (by decide) (by decide) (by decide)
      (by decide) (by dsimp only [R4_X1]; omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [hs3_reg RZ (by decide), hz]) (by rw [hs3_reg RO (by decide), hone])
      (by rw [hs3_reg R_B (by decide), hBreg]) hs3_p0 (by rw [hs3_reg dstReg hdr, hdst])
      (by rw [hs3_reg R4_M (by decide), hm]) hs3_x0 (by omega)
      (by rw [hs3_m]; exact hvs_a1) (by rw [hs3_m]; exact hvs1) hxB (by omega)
  obtain ⟨s5, h5, hm5, hd5, hr5⟩ := eval_hSet (M := M) (dst := R40) (e := eA (eR R40) (eR R4_M)) (st := s4)
    (by decide) (by simp [eA, eR, Expr.usesLt])
    (by rw [hr4 RZ (by decide) (by decide), hs3_reg RZ (by decide), hz])
    ⟨by simp [eR, Expr.safe, hr4 R40 (by decide) (by decide), hs3_p0]; omega,
     by simp [eR, Expr.safe, hr4 R4_M (by decide) (by decide), hs3_reg R4_M (by decide), hm]; omega,
     by simp [eR, Expr.eval, hr4 R40 (by decide) (by decide), hs3_p0,
       hr4 R4_M (by decide) (by decide), hs3_reg R4_M (by decide), hm]; omega⟩
    (by simp [eA, eR, Expr.eval, hr4 R40 (by decide) (by decide), hs3_p0,
       hr4 R4_M (by decide) (by decide), hs3_reg R4_M (by decide), hm]; omega)
  have hd5' : s5.reg R40 = src + 2 * m := by
    rw [hd5]; simp [eA, eR, Expr.eval, hr4 R40 (by decide) (by decide), hs3_p0,
      hr4 R4_M (by decide) (by decide), hs3_reg R4_M (by decide), hm]; omega
  have h6 := Eval.const (M := M) R4_X0 (x * x) s5
  set s6 : State := { s5 with reg := update s5.reg R4_X0 ((x * x) % M) }
  have hs6_reg : ∀ r < 76, s6.reg r = st.reg r := fun r hr => by
    simp [s6, update_of_ne (show r ≠ R4_X0 by dsimp only [R4_X0]; omega),
      hr5 r (by omega) (by dsimp only [R40]; omega), hr4 r (by omega) (by dsimp only [R4_X1]; omega), hs3_reg r hr]
  have hs6_p0 : s6.reg R40 = src + 2 * m := by simp [s6, hd5']
  have hs6_x0 : s6.reg R4_X0 = x * x := by simp [s6, Nat.mod_eq_of_lt (by omega : x * x < M)]
  have hs6_x1 : s6.reg R4_X1 = s4.reg R4_X1 := by simp [s6, hr5 R4_X1 (by decide) (by decide)]
  have hs6_m : s6.mem = s4.mem := hm5
  have hvs_a2' : VL B s6.mem (src + 2 * m) m := fun i hi => by
    rw [hs6_m, hfr4 (src + 2 * m + i) (by omega), hs3_m]; exact hvs_a2 i hi
  have ha2_eq4 : oL B s6.mem (src + 2 * m) m = oL B st.mem (src + 2 * m) m := by
    rw [hs6_m, ← ha2_eq1]
    apply oLC; intro i hi; rw [hfr4 (src + 2 * m + i) (by omega), hs3_m]
  obtain ⟨s7, t7, h7, ht7, hr7, hfr7, hvd7, hc7, hsum7⟩ :=
    eval_biAddMulSmallStmt (M := M) (B := B) (srcReg := R40) (dstReg := dstReg)
      (lenReg := R4_M) (cReg := R4_X0) (carryReg := R4_X2)
      (srcPtr := src + 2 * m) (dstPtr := dst) (len := m) (c := x * x)
      (st := s6) (by omega) (by decide) (by omega) (by decide) (by decide) (by decide)
      (by decide) (by dsimp only [R4_X2]; omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [hs6_reg RZ (by decide), hz]) (by rw [hs6_reg RO (by decide), hone])
      (by rw [hs6_reg R_B (by decide), hBreg]) hs6_p0 (by rw [hs6_reg dstReg hdr, hdst])
      (by rw [hs6_reg R4_M (by decide), hm]) hs6_x0 (by omega)
      hvs_a2' (by rw [hs6_m]; exact hvd4) hxxB (by omega)
  have hs7_x1 : s7.reg R4_X1 = s4.reg R4_X1 := by rw [hr7 R4_X1 (by decide) (by decide), hs6_x1]
  have hhi_le : s4.reg R4_X1 + s7.reg R4_X2 ≤ x + x * x := by omega
  obtain ⟨s8, h8, hm8, hd8, hr8⟩ := eval_hSet (M := M) (dst := hiReg) (e := eA (eR R4_X1) (eR R4_X2)) (st := s7)
    (by omega) (by simp [eA, eR, Expr.usesLt])
    (by rw [hr7 RZ (by decide) (by decide), hs6_reg RZ (by decide), hz])
    ⟨by simp [eR, Expr.safe, hs7_x1]; omega, by simp [eR, Expr.safe]; omega,
     by simp [eR, Expr.eval, hs7_x1]; omega⟩
    (by simp [eA, eR, Expr.eval, hs7_x1]; omega)
  have hd8' : s8.reg hiReg = s4.reg R4_X1 + s7.reg R4_X2 := by
    rw [hd8]; simp [eA, eR, Expr.eval, hs7_x1]
  refine ⟨s8, t1 + (_ + (1 + (t4 + (_ + (1 + (t7 + _)))))),
    Eval.seq h1 (Eval.seq h2 (Eval.seq h3 (Eval.seq h4 (Eval.seq h5 (Eval.seq h6 (Eval.seq h7 h8)))))),
    by dsimp [Expr.cost, eA, eR]; omega,
    fun r hr hne => by
      rw [hr8 r (by omega) hne, hr7 r (by omega) (by dsimp only [R4_X2]; omega), hs6_reg r hr],
    fun a ha => by
      rw [hm8, hfr7 a ha, hs6_m, hfr4 a ha, hs3_m, hm1 a]
      simp only [show ¬ (dst ≤ a ∧ a < dst + m) by omega, ↓reduceIte],
    by rw [hm8]; exact hvd7,
    by rw [hd8']; exact hhi_le,
    ?_⟩
  rw [hm8, hd8', add_mul]
  rw [ha2_eq4, hs6_m] at hsum7
  rw [hs3_m, hdst_eq1, ha1_eq1] at hsum4
  calc oL B s7.mem dst m + (s4.reg R4_X1 * B ^ m + s7.reg R4_X2 * B ^ m)
      = (oL B s7.mem dst m + s7.reg R4_X2 * B ^ m) + s4.reg R4_X1 * B ^ m := by ring
    _ = (oL B s4.mem dst m + x * x * oL B st.mem (src + 2 * m) m) + s4.reg R4_X1 * B ^ m := by rw [hsum7]
    _ = (oL B s4.mem dst m + s4.reg R4_X1 * B ^ m) + x * x * oL B st.mem (src + 2 * m) m := by ring
    _ = oL B st.mem src m + x * oL B st.mem (src + m) m +
          x * x * oL B st.mem (src + 2 * m) m := by rw [hsum4]
def toomFinishPtStmt (pReg qReg rReg : ℕ) : Stmt :=
  stmts [
    hStore (eA (eR rReg) (eM (eC 2) (eR R4_M))) (eC 0),
    hStore (eA (eA (eR rReg) (eM (eC 2) (eR R4_M))) (eC 1)) (eC 0),
    hSet R40 (eA (eR rReg) (eR R4_M)),
    biAddMulSmallStmt qReg R40 R4_M R4H R4_X0,
    biAddMulSmallStmt pReg R40 R4_M R4_HIQ R4_X1,
    hSet R4_X2 (eA (eA (eR R4_X0) (eR R4_X1)) (eM (eR R4H) (eR R4_HIQ))),
    hSet R4_X0 (eM (eC 2) (eR R4_M)),
    biAddWordStmt rReg R4_X0 R4_W R4_X2
  ]
lemma eval_toomFinishPtStmt {M B pReg qReg rReg pPtr qPtr rPtr m hiP hiQ : ℕ} {st : State}
    (hB : 32 ≤ B) (hhiP : hiP ≤ 12) (hhiQ : hiQ ≤ 12)
    (hpr : pReg < 76) (hqr : qReg < 76) (hrr : rReg < 76)
    (hz : st.reg RZ = 0) (hone : st.reg RO = 1) (hBreg : st.reg R_B = B)
    (hp : st.reg pReg = pPtr) (hq : st.reg qReg = qPtr) (hr : st.reg rReg = rPtr)
    (hm : st.reg R4_M = m) (hw : st.reg R4_W = 2 * m + 2)
    (hhip : st.reg R4H = hiP) (hhiq : st.reg R4_HIQ = hiQ)
    (hdisjP : pPtr + m ≤ rPtr ∨ rPtr + (2 * m + 2) ≤ pPtr)
    (hdisjQ : qPtr + m ≤ rPtr ∨ rPtr + (2 * m + 2) ≤ qPtr)
    (hvp : VL B st.mem pPtr m) (hvq : VL B st.mem qPtr m)
    (hvr : VL B st.mem rPtr (2 * m))
    (hprod : oL B st.mem rPtr (2 * m) = oL B st.mem pPtr m * oL B st.mem qPtr m)
    (hM : 100 * B + 200 < M) (haddrM : max (max (pPtr + m) (qPtr + m)) (rPtr + 2 * m + 2) + 10 < M) :
    ∃ st' t, Eval M (toomFinishPtStmt pReg qReg rReg) st st' t ∧
      t ≤ 90 * m + 130 ∧
      (∀ r < 76, st'.reg r = st.reg r) ∧
      (∀ a, a < rPtr ∨ rPtr + (2 * m + 2) ≤ a → st'.mem a = st.mem a) ∧
      VL B st'.mem rPtr (2 * m + 2) ∧
      oL B st'.mem rPtr (2 * m + 2) =
        (oL B st.mem pPtr m + hiP * B ^ m) * (oL B st.mem qPtr m + hiQ * B ^ m) := by
  have hhiPB : (hiP + 2) * B + 2 < M := by
    have : (hiP + 2) * B ≤ 100 * B := Nat.mul_le_mul_right B (by omega); omega
  have hhiQB : (hiQ + 2) * B + 2 < M := by
    have : (hiQ + 2) * B ≤ 100 * B := Nat.mul_le_mul_right B (by omega); omega
  have hhiPQ : hiP * hiQ ≤ 144 := Nat.mul_le_mul hhiP hhiQ
  obtain ⟨s1, h1, hm1, hr1⟩ := eval_hStore (M := M)
    (addr := eA (eR rReg) (eM (eC 2) (eR R4_M))) (val := eC 0) (st := st)
    (by simp [eA, eM, eC, eR, Expr.usesLt]; omega) (by simp [eC, Expr.usesLt]) hz
    ⟨by simp [eR, Expr.safe, hr]; omega,
     ⟨by simp [eC, Expr.safe]; omega, by simp [eR, Expr.safe, hm]; omega,
      by simp [eC, eR, Expr.eval, hm]; omega⟩,
     by simp [eM, eC, eR, Expr.eval, hr, hm]; omega⟩
    (by simp [eC, Expr.safe]; omega)
  have hm1' : s1.mem = update st.mem (rPtr + 2 * m) 0 := by
    rw [hm1]; simp [eA, eM, eC, eR, Expr.eval, hr, hm]
  obtain ⟨s2, h2, hm2, hr2⟩ := eval_hStore (M := M)
    (addr := eA (eA (eR rReg) (eM (eC 2) (eR R4_M))) (eC 1)) (val := eC 0) (st := s1)
    (by simp [eA, eM, eC, eR, Expr.usesLt]; omega) (by simp [eC, Expr.usesLt])
    (by rw [hr1 RZ (by decide), hz])
    ⟨⟨by simp [eR, Expr.safe, hr1 rReg (by omega), hr]; omega,
      ⟨by simp [eC, Expr.safe]; omega, by simp [eR, Expr.safe, hr1 R4_M (by decide), hm]; omega,
       by simp [eC, eR, Expr.eval, hr1 R4_M (by decide), hm]; omega⟩,
      by simp [eM, eC, eR, Expr.eval, hr1 rReg (by omega), hr, hr1 R4_M (by decide), hm]; omega⟩,
     by simp [eC, Expr.safe]; omega,
     by simp [eA, eM, eC, eR, Expr.eval, hr1 rReg (by omega), hr, hr1 R4_M (by decide), hm]; omega⟩
    (by simp [eC, Expr.safe]; omega)
  have hm2' : s2.mem = update (update st.mem (rPtr + 2 * m) 0) (rPtr + 2 * m + 1) 0 := by
    rw [hm2, hm1']; simp [eA, eM, eC, eR, Expr.eval, hr1 rReg (by omega), hr, hr1 R4_M (by decide), hm]
  have hs2_reg : ∀ r < 100, s2.reg r = st.reg r := fun r h => by rw [hr2 r h, hr1 r h]
  obtain ⟨s3, h3, hm3, hd3, hr3⟩ := eval_hSet (M := M) (dst := R40) (e := eA (eR rReg) (eR R4_M)) (st := s2)
    (by decide) (by simp [eA, eR, Expr.usesLt]; omega)
    (by rw [hs2_reg RZ (by decide), hz])
    ⟨by simp [eR, Expr.safe, hs2_reg rReg (by omega), hr]; omega,
     by simp [eR, Expr.safe, hs2_reg R4_M (by decide), hm]; omega,
     by simp [eR, Expr.eval, hs2_reg rReg (by omega), hr, hs2_reg R4_M (by decide), hm]; omega⟩
    (by simp [eA, eR, Expr.eval, hs2_reg rReg (by omega), hr, hs2_reg R4_M (by decide), hm]; omega)
  have hd3' : s3.reg R40 = rPtr + m := by
    rw [hd3]; simp [eA, eR, Expr.eval, hs2_reg rReg (by omega), hr, hs2_reg R4_M (by decide), hm]
  have hs3_reg : ∀ r < 76, s3.reg r = st.reg r := fun r h => by
    rw [hr3 r (by omega) (by dsimp only [R40]; omega), hs2_reg r (by omega)]
  have hs3_m : s3.mem = s2.mem := hm3
  have hvq3 : VL B s3.mem qPtr m := fun i hi => by
    rw [hs3_m, hm2', update_of_ne (by omega), update_of_ne (by omega)]; exact hvq i hi
  have hvr3_mid : VL B s3.mem (rPtr + m) m := fun i hi => by
    rw [hs3_m, hm2', update_of_ne (by omega), update_of_ne (by omega), Nat.add_assoc]
    exact hvr (m + i) (by omega)
  obtain ⟨s4, t4, h4, ht4, hr4, hfr4, hvd4, hc4, hsum4⟩ :=
    eval_biAddMulSmallStmt (M := M) (B := B) (srcReg := qReg) (dstReg := R40)
      (lenReg := R4_M) (cReg := R4H) (carryReg := R4_X0)
      (srcPtr := qPtr) (dstPtr := rPtr + m) (len := m) (c := hiP)
      (st := s3) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
      (by dsimp only [R4_X0]; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [hs3_reg RZ (by decide), hz]) (by rw [hs3_reg RO (by decide), hone])
      (by rw [hs3_reg R_B (by decide), hBreg]) (by rw [hs3_reg qReg hqr, hq]) hd3'
      (by rw [hs3_reg R4_M (by decide), hm]) (by rw [hs3_reg R4H (by decide), hhip])
      (by omega) hvq3 hvr3_mid hhiPB (by omega)
  have hvp4 : VL B s4.mem pPtr m := fun i hi => by
    rw [hfr4 (pPtr + i) (by omega), hs3_m, hm2', update_of_ne (by omega), update_of_ne (by omega)]
    exact hvp i hi
  obtain ⟨s5, t5, h5, ht5, hr5, hfr5, hvd5, hc5, hsum5⟩ :=
    eval_biAddMulSmallStmt (M := M) (B := B) (srcReg := pReg) (dstReg := R40)
      (lenReg := R4_M) (cReg := R4_HIQ) (carryReg := R4_X1)
      (srcPtr := pPtr) (dstPtr := rPtr + m) (len := m) (c := hiQ)
      (st := s4) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
      (by dsimp only [R4_X1]; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [hr4 RZ (by decide) (by decide), hs3_reg RZ (by decide), hz])
      (by rw [hr4 RO (by decide) (by decide), hs3_reg RO (by decide), hone])
      (by rw [hr4 R_B (by decide) (by decide), hs3_reg R_B (by decide), hBreg])
      (by rw [hr4 pReg (by omega) (by dsimp only [R4_X0]; omega), hs3_reg pReg hpr, hp])
      (by rw [hr4 R40 (by decide) (by decide), hd3'])
      (by rw [hr4 R4_M (by decide) (by decide), hs3_reg R4_M (by decide), hm])
      (by rw [hr4 R4_HIQ (by decide) (by decide), hs3_reg R4_HIQ (by decide), hhiq])
      (by omega) hvp4 hvd4 hhiQB (by omega)
  set topW := s4.reg R4_X0 + s5.reg R4_X1 + hiP * hiQ
  have htopW_le : topW ≤ 168 := by omega
  have hs5_x0 : s5.reg R4_X0 = s4.reg R4_X0 := hr5 R4_X0 (by decide) (by decide)
  have hs5_hip : s5.reg R4H = hiP := by rw [hr5 R4H (by decide) (by decide), hr4 R4H (by decide) (by decide), hs3_reg R4H (by decide), hhip]
  have hs5_hiq : s5.reg R4_HIQ = hiQ := by rw [hr5 R4_HIQ (by decide) (by decide), hr4 R4_HIQ (by decide) (by decide), hs3_reg R4_HIQ (by decide), hhiq]
  have hs5_z : s5.reg RZ = 0 := by rw [hr5 RZ (by decide) (by decide), hr4 RZ (by decide) (by decide), hs3_reg RZ (by decide), hz]
  obtain ⟨s6, h6, hm6, hd6, hr6⟩ := eval_hSet (M := M) (dst := R4_X2)
    (e := eA (eA (eR R4_X0) (eR R4_X1)) (eM (eR R4H) (eR R4_HIQ))) (st := s5)
    (by decide) (by simp [eA, eM, eR, Expr.usesLt]) hs5_z
    ⟨⟨by simp [eR, Expr.safe, hs5_x0]; omega, by simp [eR, Expr.safe]; omega,
      by simp [eR, Expr.eval, hs5_x0]; omega⟩,
     ⟨by simp [eR, Expr.safe, hs5_hip]; omega, by simp [eR, Expr.safe, hs5_hiq]; omega,
      by simp [eR, Expr.eval, hs5_hip, hs5_hiq]; omega⟩,
     by simp [eA, eM, eR, Expr.eval, hs5_x0, hs5_hip, hs5_hiq]; omega⟩
    (by simp [eA, eM, eR, Expr.eval, hs5_x0, hs5_hip, hs5_hiq]; omega)
  have hd6' : s6.reg R4_X2 = topW := by
    rw [hd6]; simp [eA, eM, eR, Expr.eval, hs5_x0, hs5_hip, hs5_hiq, topW]
  have hs6_m : s6.reg R4_M = m := by
    rw [hr6 R4_M (by decide) (by decide), hr5 R4_M (by decide) (by decide), hr4 R4_M (by decide) (by decide), hs3_reg R4_M (by decide), hm]
  obtain ⟨s7, h7, hm7, hd7, hr7⟩ := eval_hSet (M := M) (dst := R4_X0)
    (e := eM (eC 2) (eR R4_M)) (st := s6) (by decide) (by simp [eM, eC, eR, Expr.usesLt])
    (by rw [hr6 RZ (by decide) (by decide), hs5_z])
    ⟨by simp [eC, Expr.safe]; omega, by simp [eR, Expr.safe, hs6_m]; omega,
     by simp [eC, eR, Expr.eval, hs6_m]; omega⟩
    (by simp [eM, eC, eR, Expr.eval, hs6_m]; omega)
  have hd7' : s7.reg R4_X0 = 2 * m := by rw [hd7]; simp [eM, eC, eR, Expr.eval, hs6_m]
  have hs7_reg76 : ∀ r < 76, s7.reg r = st.reg r := fun r h => by
    rw [hr7 r (by omega) (by dsimp only [R4_X0]; omega), hr6 r (by omega) (by dsimp only [R4_X2]; omega),
      hr5 r (by omega) (by dsimp only [R4_X1]; omega), hr4 r (by omega) (by dsimp only [R4_X0]; omega), hs3_reg r h]
  have hs7_mem : s7.mem = s5.mem := by rw [hm7, hm6]
  have hvd7_pre : VL B s7.mem rPtr (2 * m + 2) := fun i hi => by
    rw [hs7_mem]
    by_cases h1' : i < m
    · rw [hfr5 (rPtr + i) (by left; omega), hfr4 (rPtr + i) (by left; omega), hs3_m, hm2',
        update_of_ne (by omega), update_of_ne (by omega)]
      exact hvr i (by omega)
    · by_cases h2' : i < 2 * m
      · have := hvd5 (i - m) (by omega)
        rwa [show rPtr + m + (i - m) = rPtr + i by omega] at this
      · rw [hfr5 (rPtr + i) (by right; omega), hfr4 (rPtr + i) (by right; omega), hs3_m, hm2']
        by_cases h3' : i = 2 * m
        · subst h3'; rw [update_of_ne (by omega), update_self]; omega
        · have : i = 2 * m + 1 := by omega
          subst this; rw [show rPtr + (2 * m + 1) = rPtr + 2 * m + 1 by omega, update_self]; omega
  have hval_s7 : oL B s7.mem rPtr (2 * m + 2) + topW * B ^ (2 * m) =
      (oL B st.mem pPtr m + hiP * B ^ m) * (oL B st.mem qPtr m + hiQ * B ^ m) := by
    have hzero_top : oL B s7.mem rPtr (2 * m + 2) = oL B s5.mem rPtr (2 * m) := by
      rw [hs7_mem]
      apply oLZT (by omega)
      intro i hi1 hi2
      rw [hfr5 (rPtr + i) (by right; omega), hfr4 (rPtr + i) (by right; omega), hs3_m, hm2']
      by_cases h3' : i = 2 * m
      · subst h3'; rw [update_of_ne (by omega), update_self]
      · have : i = 2 * m + 1 := by omega
        subst this; rw [show rPtr + (2 * m + 1) = rPtr + 2 * m + 1 by omega, update_self]
    have hlo_eq : oL B s5.mem rPtr m = oL B st.mem rPtr m := by
      apply oLC; intro i hi
      rw [hfr5 (rPtr + i) (by left; omega), hfr4 (rPtr + i) (by left; omega), hs3_m, hm2',
        update_of_ne (by omega), update_of_ne (by omega)]
    have hmid_init : oL B s3.mem (rPtr + m) m = oL B st.mem (rPtr + m) m := by
      apply oLC; intro i hi
      rw [hs3_m, hm2', update_of_ne (by omega), update_of_ne (by omega)]
    have hq_eq : oL B s3.mem qPtr m = oL B st.mem qPtr m := by
      apply oLC; intro i hi
      rw [hs3_m, hm2', update_of_ne (by omega), update_of_ne (by omega)]
    have hp_eq : oL B s4.mem pPtr m = oL B st.mem pPtr m := by
      apply oLC; intro i hi
      rw [hfr4 (pPtr + i) (by omega), hs3_m, hm2', update_of_ne (by omega), update_of_ne (by omega)]
    rw [hmid_init, hq_eq] at hsum4
    rw [hp_eq] at hsum5
    have hsplit_st : oL B st.mem rPtr (2 * m) =
        oL B st.mem rPtr m + oL B st.mem (rPtr + m) m * B ^ m := by
      rw [two_mul, ofLimbs_add]
    have hsplit_s5 : oL B s5.mem rPtr (2 * m) =
        oL B st.mem rPtr m + oL B s5.mem (rPtr + m) m * B ^ m := by
      rw [two_mul, ofLimbs_add, hlo_eq]
    have hB2m : B ^ (2 * m) = B ^ m * B ^ m := by rw [two_mul, pow_add]
    rw [hzero_top, hsplit_s5, hB2m]
    dsimp only [topW]
    calc oL B st.mem rPtr m + oL B s5.mem (rPtr + m) m * B ^ m +
            (s4.reg R4_X0 + s5.reg R4_X1 + hiP * hiQ) * (B ^ m * B ^ m)
        = oL B st.mem rPtr m +
            (oL B s5.mem (rPtr + m) m + s5.reg R4_X1 * B ^ m) * B ^ m +
            s4.reg R4_X0 * B ^ m * B ^ m + hiP * hiQ * (B ^ m * B ^ m) := by ring
      _ = oL B st.mem rPtr m +
            (oL B s4.mem (rPtr + m) m + hiQ * oL B st.mem pPtr m) * B ^ m +
            s4.reg R4_X0 * B ^ m * B ^ m + hiP * hiQ * (B ^ m * B ^ m) := by rw [hsum5]
      _ = oL B st.mem rPtr m +
            (oL B s4.mem (rPtr + m) m + s4.reg R4_X0 * B ^ m) * B ^ m +
            hiQ * oL B st.mem pPtr m * B ^ m + hiP * hiQ * (B ^ m * B ^ m) := by ring
      _ = oL B st.mem rPtr m +
            (oL B st.mem (rPtr + m) m + hiP * oL B st.mem qPtr m) * B ^ m +
            hiQ * oL B st.mem pPtr m * B ^ m + hiP * hiQ * (B ^ m * B ^ m) := by rw [hsum4]
      _ = (oL B st.mem rPtr m + oL B st.mem (rPtr + m) m * B ^ m) +
            hiP * oL B st.mem qPtr m * B ^ m + hiQ * oL B st.mem pPtr m * B ^ m +
            hiP * hiQ * (B ^ m * B ^ m) := by ring
      _ = oL B st.mem pPtr m * oL B st.mem qPtr m +
            hiP * oL B st.mem qPtr m * B ^ m + hiQ * oL B st.mem pPtr m * B ^ m +
            hiP * hiQ * (B ^ m * B ^ m) := by rw [← hsplit_st, hprod]
      _ = (oL B st.mem pPtr m + hiP * B ^ m) * (oL B st.mem qPtr m + hiQ * B ^ m) := by ring
  have hno_ovf : oL B s7.mem rPtr (2 * m + 2) + topW * B ^ (2 * m) < B ^ (2 * m + 2) := by
    rw [hval_s7]
    have hplt : oL B st.mem pPtr m < B ^ m := oLL (by omega) hvp
    have hqlt : oL B st.mem qPtr m < B ^ m := oLL (by omega) hvq
    have hp13 : oL B st.mem pPtr m + hiP * B ^ m < 13 * B ^ m := by
      have : hiP * B ^ m ≤ 12 * B ^ m := Nat.mul_le_mul_right _ hhiP; omega
    have hq13 : oL B st.mem qPtr m + hiQ * B ^ m < 13 * B ^ m := by
      have : hiQ * B ^ m ≤ 12 * B ^ m := Nat.mul_le_mul_right _ hhiQ; omega
    have h169 : 169 < B * B := lt_of_lt_of_le (by norm_num : 169 < 32 * 32) (Nat.mul_le_mul hB hB)
    have hBpos : 0 < B ^ (2 * m) := Nat.pos_of_ne_zero (by positivity)
    calc (oL B st.mem pPtr m + hiP * B ^ m) * (oL B st.mem qPtr m + hiQ * B ^ m)
        < (13 * B ^ m) * (13 * B ^ m) := Nat.mul_lt_mul_of_lt_of_lt hp13 hq13
      _ = 169 * B ^ (2 * m) := by rw [two_mul, pow_add]; ring
      _ < (B * B) * B ^ (2 * m) := Nat.mul_lt_mul_of_pos_right h169 hBpos
      _ = B ^ (2 * m + 2) := by rw [pow_succ, pow_succ]; ring
  obtain ⟨s8, t8, h8, ht8, hr8, hfr8, hvd8, hsum8⟩ :=
    eval_biAddWordStmt (M := M) (B := B) (dstReg := rReg) (startReg := R4_X0) (lenReg := R4_W) (valReg := R4_X2)
      (dstPtr := rPtr) (start := 2 * m) (len := 2 * m + 2) (val := topW)
      (st := s7) (by omega) (by omega) (by decide) (by decide) (by decide)
      (by rw [hs7_reg76 RZ (by decide), hz]) (by rw [hs7_reg76 RO (by decide), hone])
      (by rw [hs7_reg76 R_B (by decide), hBreg]) (by rw [hs7_reg76 rReg hrr, hr]) hd7'
      (by rw [hs7_reg76 R4_W (by decide), hw]) (by rw [hr7 R4_X2 (by decide) (by decide), hd6'])
      (by omega) hvd7_pre hno_ovf (by omega) (by omega)
  refine ⟨s8, _ + (_ + (_ + (t4 + (t5 + (_ + (_ + t8)))))),
    Eval.seq h1 (Eval.seq h2 (Eval.seq h3 (Eval.seq h4 (Eval.seq h5 (Eval.seq h6 (Eval.seq h7 h8)))))),
    by dsimp [Expr.cost, eA, eM, eC, eR]; omega,
    fun r h => by rw [hr8 r (by omega), hs7_reg76 r h],
    fun a ha => by
      rw [hfr8 a (by omega), hs7_mem, hfr5 a (by omega), hfr4 a (by omega), hs3_m, hm2',
        update_of_ne (by omega), update_of_ne (by omega)],
    hvd8, by rw [hsum8, hval_s7]⟩
structure SR (B : ℕ) (st : State) : Prop where
  z : st.reg RZ = 0
  one : st.reg RO = 1
  two : st.reg RTW = 2
  three : st.reg RTH = 3
  base : st.reg R_B = B
abbrev RE (k : ℕ) (s1 s2 : State) : Prop := ∀ r < k, s2.reg r = s1.reg r
abbrev ME (lo hi : ℕ) (s1 s2 : State) : Prop := ∀ a, a < lo ∨ hi ≤ a → s2.mem a = s1.mem a
lemma SR.of_eq {B s1 s2} (h : SR B s1) (heq : ∀ r < 6, s2.reg r = s1.reg r) : SR B s2 :=
  ⟨by rw [heq RZ (by decide), h.z], by rw [heq RO (by decide), h.one],
   by rw [heq RTW (by decide), h.two], by rw [heq RTH (by decide), h.three],
   by rw [heq R_B (by decide), h.base]⟩
lemma RE.trans {k s1 s2 s3} (h1 : RE k s1 s2) (h2 : RE k s2 s3) : RE k s1 s3 :=
  fun r hr => (h2 r hr).trans (h1 r hr)
lemma RE.mono {k1 k2 s1 s2} (hle : k1 ≤ k2) (h : RE k2 s1 s2) : RE k1 s1 s2 :=
  fun r hr => h r (lt_of_lt_of_le hr hle)
lemma RE.std {B k s1 s2} (hk : 6 ≤ k) (hstd : SR B s1) (h : RE k s1 s2) : SR B s2 :=
  hstd.of_eq (fun r hr => h r (lt_of_lt_of_le hr hk))
lemma ME.trans {lo hi s1 s2 s3} (h1 : ME lo hi s1 s2) (h2 : ME lo hi s2 s3) :
    ME lo hi s1 s3 := fun a ha => (h2 a ha).trans (h1 a ha)
lemma ME.mono {lo1 hi1 lo2 hi2 s1 s2} (hl : lo2 ≤ lo1) (hh : hi1 ≤ hi2)
    (h : ME lo1 hi1 s1 s2) : ME lo2 hi2 s1 s2 :=
  fun a ha => h a (by omega)
lemma ME.valid {B lo hi p l s1 s2} (h : ME lo hi s1 s2)
    (hv : VL B s1.mem p l) (hdisj : p + l ≤ lo ∨ hi ≤ p) : VL B s2.mem p l :=
  fun i hi' => by rw [h (p + i) (by omega)]; exact hv i hi'
lemma ME.val {B lo hi p l s1 s2} (h : ME lo hi s1 s2)
    (hdisj : p + l ≤ lo ∨ hi ≤ p) : oL B s2.mem p l = oL B s1.mem p l :=
  oLC (fun i hi' => h (p + i) (by omega))
def Runs (M : ℕ) (s : Stmt) (st : State) (T : ℕ) (P : State → Prop) : Prop :=
  ∃ st' t, Eval M s st st' t ∧ t ≤ T ∧ P st'
lemma Runs.seq {M s1 s2 st T1 T2 P Q}
    (h1 : Runs M s1 st T1 P) (h2 : ∀ s', P s' → Runs M s2 s' T2 Q) :
    Runs M (.seq s1 s2) st (T1 + T2) Q := by
  rcases h1 with ⟨s1', t1, he1, ht1, hp1⟩
  rcases h2 s1' hp1 with ⟨s2', t2, he2, ht2, hq2⟩
  exact ⟨s2', t1 + t2, .seq he1 he2, by omega, hq2⟩
lemma Runs.weaken {M s st T T' P Q} (h : Runs M s st T P) (hT : T ≤ T') (hPQ : ∀ s', P s' → Q s') :
    Runs M s st T' Q := by
  rcases h with ⟨s', t, he, ht, hp⟩
  exact ⟨s', t, he, le_trans ht hT, hPQ s' hp⟩
def biMulSmallZeroStmt (srcReg dstReg lenReg : ℕ) (c : ℕ) : Stmt :=
  stmts [bZS dstReg lenReg, sConst R4_X0 c, biAddMulSmallStmt srcReg dstReg lenReg R4_X0 R4_X1]
lemma eval_biMulSmallZeroStmt {M B srcReg dstReg lenReg src dst len c : ℕ} {st : State}
    (hB : 2 ≤ B) (hsr : srcReg < 81) (hdr : dstReg < 81) (hlr : lenReg < 81)
    (hstd : SR B st)
    (hsrc : st.reg srcReg = src) (hdst : st.reg dstReg = dst) (hlen : st.reg lenReg = len)
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src)
    (hvs : VL B st.mem src len)
    (hno_ovf : c * oL B st.mem src len < B ^ len)
    (hM : (c + 2) * B + 2 < M) (haddrM : max (src + len) (dst + len) + 2 < M) :
    Runs M (biMulSmallZeroStmt srcReg dstReg lenReg c) st (40 * len + 15) fun st' =>
      RE 81 st st' ∧ ME dst (dst + len) st st' ∧
      VL B st'.mem dst len ∧ oL B st'.mem dst len = c * oL B st.mem src len := by
  obtain ⟨s1, t1, h1, ht1, hr1, hm1⟩ := ebZS (M := M) (ptrReg := dstReg) (lenReg := lenReg)
    (ptr := dst) (len := len) (by omega) (by omega) hstd.z hstd.one hdst hlen (by omega)
  have hcM : c < M := by
    have : c * 1 ≤ c * B := Nat.mul_le_mul_left c (by omega)
    have : (c + 2) * B = c * B + 2 * B := add_mul c 2 B
    omega
  have h2 := Eval.const (M := M) R4_X0 c s1
  set s2 : State := { s1 with reg := update s1.reg R4_X0 (c % M) }
  have hs2_reg : RE 81 st s2 := fun r h => by
    simp [s2, update_of_ne (show r ≠ R4_X0 by dsimp only [R4_X0]; omega), hr1 r (by omega)]
  have hs2_std : SR B s2 := hs2_reg.std (by decide) hstd
  have hs2_c : s2.reg R4_X0 = c := by simp [s2, Nat.mod_eq_of_lt hcM]
  have hs2_mem : ME dst (dst + len) st s2 := fun a ha => by
    change s1.mem a = st.mem a; rw [hm1 a, if_neg (by omega)]
  have hvd2 : VL B s2.mem dst len := fun i hi => by
    change s1.mem (dst + i) < B; rw [hm1 (dst + i), if_pos (by omega)]; omega
  have hdst2 : oL B s2.mem dst len = 0 := by
    unfold oL; apply Finset.sum_eq_zero; intro i hi
    have hi' := Finset.mem_range.mp hi
    change s1.mem (dst + i) * B ^ i = 0; rw [hm1 (dst + i), if_pos (by omega), zero_mul]
  obtain ⟨s3, t3, h3, ht3, hr3, hfr3, hvd3, _, hsum3⟩ :=
    eval_biAddMulSmallStmt (M := M) (B := B) (srcReg := srcReg) (dstReg := dstReg)
      (lenReg := lenReg) (cReg := R4_X0) (carryReg := R4_X1)
      (srcPtr := src) (dstPtr := dst) (len := len) (c := c) (st := s2)
      hB (by omega) (by omega) (by omega) (by decide) (by decide)
      (by dsimp only [R4_X1]; omega) (by dsimp only [R4_X1]; omega) (by dsimp only [R4_X1]; omega)
      (by decide) (by decide) (by decide) (by decide)
      hs2_std.z hs2_std.one hs2_std.base (by rw [hs2_reg srcReg hsr, hsrc])
      (by rw [hs2_reg dstReg hdr, hdst]) (by rw [hs2_reg lenReg hlr, hlen]) hs2_c
      (by omega) (hs2_mem.valid hvs hdisj) hvd2 hM haddrM
  rw [hdst2, Nat.zero_add, hs2_mem.val hdisj] at hsum3
  have hc0 : s3.reg R4_X1 = 0 := by
    by_contra hne
    have : B ^ len ≤ s3.reg R4_X1 * B ^ len := by
      simpa using Nat.mul_le_mul_right (B ^ len) (by omega : 1 ≤ s3.reg R4_X1)
    omega
  rw [hc0, zero_mul, Nat.add_zero] at hsum3
  exact ⟨s3, t1 + (1 + t3), Eval.seq h1 (Eval.seq h2 h3), by omega,
    fun r h => by rw [hr3 r (by omega) (by dsimp only [R4_X1]; omega), hs2_reg r h],
    ME.trans hs2_mem hfr3, hvd3, hsum3⟩
def biAddShiftedStmt (srcReg srcLenReg dstReg offReg dstLenReg : ℕ) : Stmt :=
  stmts [
    hSet R4_X0 (eA (eR dstReg) (eR offReg)),
    biAddStmt R4_X0 srcReg R4_X0 srcLenReg R4_X2,
    hSet R4_X1 (eA (eR offReg) (eR srcLenReg)),
    biAddWordStmt dstReg R4_X1 dstLenReg R4_X2
  ]
lemma eval_biAddShiftedStmt {M B srcReg srcLenReg dstReg offReg dstLenReg src srcLen dst off dstLen : ℕ} {st : State}
    (hB : 2 ≤ B) (hsr : srcReg < 81) (hslr : srcLenReg < 81) (hdr : dstReg < 81) (hor : offReg < 81) (hdlr : dstLenReg < 81)
    (hstd : SR B st)
    (hsrc : st.reg srcReg = src) (hsl : st.reg srcLenReg = srcLen)
    (hdst : st.reg dstReg = dst) (hoff : st.reg offReg = off) (hdl : st.reg dstLenReg = dstLen)
    (hle : off + srcLen ≤ dstLen)
    (hdisj : src + srcLen ≤ dst ∨ dst + dstLen ≤ src)
    (hvs : VL B st.mem src srcLen) (hvd : VL B st.mem dst dstLen)
    (hno_ovf : oL B st.mem dst dstLen + oL B st.mem src srcLen * B ^ off < B ^ dstLen)
    (hM : 2 * B + 4 < M) (haddrM : max (src + srcLen) (dst + dstLen) + 4 < M) :
    Runs M (biAddShiftedStmt srcReg srcLenReg dstReg offReg dstLenReg) st (30 * dstLen + 30) fun st' =>
      RE 81 st st' ∧ ME (dst + off) (dst + dstLen) st st' ∧
      VL B st'.mem dst dstLen ∧
      oL B st'.mem dst dstLen = oL B st.mem dst dstLen + oL B st.mem src srcLen * B ^ off := by
  obtain ⟨s1, h1, hm1, hd1, hr1⟩ := eval_hSet (M := M) (dst := R4_X0) (e := eA (eR dstReg) (eR offReg)) (st := st)
    (by decide) (by simp [eA, eR, Expr.usesLt]; omega) hstd.z
    ⟨by simp [eR, Expr.safe, hdst]; omega, by simp [eR, Expr.safe, hoff]; omega,
     by simp [eR, Expr.eval, hdst, hoff]; omega⟩
    (by simp [eA, eR, Expr.eval, hdst, hoff]; omega)
  have hd1' : s1.reg R4_X0 = dst + off := by rw [hd1]; simp [eA, eR, Expr.eval, hdst, hoff]
  have hs1_reg : RE 81 st s1 := fun r h => hr1 r (by omega) (by dsimp only [R4_X0]; omega)
  have hs1_std : SR B s1 := hs1_reg.std (by decide) hstd
  have hvd_sub : VL B s1.mem (dst + off) srcLen := fun i hi => by
    rw [hm1, Nat.add_assoc]; exact hvd (off + i) (by omega)
  obtain ⟨s2, t2, h2, ht2, hr2, hfr2, hvd2, _, hsum2⟩ :=
    eval_biAddStmt (M := M) (B := B) (aReg := R4_X0) (bReg := srcReg) (dstReg := R4_X0)
      (lenReg := srcLenReg) (carryReg := R4_X2)
      (aPtr := dst + off) (bPtr := src) (dstPtr := dst + off) (len := srcLen) (st := s1)
      hB (by decide) (by omega) (by decide) (by omega) (by decide)
      (by decide) (by dsimp only [R4_X2]; omega) (by decide) (by dsimp only [R4_X2]; omega)
      (by decide) (by decide) (by decide)
      hs1_std.z hs1_std.one hs1_std.base hd1' (by rw [hs1_reg srcReg hsr, hsrc])
      hd1' (by rw [hs1_reg srcLenReg hslr, hsl]) (Or.inl rfl) (by omega) hvd_sub (by rw [hm1]; exact hvs)
      (by omega) (by omega)
  have hs2_reg : RE 81 st s2 := fun r h => by rw [hr2 r (by omega) (by dsimp only [R4_X2]; omega), hs1_reg r h]
  have hs2_std : SR B s2 := hs2_reg.std (by decide) hstd
  obtain ⟨s3, h3, hm3, hd3, hr3⟩ := eval_hSet (M := M) (dst := R4_X1)
    (e := eA (eR offReg) (eR srcLenReg)) (st := s2) (by decide)
    (by simp [eA, eR, Expr.usesLt]; omega) hs2_std.z
    ⟨by simp [eR, Expr.safe, hs2_reg offReg hor, hoff]; omega,
     by simp [eR, Expr.safe, hs2_reg srcLenReg hslr, hsl]; omega,
     by simp [eR, Expr.eval, hs2_reg offReg hor, hoff, hs2_reg srcLenReg hslr, hsl]; omega⟩
    (by simp [eA, eR, Expr.eval, hs2_reg offReg hor, hoff, hs2_reg srcLenReg hslr, hsl]; omega)
  have hd3' : s3.reg R4_X1 = off + srcLen := by
    rw [hd3]; simp [eA, eR, Expr.eval, hs2_reg offReg hor, hoff, hs2_reg srcLenReg hslr, hsl]
  have hs3_reg : RE 81 st s3 := fun r h => by rw [hr3 r (by omega) (by dsimp only [R4_X1]; omega), hs2_reg r h]
  have hs3_std : SR B s3 := hs3_reg.std (by decide) hstd
  have hs3_x2 : s3.reg R4_X2 = s2.reg R4_X2 := hr3 R4_X2 (by decide) (by decide)
  have hs3_mem : ME (dst + off) (dst + off + srcLen) st s3 := fun a ha => by rw [hm3, hfr2 a ha, hm1]
  have hvd3 : VL B s3.mem dst dstLen := fun i hi => by
    by_cases hmid : off ≤ i ∧ i < off + srcLen
    · rw [hm3]; have := hvd2 (i - off) (by omega); rwa [show dst + off + (i - off) = dst + i by omega] at this
    · rw [hs3_mem (dst + i) (by omega)]; exact hvd i hi
  have hval_s3 : oL B s3.mem dst dstLen + s2.reg R4_X2 * B ^ (off + srcLen) =
      oL B st.mem dst dstLen + oL B st.mem src srcLen * B ^ off := by
    have hsplit : ∀ m : ℕ → ℕ, oL B m dst dstLen =
        oL B m dst off + oL B m (dst + off) srcLen * B ^ off +
        oL B m (dst + (off + srcLen)) (dstLen - (off + srcLen)) * B ^ (off + srcLen) := by
      intro m; have h1 : dstLen = (off + srcLen) + (dstLen - (off + srcLen)) := by omega
      conv_lhs => rw [h1, ofLimbs_add, ofLimbs_add]
    have hlo : oL B s3.mem dst off = oL B st.mem dst off := hs3_mem.val (p := dst) (by left; omega)
    have hhi : oL B s3.mem (dst + (off + srcLen)) (dstLen - (off + srcLen)) =
        oL B st.mem (dst + (off + srcLen)) (dstLen - (off + srcLen)) :=
      hs3_mem.val (p := dst + (off + srcLen)) (by right; omega)
    rw [hm1] at hsum2
    rw [hsplit s3.mem, hsplit st.mem, hlo, hhi, hm3, pow_add]
    calc oL B st.mem dst off + oL B s2.mem (dst + off) srcLen * B ^ off +
            oL B st.mem (dst + (off + srcLen)) (dstLen - (off + srcLen)) * (B ^ off * B ^ srcLen) +
            s2.reg R4_X2 * (B ^ off * B ^ srcLen)
        = oL B st.mem dst off + (oL B s2.mem (dst + off) srcLen + s2.reg R4_X2 * B ^ srcLen) * B ^ off +
            oL B st.mem (dst + (off + srcLen)) (dstLen - (off + srcLen)) * (B ^ off * B ^ srcLen) := by ring
      _ = oL B st.mem dst off + (oL B st.mem (dst + off) srcLen + oL B st.mem src srcLen) * B ^ off +
            oL B st.mem (dst + (off + srcLen)) (dstLen - (off + srcLen)) * (B ^ off * B ^ srcLen) := by rw [hsum2]
      _ = oL B st.mem dst off + oL B st.mem (dst + off) srcLen * B ^ off +
            oL B st.mem (dst + (off + srcLen)) (dstLen - (off + srcLen)) * (B ^ off * B ^ srcLen) +
            oL B st.mem src srcLen * B ^ off := by ring
  obtain ⟨s4, t4, h4, ht4, hr4, hfr4, hvd4, hsum4⟩ :=
    eval_biAddWordStmt (M := M) (B := B) (dstReg := dstReg) (startReg := R4_X1) (lenReg := dstLenReg) (valReg := R4_X2)
      (dstPtr := dst) (start := off + srcLen) (len := dstLen) (val := s2.reg R4_X2) (st := s3)
      hB (by omega) (by decide) (by omega) (by decide)
      hs3_std.z hs3_std.one hs3_std.base (by rw [hs3_reg dstReg hdr, hdst])
      hd3' (by rw [hs3_reg dstLenReg hdlr, hdl]) hs3_x2 hle hvd3
      (by rw [hval_s3]; exact hno_ovf) (by omega) (by omega)
  exact ⟨s4, _ + (t2 + (_ + t4)), Eval.seq h1 (Eval.seq h2 (Eval.seq h3 h4)),
    by dsimp [Expr.cost, eA, eR]; omega,
    fun r h => by rw [hr4 r (by omega), hs3_reg r h],
    ME.trans (ME.mono (le_refl _) (by omega) hs3_mem) (ME.mono (by omega) (le_refl _) hfr4),
    hvd4, by rw [hsum4, hval_s3]⟩
def toomInterpOneTStmt (rkReg dReg : ℕ) (c4mul : ℕ) : Stmt :=
  stmts [
    biMulSmallZeroStmt R4_P4 R4_A R4_W c4mul,
    biSubStmt rkReg R40 rkReg R4_W,
    biSubStmt rkReg R4_A rkReg R4_W,
    biDivSmallStmt rkReg R4_W dReg
  ]
lemma eval_toomInterpOneTStmt {M B W r0Ptr rkPtr rkReg dReg c4mul d v0 vk v4 tk : ℕ} {st : State}
    (hB : 32 ≤ B) (hd_pos : 1 ≤ d) (hd_lt : d < B)
    (hrk_lt : rkReg < 81) (hd_lt81 : dReg < 81)
    (hstd : SR B st) (hw : st.reg R4_W = W)
    (hp0 : st.reg R40 = r0Ptr) (hpk : st.reg rkReg = rkPtr)
    (hp4 : st.reg R4_P4 = r0Ptr + 4 * W) (ha : st.reg R4_A = r0Ptr + 5 * W) (hd : st.reg dReg = d)
    (hrk_lo : r0Ptr + W ≤ rkPtr) (hrk_hi : rkPtr + W ≤ r0Ptr + 4 * W)
    (hv0 : VL B st.mem r0Ptr W) (hvk : VL B st.mem rkPtr W) (hv4 : VL B st.mem (r0Ptr + 4 * W) W)
    (hval0 : oL B st.mem r0Ptr W = v0) (hvalk : oL B st.mem rkPtr W = vk) (hval4 : oL B st.mem (r0Ptr + 4 * W) W = v4)
    (hrel : vk = v0 + d * tk + c4mul * v4)
    (hM : (c4mul + 2) * B + 2 < M) (hM2 : (d + 2) * B + 4 < M) (haddrM : r0Ptr + 6 * W + 10 < M) :
    Runs M (toomInterpOneTStmt rkReg dReg c4mul) st (140 * W + 50) fun st' =>
      RE 81 st st' ∧
      (∀ a, (a < rkPtr ∨ rkPtr + W ≤ a) ∧ (a < r0Ptr + 5 * W ∨ r0Ptr + 6 * W ≤ a) → st'.mem a = st.mem a) ∧
      VL B st'.mem rkPtr W ∧ oL B st'.mem rkPtr W = tk := by
  have h2B_M : 2 * B + 2 < M := by have := Nat.mul_le_mul_right B (show 2 ≤ d + 2 by omega); omega
  have hd1B_M : (d + 1) * B + 2 < M := by have := Nat.mul_le_mul_right B (show d + 1 ≤ d + 2 by omega); omega
  have hc4lt : c4mul * v4 < B ^ W := lt_of_le_of_lt (by omega) (hvalk ▸ oLL (by omega) hvk)
  obtain ⟨s1, t1, h1, ht1, hr1, hm1, hva1, hma1⟩ :=
    eval_biMulSmallZeroStmt (M := M) (B := B) (srcReg := R4_P4) (dstReg := R4_A) (lenReg := R4_W)
      (src := r0Ptr + 4 * W) (dst := r0Ptr + 5 * W) (len := W) (c := c4mul) (st := st)
      (by omega) (by decide) (by decide) (by decide) hstd hp4 ha hw (Or.inl (by omega))
      hv4 (by rw [hval4]; exact hc4lt) hM (by omega)
  rw [hval4] at hma1
  have hs1_std := hr1.std (by decide) hstd
  obtain ⟨s2, t2, h2, ht2, hr2, hm2, hvk2, hmk2⟩ :=
    eval_biSubStmt (M := M) (B := B) (aReg := rkReg) (bReg := R40) (dstReg := rkReg) (lenReg := R4_W)
      (aPtr := rkPtr) (bPtr := r0Ptr) (dstPtr := rkPtr) (len := W) (st := s1)
      (by omega) (by omega) (by decide) (by omega) (by decide)
      hs1_std.z hs1_std.one hs1_std.base (by rw [hr1 rkReg hrk_lt, hpk])
      (by rw [hr1 R40 (by decide), hp0]) (by rw [hr1 rkReg hrk_lt, hpk]) (by rw [hr1 R4_W (by decide), hw])
      (Or.inl rfl) (Or.inr (Or.inl (by omega))) (hm1.valid hvk (by omega)) (hm1.valid hv0 (by omega))
      (by rw [hm1.val (p := r0Ptr) (by omega), hm1.val (p := rkPtr) (by omega), hval0, hvalk]; omega) h2B_M (by omega)
  rw [hm1.val (p := rkPtr) (by omega), hm1.val (p := r0Ptr) (by omega), hval0, hvalk] at hmk2
  have hr12 : RE 81 st s2 := hr1.trans (RE.mono (by decide) hr2)
  have hs2_std := hr12.std (by decide) hstd
  obtain ⟨s3, t3, h3, ht3, hr3, hm3, hvk3, hmk3⟩ :=
    eval_biSubStmt (M := M) (B := B) (aReg := rkReg) (bReg := R4_A) (dstReg := rkReg) (lenReg := R4_W)
      (aPtr := rkPtr) (bPtr := r0Ptr + 5 * W) (dstPtr := rkPtr) (len := W) (st := s2)
      (by omega) (by omega) (by decide) (by omega) (by decide)
      hs2_std.z hs2_std.one hs2_std.base (by rw [hr12 rkReg hrk_lt, hpk])
      (by rw [hr12 R4_A (by decide), ha]) (by rw [hr12 rkReg hrk_lt, hpk]) (by rw [hr12 R4_W (by decide), hw])
      (Or.inl rfl) (Or.inr (Or.inr (by omega))) hvk2 (ME.valid hm2 hva1 (by omega))
      (by rw [ME.val hm2 (p := r0Ptr + 5 * W) (by omega), hma1, hmk2]; omega) h2B_M (by omega)
  have hmk3' : oL B s3.mem rkPtr W = d * tk := by
    rw [hmk3, hmk2, ME.val hm2 (p := r0Ptr + 5 * W) (by omega), hma1]; omega
  have hr13 : RE 81 st s3 := hr12.trans (RE.mono (by decide) hr3)
  have hs3_std := hr13.std (by decide) hstd
  obtain ⟨s4, t4, h4, ht4, hr4, hm4, hvk4, hmk4⟩ :=
    eval_biDivSmallStmt (M := M) (B := B) (bufReg := rkReg) (lenReg := R4_W) (dReg := dReg)
      (bufPtr := rkPtr) (len := W) (d := d) (st := s3)
      (by omega) hd_pos (by omega) (by decide) (by omega)
      hs3_std.z hs3_std.one hs3_std.base (by rw [hr13 rkReg hrk_lt, hpk])
      (by rw [hr13 R4_W (by decide), hw]) (by rw [hr13 dReg hd_lt81, hd])
      hvk3 (by rw [hmk3']; exact ⟨tk, rfl⟩) hd1B_M (by omega)
  exact ⟨s4, t1 + (t2 + (t3 + t4)), Eval.seq h1 (Eval.seq h2 (Eval.seq h3 h4)), by omega,
    hr13.trans (RE.mono (by decide) hr4),
    fun a ha => by rw [hm4 a ha.1, hm3 a ha.1, hm2 a ha.1, hm1 a (by omega)],
    hvk4, by rw [hmk4, hmk3', Nat.mul_div_cancel_left _ hd_pos]⟩
def toomInterpT123Stmt : Stmt :=
  stmts [
    toomInterpOneTStmt R41 RO 1,
    toomInterpOneTStmt R42 RTW 16,
    toomInterpOneTStmt R43 RTH 81
  ]
lemma eval_toomInterpT123Stmt {M B W r0Ptr a0 a1 a2 b0 b1 b2 : ℕ} {st : State}
    (hB : 32 ≤ B) (hstd : SR B st) (hw : st.reg R4_W = W)
    (hp0 : st.reg R40 = r0Ptr) (hp1 : st.reg R41 = r0Ptr + W) (hp2 : st.reg R42 = r0Ptr + 2 * W)
    (hp3 : st.reg R43 = r0Ptr + 3 * W) (hp4 : st.reg R4_P4 = r0Ptr + 4 * W) (ha : st.reg R4_A = r0Ptr + 5 * W)
    (hv0 : VL B st.mem r0Ptr W) (hv1 : VL B st.mem (r0Ptr + W) W)
    (hv2 : VL B st.mem (r0Ptr + 2 * W) W) (hv3 : VL B st.mem (r0Ptr + 3 * W) W)
    (hv4 : VL B st.mem (r0Ptr + 4 * W) W)
    (hr0 : oL B st.mem r0Ptr W = a0 * b0)
    (hr1 : oL B st.mem (r0Ptr + W) W = (a0 + a1 + a2) * (b0 + b1 + b2))
    (hr2 : oL B st.mem (r0Ptr + 2 * W) W = (a0 + 2 * a1 + 4 * a2) * (b0 + 2 * b1 + 4 * b2))
    (hr3 : oL B st.mem (r0Ptr + 3 * W) W = (a0 + 3 * a1 + 9 * a2) * (b0 + 3 * b1 + 9 * b2))
    (hr4 : oL B st.mem (r0Ptr + 4 * W) W = a2 * b2)
    (hM : 100 * B + 20 < M) (haddrM : r0Ptr + 9 * W + 10 < M) :
    let c1 := a0 * b1 + a1 * b0
    let c2 := a0 * b2 + a1 * b1 + a2 * b0
    let c3 := a1 * b2 + a2 * b1
    Runs M toomInterpT123Stmt st (420 * W + 150) fun st' =>
      RE 81 st st' ∧
      (∀ a, a < r0Ptr + W ∨ (r0Ptr + 4 * W ≤ a ∧ a < r0Ptr + 5 * W) ∨ r0Ptr + 6 * W ≤ a → st'.mem a = st.mem a) ∧
      VL B st'.mem (r0Ptr + W) W ∧ VL B st'.mem (r0Ptr + 2 * W) W ∧ VL B st'.mem (r0Ptr + 3 * W) W ∧
      oL B st'.mem (r0Ptr + W) W = c1 + c2 + c3 ∧
      oL B st'.mem (r0Ptr + 2 * W) W = c1 + 2 * c2 + 4 * c3 ∧
      oL B st'.mem (r0Ptr + 3 * W) W = c1 + 3 * c2 + 9 * c3 := by
  obtain ⟨_, _, hr1e, hr2e, hr3e, _⟩ := toom3_interp_exact a0 a1 a2 b0 b1 b2
  set c1 := a0 * b1 + a1 * b0; set c2 := a0 * b2 + a1 * b1 + a2 * b0; set c3 := a1 * b2 + a2 * b1
  unfold toomInterpT123Stmt; dsimp only [stmts]
  refine Runs.weaken (T := (140 * W + 50) + ((140 * W + 50) + (140 * W + 50))) ?_ (by omega) (fun _ h => h)
  refine Runs.seq (eval_toomInterpOneTStmt (M := M) (B := B) (W := W) (r0Ptr := r0Ptr)
    (rkPtr := r0Ptr + W) (rkReg := R41) (dReg := RO) (c4mul := 1) (d := 1)
    (tk := c1 + c2 + c3) hB (by omega) (by omega) (by decide) (by decide) hstd hw hp0 hp1 hp4 ha hstd.one
    (by omega) (by omega) hv0 hv1 hv4 hr0 hr1 hr4 (by rw [hr1e]; ring) (by omega) (by omega) (by omega)) ?_
  intro s1 ⟨hreg1, hmem1, hv1_1, ht1_1⟩
  have hstd1 := hreg1.std (by decide) hstd
  have hkeep1 : ∀ p, (p + W ≤ r0Ptr + W ∨ r0Ptr + 2 * W ≤ p) → p + W ≤ r0Ptr + 5 * W →
      (VL B st.mem p W → VL B s1.mem p W) ∧ oL B s1.mem p W = oL B st.mem p W := fun p h1 h2 =>
    ⟨fun hv i hi => by rw [hmem1 (p + i) (by omega)]; exact hv i hi,
     oLC (fun i hi => hmem1 (p + i) (by omega))⟩
  refine Runs.seq (eval_toomInterpOneTStmt (M := M) (B := B) (W := W) (r0Ptr := r0Ptr)
    (rkPtr := r0Ptr + 2 * W) (rkReg := R42) (dReg := RTW) (c4mul := 16) (d := 2)
    (tk := c1 + 2 * c2 + 4 * c3) hB (by omega) (by omega) (by decide) (by decide) hstd1
    (by rw [hreg1 R4_W (by decide), hw]) (by rw [hreg1 R40 (by decide), hp0])
    (by rw [hreg1 R42 (by decide), hp2]) (by rw [hreg1 R4_P4 (by decide), hp4])
    (by rw [hreg1 R4_A (by decide), ha]) hstd1.two (by omega) (by omega)
    ((hkeep1 _ (by omega) (by omega)).1 hv0) ((hkeep1 _ (by omega) (by omega)).1 hv2) ((hkeep1 _ (by omega) (by omega)).1 hv4)
    ((hkeep1 _ (by omega) (by omega)).2.trans hr0) ((hkeep1 _ (by omega) (by omega)).2.trans hr2) ((hkeep1 _ (by omega) (by omega)).2.trans hr4)
    (by rw [hr2e]; ring) (by omega) (by omega) (by omega)) ?_
  intro s2 ⟨hreg2, hmem2, hv2_2, ht2_2⟩
  have hreg12 := hreg1.trans hreg2
  have hstd2 := hreg12.std (by decide) hstd
  have hkeep2 : ∀ p, (p + W ≤ r0Ptr + 2 * W ∨ r0Ptr + 3 * W ≤ p) → p + W ≤ r0Ptr + 5 * W →
      (VL B s1.mem p W → VL B s2.mem p W) ∧ oL B s2.mem p W = oL B s1.mem p W := fun p h1 h2 =>
    ⟨fun hv i hi => by rw [hmem2 (p + i) (by omega)]; exact hv i hi,
     oLC (fun i hi => hmem2 (p + i) (by omega))⟩
  refine Runs.weaken (eval_toomInterpOneTStmt (M := M) (B := B) (W := W) (r0Ptr := r0Ptr)
    (rkPtr := r0Ptr + 3 * W) (rkReg := R43) (dReg := RTH) (c4mul := 81) (d := 3)
    (tk := c1 + 3 * c2 + 9 * c3) hB (by omega) (by omega) (by decide) (by decide) hstd2
    (by rw [hreg12 R4_W (by decide), hw]) (by rw [hreg12 R40 (by decide), hp0])
    (by rw [hreg12 R43 (by decide), hp3]) (by rw [hreg12 R4_P4 (by decide), hp4])
    (by rw [hreg12 R4_A (by decide), ha]) hstd2.three (by omega) (by omega)
    ((hkeep2 _ (by omega) (by omega)).1 ((hkeep1 _ (by omega) (by omega)).1 hv0))
    ((hkeep2 _ (by omega) (by omega)).1 ((hkeep1 _ (by omega) (by omega)).1 hv3))
    ((hkeep2 _ (by omega) (by omega)).1 ((hkeep1 _ (by omega) (by omega)).1 hv4))
    ((hkeep2 _ (by omega) (by omega)).2.trans ((hkeep1 _ (by omega) (by omega)).2.trans hr0))
    ((hkeep2 _ (by omega) (by omega)).2.trans ((hkeep1 _ (by omega) (by omega)).2.trans hr3))
    ((hkeep2 _ (by omega) (by omega)).2.trans ((hkeep1 _ (by omega) (by omega)).2.trans hr4))
    (by rw [hr3e]; ring) (by omega) (by omega) (by omega)) (le_refl _) ?_
  intro s3 ⟨hreg3, hmem3, hv3_3, ht3_3⟩
  have hm_r1 : ∀ i < W, s3.mem (r0Ptr + W + i) = s1.mem (r0Ptr + W + i) := fun i hi => by
    rw [hmem3 _ (by omega), hmem2 _ (by omega)]
  have hm_r2 : ∀ i < W, s3.mem (r0Ptr + 2 * W + i) = s2.mem (r0Ptr + 2 * W + i) := fun i hi =>
    hmem3 _ (by omega)
  exact ⟨hreg12.trans hreg3,
    fun a ha => by rw [hmem3 a (by omega), hmem2 a (by omega), hmem1 a (by omega)],
    fun i hi => by rw [hm_r1 i hi]; exact hv1_1 i hi,
    fun i hi => by rw [hm_r2 i hi]; exact hv2_2 i hi,
    hv3_3, by rw [oLC hm_r1, ht1_1], by rw [oLC hm_r2, ht2_2], ht3_3⟩
def toomInterpC3Stmt : Stmt :=
  stmts [
    biSubStmt R42 R41 R4_A R4_W,
    biSubStmt R43 R42 R4_B R4_W,
    biSubStmt R4_B R4_A R4H R4_W,
    biDivSmallStmt R4H R4_W RTW
  ]
lemma eval_toomInterpC3Stmt {M B W r0Ptr c1 c2 c3 : ℕ} {st : State}
    (hB : 32 ≤ B) (hstd : SR B st) (hw : st.reg R4_W = W)
    (hp1 : st.reg R41 = r0Ptr + W) (hp2 : st.reg R42 = r0Ptr + 2 * W) (hp3 : st.reg R43 = r0Ptr + 3 * W)
    (ha : st.reg R4_A = r0Ptr + 5 * W) (hb : st.reg R4_B = r0Ptr + 6 * W) (hhip : st.reg R4H = r0Ptr + 7 * W)
    (hv1 : VL B st.mem (r0Ptr + W) W) (hv2 : VL B st.mem (r0Ptr + 2 * W) W) (hv3 : VL B st.mem (r0Ptr + 3 * W) W)
    (ht1 : oL B st.mem (r0Ptr + W) W = c1 + c2 + c3)
    (ht2 : oL B st.mem (r0Ptr + 2 * W) W = c1 + 2 * c2 + 4 * c3)
    (ht3 : oL B st.mem (r0Ptr + 3 * W) W = c1 + 3 * c2 + 9 * c3)
    (hM : 100 * B + 20 < M) (haddrM : r0Ptr + 9 * W + 10 < M) :
    Runs M toomInterpC3Stmt st (140 * W + 40) fun st' =>
      RE 81 st st' ∧ ME (r0Ptr + 5 * W) (r0Ptr + 8 * W) st st' ∧
      VL B st'.mem (r0Ptr + 5 * W) W ∧ VL B st'.mem (r0Ptr + 7 * W) W ∧
      oL B st'.mem (r0Ptr + 5 * W) W = c2 + 3 * c3 ∧ oL B st'.mem (r0Ptr + 7 * W) W = c3 := by
  obtain ⟨s1, t1, h1, ht1', hr1, hm1, hva1, hma1⟩ :=
    eval_biSubStmt (M := M) (B := B) (aReg := R42) (bReg := R41) (dstReg := R4_A) (lenReg := R4_W)
      (aPtr := r0Ptr + 2 * W) (bPtr := r0Ptr + W) (dstPtr := r0Ptr + 5 * W) (len := W) (st := st)
      (by omega) (by decide) (by decide) (by decide) (by decide) hstd.z hstd.one hstd.base hp2 hp1 ha hw
      (Or.inr (Or.inl (by omega))) (Or.inr (Or.inl (by omega))) hv2 hv1 (by rw [ht1, ht2]; omega) (by omega) (by omega)
  have hma1' : oL B s1.mem (r0Ptr + 5 * W) W = c2 + 3 * c3 := by rw [hma1, ht2, ht1]; omega
  have hr1' : RE 81 st s1 := RE.mono (by decide) hr1
  have hstd1 := hr1'.std (by decide) hstd
  obtain ⟨s2, t2, h2, ht2', hr2, hm2, hvb2, hmb2⟩ :=
    eval_biSubStmt (M := M) (B := B) (aReg := R43) (bReg := R42) (dstReg := R4_B) (lenReg := R4_W)
      (aPtr := r0Ptr + 3 * W) (bPtr := r0Ptr + 2 * W) (dstPtr := r0Ptr + 6 * W) (len := W) (st := s1)
      (by omega) (by decide) (by decide) (by decide) (by decide) hstd1.z hstd1.one hstd1.base
      (by rw [hr1' R43 (by decide), hp3]) (by rw [hr1' R42 (by decide), hp2])
      (by rw [hr1' R4_B (by decide), hb]) (by rw [hr1' R4_W (by decide), hw])
      (Or.inr (Or.inl (by omega))) (Or.inr (Or.inl (by omega)))
      (ME.valid hm1 hv3 (by omega)) (ME.valid hm1 hv2 (by omega))
      (by rw [ME.val hm1 (p := r0Ptr + 2 * W) (by omega), ME.val hm1 (p := r0Ptr + 3 * W) (by omega), ht2, ht3]; omega)
      (by omega) (by omega)
  have hmb2' : oL B s2.mem (r0Ptr + 6 * W) W = c2 + 5 * c3 := by
    rw [hmb2, ME.val hm1 (p := r0Ptr + 3 * W) (by omega), ME.val hm1 (p := r0Ptr + 2 * W) (by omega), ht3, ht2]; omega
  have hr12 : RE 81 st s2 := hr1'.trans (RE.mono (by decide) hr2)
  have hstd2 := hr12.std (by decide) hstd
  obtain ⟨s3, t3, h3, ht3', hr3, hm3, hvhip3, hmhip3⟩ :=
    eval_biSubStmt (M := M) (B := B) (aReg := R4_B) (bReg := R4_A) (dstReg := R4H) (lenReg := R4_W)
      (aPtr := r0Ptr + 6 * W) (bPtr := r0Ptr + 5 * W) (dstPtr := r0Ptr + 7 * W) (len := W) (st := s2)
      (by omega) (by decide) (by decide) (by decide) (by decide) hstd2.z hstd2.one hstd2.base
      (by rw [hr12 R4_B (by decide), hb]) (by rw [hr12 R4_A (by decide), ha])
      (by rw [hr12 R4H (by decide), hhip]) (by rw [hr12 R4_W (by decide), hw])
      (Or.inr (Or.inl (by omega))) (Or.inr (Or.inl (by omega)))
      hvb2 (ME.valid hm2 hva1 (by omega))
      (by rw [ME.val hm2 (p := r0Ptr + 5 * W) (by omega), hma1', hmb2']; omega) (by omega) (by omega)
  have hmhip3' : oL B s3.mem (r0Ptr + 7 * W) W = 2 * c3 := by
    rw [hmhip3, hmb2', ME.val hm2 (p := r0Ptr + 5 * W) (by omega), hma1']; omega
  have hr13 : RE 81 st s3 := hr12.trans (RE.mono (by decide) hr3)
  have hstd3 := hr13.std (by decide) hstd
  obtain ⟨s4, t4, h4, ht4', hr4, hm4, hvhip4, hmhip4⟩ :=
    eval_biDivSmallStmt (M := M) (B := B) (bufReg := R4H) (lenReg := R4_W) (dReg := RTW)
      (bufPtr := r0Ptr + 7 * W) (len := W) (d := 2) (st := s3)
      (by omega) (by omega) (by decide) (by decide) (by decide)
      hstd3.z hstd3.one hstd3.base (by rw [hr13 R4H (by decide), hhip])
      (by rw [hr13 R4_W (by decide), hw]) hstd3.two hvhip3 (by rw [hmhip3']; exact ⟨c3, rfl⟩) (by omega) (by omega)
  have hm14 : ME (r0Ptr + 6 * W) (r0Ptr + 8 * W) s1 s4 := fun a ha => by
    rw [hm4 a (by omega), hm3 a (by omega), hm2 a (by omega)]
  exact ⟨s4, t1 + (t2 + (t3 + t4)), Eval.seq h1 (Eval.seq h2 (Eval.seq h3 h4)), by omega,
    hr13.trans (RE.mono (by decide) hr4),
    fun a ha => by rw [hm14 a (by omega), hm1 a (by omega)],
    hm14.valid hva1 (by omega), hvhip4, (hm14.val (by omega)).trans hma1',
    by rw [hmhip4, hmhip3', Nat.mul_div_cancel_left _ (by omega)]⟩
def toomInterpC12Stmt : Stmt :=
  stmts [
    biMulSmallZeroStmt R4H R4_HIQ R4_W 3,
    biSubStmt R4_A R4_HIQ R4_A R4_W,
    biSubStmt R41 R4_A R41 R4_W,
    biSubStmt R41 R4H R41 R4_W
  ]
lemma eval_toomInterpC12Stmt {M B W r0Ptr c1 c2 c3 : ℕ} {st : State}
    (hB : 32 ≤ B) (hstd : SR B st) (hw : st.reg R4_W = W)
    (hp1 : st.reg R41 = r0Ptr + W) (ha : st.reg R4_A = r0Ptr + 5 * W)
    (hhip : st.reg R4H = r0Ptr + 7 * W) (hhiq : st.reg R4_HIQ = r0Ptr + 8 * W)
    (hv1 : VL B st.mem (r0Ptr + W) W) (hva : VL B st.mem (r0Ptr + 5 * W) W)
    (hvhip : VL B st.mem (r0Ptr + 7 * W) W)
    (ht1 : oL B st.mem (r0Ptr + W) W = c1 + c2 + c3)
    (ha_val : oL B st.mem (r0Ptr + 5 * W) W = c2 + 3 * c3)
    (hhip_val : oL B st.mem (r0Ptr + 7 * W) W = c3)
    (hM : 100 * B + 20 < M) (haddrM : r0Ptr + 9 * W + 10 < M) :
    Runs M toomInterpC12Stmt st (140 * W + 40) fun st' =>
      RE 81 st st' ∧
      (∀ a, a < r0Ptr + W ∨ (r0Ptr + 2 * W ≤ a ∧ a < r0Ptr + 5 * W) ∨ (r0Ptr + 6 * W ≤ a ∧ a < r0Ptr + 8 * W) ∨ r0Ptr + 9 * W ≤ a → st'.mem a = st.mem a) ∧
      VL B st'.mem (r0Ptr + W) W ∧ VL B st'.mem (r0Ptr + 5 * W) W ∧
      oL B st'.mem (r0Ptr + W) W = c1 ∧ oL B st'.mem (r0Ptr + 5 * W) W = c2 := by
  have h3c3 : 3 * c3 < B ^ W := lt_of_le_of_lt (by omega : 3 * c3 ≤ c2 + 3 * c3) (ha_val ▸ oLL (by omega) hva)
  obtain ⟨s1, t1, h1, ht1', hr1, hm1, hvq1, hmq1⟩ :=
    eval_biMulSmallZeroStmt (M := M) (B := B) (srcReg := R4H) (dstReg := R4_HIQ) (lenReg := R4_W)
      (src := r0Ptr + 7 * W) (dst := r0Ptr + 8 * W) (len := W) (c := 3) (st := st)
      (by omega) (by decide) (by decide) (by decide) hstd hhip hhiq hw (Or.inl (by omega))
      hvhip (by rw [hhip_val]; exact h3c3) (by omega) (by omega)
  rw [hhip_val] at hmq1
  have hstd1 := hr1.std (by decide) hstd
  obtain ⟨s2, t2, h2, ht2', hr2, hm2, hva2, hma2⟩ :=
    eval_biSubStmt (M := M) (B := B) (aReg := R4_A) (bReg := R4_HIQ) (dstReg := R4_A) (lenReg := R4_W)
      (aPtr := r0Ptr + 5 * W) (bPtr := r0Ptr + 8 * W) (dstPtr := r0Ptr + 5 * W) (len := W) (st := s1)
      (by omega) (by decide) (by decide) (by decide) (by decide) hstd1.z hstd1.one hstd1.base
      (by rw [hr1 R4_A (by decide), ha]) (by rw [hr1 R4_HIQ (by decide), hhiq])
      (by rw [hr1 R4_A (by decide), ha]) (by rw [hr1 R4_W (by decide), hw])
      (Or.inl rfl) (Or.inr (Or.inr (by omega))) (hm1.valid hva (by omega)) hvq1
      (by rw [hm1.val (p := r0Ptr + 5 * W) (by omega), ha_val, hmq1]; omega) (by omega) (by omega)
  have hma2' : oL B s2.mem (r0Ptr + 5 * W) W = c2 := by
    rw [hma2, hm1.val (p := r0Ptr + 5 * W) (by omega), ha_val, hmq1]; omega
  have hr12 : RE 81 st s2 := hr1.trans (RE.mono (by decide) hr2)
  have hstd2 := hr12.std (by decide) hstd
  have hm02 : ME (r0Ptr + 5 * W) (r0Ptr + 9 * W) st s2 :=
    ME.trans (ME.mono (by omega) (by omega) hm1) (ME.mono (le_refl _) (by omega) hm2)
  obtain ⟨s3, t3, h3, ht3', hr3, hm3, hv1_3, hm1_3⟩ :=
    eval_biSubStmt (M := M) (B := B) (aReg := R41) (bReg := R4_A) (dstReg := R41) (lenReg := R4_W)
      (aPtr := r0Ptr + W) (bPtr := r0Ptr + 5 * W) (dstPtr := r0Ptr + W) (len := W) (st := s2)
      (by omega) (by decide) (by decide) (by decide) (by decide) hstd2.z hstd2.one hstd2.base
      (by rw [hr12 R41 (by decide), hp1]) (by rw [hr12 R4_A (by decide), ha])
      (by rw [hr12 R41 (by decide), hp1]) (by rw [hr12 R4_W (by decide), hw])
      (Or.inl rfl) (Or.inr (Or.inr (by omega))) (hm02.valid hv1 (by omega)) hva2
      (by rw [hm02.val (p := r0Ptr + W) (by omega), ht1, hma2']; omega) (by omega) (by omega)
  have hm1_3' : oL B s3.mem (r0Ptr + W) W = c1 + c3 := by
    rw [hm1_3, hm02.val (p := r0Ptr + W) (by omega), ht1, hma2']; omega
  have hr13 : RE 81 st s3 := hr12.trans (RE.mono (by decide) hr3)
  have hstd3 := hr13.std (by decide) hstd
  have hm_hip3 : ∀ a, r0Ptr + 7 * W ≤ a ∧ a < r0Ptr + 8 * W → s3.mem a = st.mem a := fun a h => by
    rw [hm3 a (by omega), hm2 a (by omega), hm1 a (by omega)]
  have hvhip3 : VL B s3.mem (r0Ptr + 7 * W) W := fun i hi => by rw [hm_hip3 _ (by omega)]; exact hvhip i hi
  have hhip3 : oL B s3.mem (r0Ptr + 7 * W) W = c3 := (oLC (fun i hi => hm_hip3 _ (by omega))).trans hhip_val
  obtain ⟨s4, t4, h4, ht4', hr4, hm4, hv1_4, hm1_4⟩ :=
    eval_biSubStmt (M := M) (B := B) (aReg := R41) (bReg := R4H) (dstReg := R41) (lenReg := R4_W)
      (aPtr := r0Ptr + W) (bPtr := r0Ptr + 7 * W) (dstPtr := r0Ptr + W) (len := W) (st := s3)
      (by omega) (by decide) (by decide) (by decide) (by decide) hstd3.z hstd3.one hstd3.base
      (by rw [hr13 R41 (by decide), hp1]) (by rw [hr13 R4H (by decide), hhip])
      (by rw [hr13 R41 (by decide), hp1]) (by rw [hr13 R4_W (by decide), hw])
      (Or.inl rfl) (Or.inr (Or.inr (by omega))) hv1_3 hvhip3 (by rw [hm1_3', hhip3]; omega) (by omega) (by omega)
  have hm24 : ME (r0Ptr + W) (r0Ptr + 2 * W) s2 s4 :=
    ME.trans (ME.mono (le_refl _) (by omega) hm3) (ME.mono (le_refl _) (by omega) hm4)
  exact ⟨s4, t1 + (t2 + (t3 + t4)), Eval.seq h1 (Eval.seq h2 (Eval.seq h3 h4)), by omega,
    hr13.trans (RE.mono (by decide) hr4),
    fun a ha => by rw [hm4 a (by omega), hm3 a (by omega), hm2 a (by omega), hm1 a (by omega)],
    hv1_4, hm24.valid hva2 (by omega),
    by rw [hm1_4, hm1_3', hhip3]; omega, (hm24.val (by omega)).trans hma2'⟩
def toomInterpC123Stmt : Stmt := stmts [toomInterpC3Stmt, toomInterpC12Stmt]
lemma eval_toomInterpC123Stmt {M B W r0Ptr c1 c2 c3 : ℕ} {st : State}
    (hB : 32 ≤ B) (hstd : SR B st) (hw : st.reg R4_W = W)
    (hp1 : st.reg R41 = r0Ptr + W) (hp2 : st.reg R42 = r0Ptr + 2 * W) (hp3 : st.reg R43 = r0Ptr + 3 * W)
    (ha : st.reg R4_A = r0Ptr + 5 * W) (hb : st.reg R4_B = r0Ptr + 6 * W)
    (hhip : st.reg R4H = r0Ptr + 7 * W) (hhiq : st.reg R4_HIQ = r0Ptr + 8 * W)
    (hv1 : VL B st.mem (r0Ptr + W) W) (hv2 : VL B st.mem (r0Ptr + 2 * W) W) (hv3 : VL B st.mem (r0Ptr + 3 * W) W)
    (ht1 : oL B st.mem (r0Ptr + W) W = c1 + c2 + c3)
    (ht2 : oL B st.mem (r0Ptr + 2 * W) W = c1 + 2 * c2 + 4 * c3)
    (ht3 : oL B st.mem (r0Ptr + 3 * W) W = c1 + 3 * c2 + 9 * c3)
    (hM : 100 * B + 20 < M) (haddrM : r0Ptr + 9 * W + 10 < M) :
    Runs M toomInterpC123Stmt st (280 * W + 80) fun st' =>
      RE 81 st st' ∧
      (∀ a, a < r0Ptr + W ∨ (r0Ptr + 2 * W ≤ a ∧ a < r0Ptr + 5 * W) ∨ r0Ptr + 9 * W ≤ a → st'.mem a = st.mem a) ∧
      VL B st'.mem (r0Ptr + W) W ∧ VL B st'.mem (r0Ptr + 5 * W) W ∧ VL B st'.mem (r0Ptr + 7 * W) W ∧
      oL B st'.mem (r0Ptr + W) W = c1 ∧ oL B st'.mem (r0Ptr + 5 * W) W = c2 ∧ oL B st'.mem (r0Ptr + 7 * W) W = c3 := by
  unfold toomInterpC123Stmt; dsimp only [stmts]
  refine Runs.weaken (T := (140 * W + 40) + (140 * W + 40)) ?_ (by omega) (fun _ h => h)
  refine Runs.seq (eval_toomInterpC3Stmt hB hstd hw hp1 hp2 hp3 ha hb hhip hv1 hv2 hv3 ht1 ht2 ht3 hM haddrM) ?_
  intro s1 ⟨hreg1, hmem1, hva1, hvhip1, hma1, hmhip1⟩
  refine Runs.weaken (eval_toomInterpC12Stmt hB (hreg1.std (by decide) hstd)
    (by rw [hreg1 R4_W (by decide), hw]) (by rw [hreg1 R41 (by decide), hp1])
    (by rw [hreg1 R4_A (by decide), ha]) (by rw [hreg1 R4H (by decide), hhip])
    (by rw [hreg1 R4_HIQ (by decide), hhiq])
    (hmem1.valid hv1 (by omega)) hva1 hvhip1 ((hmem1.val (by omega)).trans ht1) hma1 hmhip1 hM haddrM) (le_refl _) ?_
  intro s2 ⟨hreg2, hmem2, hv1_2, hva2, hm1_2, hma2⟩
  have hkeep : ∀ i < W, s2.mem (r0Ptr + 7 * W + i) = s1.mem (r0Ptr + 7 * W + i) := fun i hi => hmem2 _ (by omega)
  exact ⟨hreg1.trans hreg2, fun a ha => by rw [hmem2 a (by omega), hmem1 a (by omega)],
    hv1_2, hva2, fun i hi => by rw [hkeep i hi]; exact hvhip1 i hi,
    hm1_2, hma2, (oLC hkeep).trans hmhip1⟩
def toomRecAddStepStmt (srcReg srcLenReg : ℕ) (k : ℕ) : Stmt :=
  .seq (hSet R4_HIQ (eM (eC k) (eR R4_M))) (biAddShiftedStmt srcReg srcLenReg R4O R4_HIQ R42)
def toomRecInitStmt : Stmt :=
  stmts [
    hSet R42 (eM (eC 6) (eR R4_M)),
    bZS R4O R42,
    hSet R43 (eM (eC 2) (eR R4_M)),
    bCS R40 R4O R43,
    hSet R4_B (eA (eM (eC 2) (eR R4_M)) (eC 1)),
    biAddShiftedStmt R41 R4_B R4O R4_M R42
  ]
def toomRecTailStmt : Stmt :=
  stmts [
    toomRecAddStepStmt R4_A R4_B 2,
    toomRecAddStepStmt R4H R4_B 3,
    toomRecAddStepStmt R4_P4 R43 4
  ]
def toomRecombineStmt : Stmt := .seq toomRecInitStmt toomRecTailStmt
lemma oLTL {B : ℕ} {mem : ℕ → ℕ} {ptr len1 len2 : ℕ} (hle : len1 ≤ len2)
    (hlt : oL B mem ptr len2 < B ^ len1) :
    oL B mem ptr len1 = oL B mem ptr len2 := by
  have heq : len2 = len1 + (len2 - len1) := by omega
  rw [heq, ofLimbs_add] at hlt ⊢
  have hhi0 : oL B mem (ptr + len1) (len2 - len1) = 0 := by
    by_contra hne
    have : B ^ len1 ≤ oL B mem (ptr + len1) (len2 - len1) * B ^ len1 := by
      simpa using Nat.mul_le_mul_right (B ^ len1) (by omega : 1 ≤ oL B mem (ptr + len1) (len2 - len1))
    omega
  rw [hhi0, zero_mul, Nat.add_zero]
lemma eval_toomRecAddStep {M B k m outPtr srcPtr srcLen srcVal curVal srcReg srcLenReg : ℕ} {st : State}
    (hB : 2 ≤ B) (hsrc_lt : srcReg < 81) (hlen_lt : srcLenReg < 81)
    (hsrc_ne : srcReg ≠ R4_HIQ) (hlen_ne : srcLenReg ≠ R4_HIQ)
    (hstd : SR B st) (hm : st.reg R4_M = m) (hout : st.reg R4O = outPtr) (hp2 : st.reg R42 = 6 * m)
    (hsrc : st.reg srcReg = srcPtr) (hsl : st.reg srcLenReg = srcLen)
    (hle : k * m + srcLen ≤ 6 * m) (hdisj : srcPtr + srcLen ≤ outPtr ∨ outPtr + 6 * m ≤ srcPtr)
    (hvs : VL B st.mem srcPtr srcLen) (hvd : VL B st.mem outPtr (6 * m))
    (hsrcVal : oL B st.mem srcPtr srcLen = srcVal) (hcurVal : oL B st.mem outPtr (6 * m) = curVal)
    (hno_ovf : curVal + srcVal * B ^ (k * m) < B ^ (6 * m))
    (hkM : k < M) (hkmM : k * m < M) (hM : 2 * B + 4 < M) (haddrM : max (srcPtr + srcLen) (outPtr + 6 * m) + 4 < M) :
    Runs M (toomRecAddStepStmt srcReg srcLenReg k) st (30 * (6 * m) + 40) fun st' =>
      (∀ r < 81, r ≠ R4_HIQ → st'.reg r = st.reg r) ∧ ME outPtr (outPtr + 6 * m) st st' ∧
      VL B st'.mem outPtr (6 * m) ∧ oL B st'.mem outPtr (6 * m) = curVal + srcVal * B ^ (k * m) := by
  obtain ⟨s1, h1, hm1, hd1, hr1⟩ := eval_hSet (M := M) (dst := R4_HIQ) (e := eM (eC k) (eR R4_M)) (st := st)
    (by decide) (by simp [eM, eC, eR, Expr.usesLt]) hstd.z
    ⟨by simp [eC, Expr.safe]; omega, by simp [eR, Expr.safe, hm]; omega, by simp [eC, eR, Expr.eval, hm]; omega⟩
    (by simp [eM, eC, eR, Expr.eval, hm]; omega)
  have hd1' : s1.reg R4_HIQ = k * m := by rw [hd1]; simp [eM, eC, eR, Expr.eval, hm]
  have hstd1 : SR B s1 := hstd.of_eq (fun r hr => hr1 r (by omega) (by dsimp only [R4_HIQ]; omega))
  obtain ⟨s2, t2, h2, ht2, hr2, hfr2, hvd2, hval2⟩ :=
    eval_biAddShiftedStmt (M := M) (B := B) (srcReg := srcReg) (srcLenReg := srcLenReg)
      (dstReg := R4O) (offReg := R4_HIQ) (dstLenReg := R42)
      (src := srcPtr) (srcLen := srcLen) (dst := outPtr) (off := k * m) (dstLen := 6 * m) (st := s1)
      hB hsrc_lt hlen_lt (by decide) (by decide) (by decide) hstd1
      (by rw [hr1 srcReg (by omega) hsrc_ne, hsrc])
      (by rw [hr1 srcLenReg (by omega) hlen_ne, hsl])
      (by rw [hr1 R4O (by decide) (by decide), hout]) hd1' (by rw [hr1 R42 (by decide) (by decide), hp2])
      hle hdisj (by rw [hm1]; exact hvs) (by rw [hm1]; exact hvd)
      (by rw [hm1, hcurVal, hsrcVal]; exact hno_ovf) hM haddrM
  exact ⟨s2, _ + t2, Eval.seq h1 h2, by dsimp [Expr.cost, eM, eC, eR]; omega,
    fun r h hne => by rw [hr2 r h, hr1 r (by omega) hne],
    fun a ha => by rw [hfr2 a (by omega), hm1], hvd2, by rw [hval2, hm1, hcurVal, hsrcVal]⟩
lemma eval_toomRecInitStmt {M B m outPtr r0Ptr c0 c1 : ℕ} {st : State}
    (hB : 32 ≤ B) (hm_pos : 1 ≤ m) (hstd : SR B st)
    (hm : st.reg R4_M = m) (hout : st.reg R4O = outPtr)
    (hp0 : st.reg R40 = r0Ptr) (hp1 : st.reg R41 = r0Ptr + (2 * m + 2))
    (hdisj : outPtr + 6 * m ≤ r0Ptr ∨ r0Ptr + 9 * (2 * m + 2) ≤ outPtr)
    (hv0 : VL B st.mem r0Ptr (2 * m)) (hv1 : VL B st.mem (r0Ptr + (2 * m + 2)) (2 * m + 1))
    (hc0 : oL B st.mem r0Ptr (2 * m) = c0) (hc1 : oL B st.mem (r0Ptr + (2 * m + 2)) (2 * m + 1) = c1)
    (hno_ovf : c0 + c1 * B ^ m < B ^ (6 * m))
    (hM : 2 * B + 10 < M) (haddrM : max (outPtr + 6 * m) (r0Ptr + 9 * (2 * m + 2)) + 10 < M) :
    Runs M toomRecInitStmt st (320 * m + 100) fun st' =>
      (∀ r < 78, r ≠ R4_B → st'.reg r = st.reg r) ∧
      st'.reg R42 = 6 * m ∧ st'.reg R43 = 2 * m ∧ st'.reg R4_B = 2 * m + 1 ∧
      st'.reg R4_P4 = st.reg R4_P4 ∧
      ME outPtr (outPtr + 6 * m) st st' ∧ VL B st'.mem outPtr (6 * m) ∧
      oL B st'.mem outPtr (6 * m) = c0 + c1 * B ^ m := by
  set W := 2 * m + 2
  obtain ⟨s1, h1, hm1, hd1, hr1⟩ := eval_hSet (M := M) (dst := R42) (e := eM (eC 6) (eR R4_M)) (st := st)
    (by decide) (by simp [eM, eC, eR, Expr.usesLt]) hstd.z
    ⟨by simp [eC, Expr.safe]; omega, by simp [eR, Expr.safe, hm]; omega, by simp [eC, eR, Expr.eval, hm]; omega⟩
    (by simp [eM, eC, eR, Expr.eval, hm]; omega)
  have hd1' : s1.reg R42 = 6 * m := by rw [hd1]; simp [eM, eC, eR, Expr.eval, hm]
  obtain ⟨s2, t2, h2, ht2, hr2, hm2⟩ := ebZS (M := M) (ptrReg := R4O) (lenReg := R42)
    (ptr := outPtr) (len := 6 * m) (st := s1) (by decide) (by decide)
    (by rw [hr1 RZ (by decide) (by decide), hstd.z]) (by rw [hr1 RO (by decide) (by decide), hstd.one])
    (by rw [hr1 R4O (by decide) (by decide), hout]) hd1' (by omega)
  have hs2_reg : RE 78 st s2 := fun r h => by rw [hr2 r (by omega), hr1 r (by omega) (by dsimp only [R42]; omega)]
  have hs2_p2 : s2.reg R42 = 6 * m := by rw [hr2 R42 (by decide), hd1']
  obtain ⟨s3, h3, hm3, hd3, hr3⟩ := eval_hSet (M := M) (dst := R43) (e := eM (eC 2) (eR R4_M)) (st := s2)
    (by decide) (by simp [eM, eC, eR, Expr.usesLt]) (by rw [hs2_reg RZ (by decide), hstd.z])
    ⟨by simp [eC, Expr.safe]; omega, by simp [eR, Expr.safe, hs2_reg R4_M (by decide), hm]; omega,
     by simp [eC, eR, Expr.eval, hs2_reg R4_M (by decide), hm]; omega⟩
    (by simp [eM, eC, eR, Expr.eval, hs2_reg R4_M (by decide), hm]; omega)
  have hd3' : s3.reg R43 = 2 * m := by rw [hd3]; simp [eM, eC, eR, Expr.eval, hs2_reg R4_M (by decide), hm]
  obtain ⟨s4, t4, h4, ht4, hr4, hm4⟩ := ebCS (M := M) (srcReg := R40) (dstReg := R4O) (lenReg := R43)
    (src := r0Ptr) (dst := outPtr) (len := 2 * m) (st := s3) (by decide) (by decide) (by decide)
    (by rw [hr3 RZ (by decide) (by decide), hs2_reg RZ (by decide), hstd.z])
    (by rw [hr3 RO (by decide) (by decide), hs2_reg RO (by decide), hstd.one])
    (by rw [hr3 R40 (by decide) (by decide), hs2_reg R40 (by decide), hp0])
    (by rw [hr3 R4O (by decide) (by decide), hs2_reg R4O (by decide), hout]) hd3' (by omega) (by omega)
  have hs4_mem : ME outPtr (outPtr + 6 * m) st s4 := fun a ha => by
    rw [hm4 a, if_neg (by omega), hm3, hm2 a, if_neg (by omega), hm1]
  have hvd4 : VL B s4.mem outPtr (6 * m) := fun i hi => by
    rw [hm4 (outPtr + i)]
    by_cases h2m : i < 2 * m
    · rw [if_pos (by omega), Nat.add_sub_cancel_left, hm3, hm2 (r0Ptr + i), if_neg (by omega), hm1]; exact hv0 i h2m
    · rw [if_neg (by omega), hm3, hm2 (outPtr + i), if_pos (by omega)]; omega
  have hval4 : oL B s4.mem outPtr (6 * m) = c0 := by
    rw [oLZT (l1 := 2 * m) (by omega) (fun i hi1 hi2 => by
      rw [hm4 (outPtr + i), if_neg (by omega), hm3, hm2 (outPtr + i), if_pos (by omega)])]
    rw [← hc0]; apply oLCS; intro i hi
    rw [hm4 (outPtr + i), if_pos (by omega), Nat.add_sub_cancel_left, hm3, hm2 (r0Ptr + i), if_neg (by omega), hm1]
  have hs4_reg : RE 78 st s4 := fun r h => by rw [hr4 r (by omega), hr3 r (by omega) (by dsimp only [R43]; omega), hs2_reg r h]
  have hs4_p2 : s4.reg R42 = 6 * m := by rw [hr4 R42 (by decide), hr3 R42 (by decide) (by decide), hs2_p2]
  have hs4_p3 : s4.reg R43 = 2 * m := by rw [hr4 R43 (by decide), hd3']
  obtain ⟨s5, h5, hm5, hd5, hr5⟩ := eval_hSet (M := M) (dst := R4_B) (e := eA (eM (eC 2) (eR R4_M)) (eC 1)) (st := s4)
    (by decide) (by simp [eA, eM, eC, eR, Expr.usesLt]) (by rw [hs4_reg RZ (by decide), hstd.z])
    ⟨⟨by simp [eC, Expr.safe]; omega, by simp [eR, Expr.safe, hs4_reg R4_M (by decide), hm]; omega,
      by simp [eC, eR, Expr.eval, hs4_reg R4_M (by decide), hm]; omega⟩,
     by simp [eC, Expr.safe]; omega, by simp [eM, eC, eR, Expr.eval, hs4_reg R4_M (by decide), hm]; omega⟩
    (by simp [eA, eM, eC, eR, Expr.eval, hs4_reg R4_M (by decide), hm]; omega)
  have hd5' : s5.reg R4_B = 2 * m + 1 := by rw [hd5]; simp [eA, eM, eC, eR, Expr.eval, hs4_reg R4_M (by decide), hm]
  have hs5_reg : ∀ r < 78, r ≠ R4_B → s5.reg r = st.reg r := fun r h hne => by rw [hr5 r (by omega) hne, hs4_reg r h]
  have hs5_std : SR B s5 := hstd.of_eq (fun r hr => hs5_reg r (by omega) (by dsimp only [R4_B]; omega))
  have hs5_mem : ME outPtr (outPtr + 6 * m) st s5 := fun a ha => by rw [hm5, hs4_mem a ha]
  have hv1_5 : VL B s5.mem (r0Ptr + W) (2 * m + 1) := hs5_mem.valid hv1 (by omega)
  have hc1_5 : oL B s5.mem (r0Ptr + W) (2 * m + 1) = c1 := (hs5_mem.val (by omega)).trans hc1
  obtain ⟨s6, t6, h6, ht6, hr6, hfr6, hvd6, hval6⟩ :=
    eval_biAddShiftedStmt (M := M) (B := B) (srcReg := R41) (srcLenReg := R4_B) (dstReg := R4O)
      (offReg := R4_M) (dstLenReg := R42) (src := r0Ptr + W) (srcLen := 2 * m + 1)
      (dst := outPtr) (off := m) (dstLen := 6 * m) (st := s5)
      (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) hs5_std
      (by rw [hs5_reg R41 (by decide) (by decide), hp1]) hd5'
      (by rw [hs5_reg R4O (by decide) (by decide), hout]) (by rw [hs5_reg R4_M (by decide) (by decide), hm])
      (by rw [hr5 R42 (by decide) (by decide), hs4_p2]) (by omega) (by omega) hv1_5 (by rw [hm5]; exact hvd4)
      (by rw [hc1_5, hm5, hval4]; exact hno_ovf) (by omega) (by omega)
  exact ⟨s6, _ + (t2 + (_ + (t4 + (_ + t6)))), Eval.seq h1 (Eval.seq h2 (Eval.seq h3 (Eval.seq h4 (Eval.seq h5 h6)))),
    by dsimp [Expr.cost, eA, eM, eC, eR]; omega,
    fun r h hne => by rw [hr6 r (by omega), hs5_reg r h hne],
    by rw [hr6 R42 (by decide), hr5 R42 (by decide) (by decide), hs4_p2],
    by rw [hr6 R43 (by decide), hr5 R43 (by decide) (by decide), hs4_p3],
    by rw [hr6 R4_B (by decide), hd5'],
    by rw [hr6 R4_P4 (by decide), hr5 R4_P4 (by decide) (by decide), hr4 R4_P4 (by decide),
      hr3 R4_P4 (by decide) (by decide), hr2 R4_P4 (by decide), hr1 R4_P4 (by decide) (by decide)],
    hs5_mem.trans (ME.mono (by omega) (le_refl _) hfr6), hvd6, by rw [hval6, hc1_5, hm5, hval4]⟩
lemma eval_toomRecTailStmt {M B m outPtr r0Ptr curVal c2 c3 c4 : ℕ} {st : State}
    (hB : 32 ≤ B) (hm_pos : 1 ≤ m) (hstd : SR B st)
    (hm : st.reg R4_M = m) (hout : st.reg R4O = outPtr)
    (hp2 : st.reg R42 = 6 * m) (hp3 : st.reg R43 = 2 * m) (hb : st.reg R4_B = 2 * m + 1)
    (hp4 : st.reg R4_P4 = r0Ptr + 4 * (2 * m + 2)) (ha : st.reg R4_A = r0Ptr + 5 * (2 * m + 2))
    (hhip : st.reg R4H = r0Ptr + 7 * (2 * m + 2))
    (hdisj : outPtr + 6 * m ≤ r0Ptr ∨ r0Ptr + 9 * (2 * m + 2) ≤ outPtr)
    (hvd : VL B st.mem outPtr (6 * m)) (hcur : oL B st.mem outPtr (6 * m) = curVal)
    (hva : VL B st.mem (r0Ptr + 5 * (2 * m + 2)) (2 * m + 1))
    (hvhip : VL B st.mem (r0Ptr + 7 * (2 * m + 2)) (2 * m + 1))
    (hv4 : VL B st.mem (r0Ptr + 4 * (2 * m + 2)) (2 * m))
    (hc2 : oL B st.mem (r0Ptr + 5 * (2 * m + 2)) (2 * m + 1) = c2)
    (hc3 : oL B st.mem (r0Ptr + 7 * (2 * m + 2)) (2 * m + 1) = c3)
    (hc4 : oL B st.mem (r0Ptr + 4 * (2 * m + 2)) (2 * m) = c4)
    (hno_ovf : curVal + c2 * B ^ (2 * m) + c3 * B ^ (3 * m) + c4 * B ^ (4 * m) < B ^ (6 * m))
    (hM : 2 * B + 10 < M) (haddrM : max (outPtr + 6 * m) (r0Ptr + 9 * (2 * m + 2)) + 10 < M) :
    Runs M toomRecTailStmt st (580 * m + 140) fun st' =>
      (∀ r < 81, r ≠ R4_HIQ → st'.reg r = st.reg r) ∧ ME outPtr (outPtr + 6 * m) st st' ∧
      VL B st'.mem outPtr (6 * m) ∧
      oL B st'.mem outPtr (6 * m) = curVal + c2 * B ^ (2 * m) + c3 * B ^ (3 * m) + c4 * B ^ (4 * m) := by
  set W := 2 * m + 2
  unfold toomRecTailStmt; dsimp only [stmts]
  refine Runs.weaken (T := (30 * (6 * m) + 40) + ((30 * (6 * m) + 40) + (30 * (6 * m) + 40))) ?_ (by omega) (fun _ h => h)
  refine Runs.seq (eval_toomRecAddStep (M := M) (B := B) (k := 2) (m := m) (outPtr := outPtr)
    (srcPtr := r0Ptr + 5 * W) (srcLen := 2 * m + 1) (srcVal := c2) (curVal := curVal)
    (srcReg := R4_A) (srcLenReg := R4_B) (st := st) (by omega) (by decide) (by decide) (by decide) (by decide)
    hstd hm hout hp2 ha hb (by omega) (by omega) hva hvd hc2 hcur (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  intro s1 ⟨hr1, hm1, hvd1, hval1⟩
  have hstd1 : SR B s1 := hstd.of_eq (fun r h => hr1 r (by omega) (by dsimp only [R4_HIQ]; omega))
  refine Runs.seq (eval_toomRecAddStep (M := M) (B := B) (k := 3) (m := m) (outPtr := outPtr)
    (srcPtr := r0Ptr + 7 * W) (srcLen := 2 * m + 1) (srcVal := c3) (curVal := curVal + c2 * B ^ (2 * m))
    (srcReg := R4H) (srcLenReg := R4_B) (st := s1) (by omega) (by decide) (by decide) (by decide) (by decide)
    hstd1 (by rw [hr1 R4_M (by decide) (by decide), hm]) (by rw [hr1 R4O (by decide) (by decide), hout])
    (by rw [hr1 R42 (by decide) (by decide), hp2]) (by rw [hr1 R4H (by decide) (by decide), hhip])
    (by rw [hr1 R4_B (by decide) (by decide), hb]) (by omega) (by omega)
    (hm1.valid hvhip (by omega)) hvd1 ((hm1.val (by omega)).trans hc3) hval1 (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  intro s2 ⟨hr2, hm2, hvd2, hval2⟩
  have hm02 := hm1.trans hm2
  have hr02 : ∀ r < 81, r ≠ R4_HIQ → s2.reg r = st.reg r := fun r h hne => (hr2 r h hne).trans (hr1 r h hne)
  have hstd2 : SR B s2 := hstd.of_eq (fun r h => hr02 r (by omega) (by dsimp only [R4_HIQ]; omega))
  refine Runs.weaken (eval_toomRecAddStep (M := M) (B := B) (k := 4) (m := m) (outPtr := outPtr)
    (srcPtr := r0Ptr + 4 * W) (srcLen := 2 * m) (srcVal := c4)
    (curVal := curVal + c2 * B ^ (2 * m) + c3 * B ^ (3 * m))
    (srcReg := R4_P4) (srcLenReg := R43) (st := s2) (by omega) (by decide) (by decide) (by decide) (by decide)
    hstd2 (by rw [hr02 R4_M (by decide) (by decide), hm]) (by rw [hr02 R4O (by decide) (by decide), hout])
    (by rw [hr02 R42 (by decide) (by decide), hp2]) (by rw [hr02 R4_P4 (by decide) (by decide), hp4])
    (by rw [hr02 R43 (by decide) (by decide), hp3]) (by omega) (by omega)
    (hm02.valid hv4 (by omega)) hvd2 ((hm02.val (by omega)).trans hc4) hval2 (by omega) (by omega) (by omega) (by omega) (by omega))
    (le_refl _) ?_
  intro s3 ⟨hr3, hm3, hvd3, hval3⟩
  exact ⟨fun r h hne => (hr3 r h hne).trans (hr02 r h hne), hm02.trans hm3, hvd3, hval3⟩
lemma eval_toomRecombineStmt {M B m outPtr r0Ptr a0 a1 a2 b0 b1 b2 : ℕ} {st : State}
    (hB : 32 ≤ B) (hm_pos : 1 ≤ m) (hstd : SR B st)
    (hm : st.reg R4_M = m) (hout : st.reg R4O = outPtr)
    (hp0 : st.reg R40 = r0Ptr) (hp1 : st.reg R41 = r0Ptr + (2 * m + 2))
    (hp4 : st.reg R4_P4 = r0Ptr + 4 * (2 * m + 2)) (ha : st.reg R4_A = r0Ptr + 5 * (2 * m + 2))
    (hhip : st.reg R4H = r0Ptr + 7 * (2 * m + 2))
    (hdisj : outPtr + 6 * m ≤ r0Ptr ∨ r0Ptr + 9 * (2 * m + 2) ≤ outPtr)
    (ha0 : a0 < B ^ m) (ha1 : a1 < B ^ m) (ha2 : a2 < B ^ m)
    (hb0 : b0 < B ^ m) (hb1 : b1 < B ^ m) (hb2 : b2 < B ^ m)
    (hv0 : VL B st.mem r0Ptr (2 * m)) (hv1 : VL B st.mem (r0Ptr + (2 * m + 2)) (2 * m + 2))
    (hv4 : VL B st.mem (r0Ptr + 4 * (2 * m + 2)) (2 * m))
    (hva : VL B st.mem (r0Ptr + 5 * (2 * m + 2)) (2 * m + 2))
    (hvhip : VL B st.mem (r0Ptr + 7 * (2 * m + 2)) (2 * m + 2))
    (hc0 : oL B st.mem r0Ptr (2 * m) = a0 * b0)
    (hc1 : oL B st.mem (r0Ptr + (2 * m + 2)) (2 * m + 2) = a0 * b1 + a1 * b0)
    (hc2 : oL B st.mem (r0Ptr + 5 * (2 * m + 2)) (2 * m + 2) = a0 * b2 + a1 * b1 + a2 * b0)
    (hc3 : oL B st.mem (r0Ptr + 7 * (2 * m + 2)) (2 * m + 2) = a1 * b2 + a2 * b1)
    (hc4 : oL B st.mem (r0Ptr + 4 * (2 * m + 2)) (2 * m) = a2 * b2)
    (hM : 2 * B + 10 < M) (haddrM : max (outPtr + 6 * m) (r0Ptr + 9 * (2 * m + 2)) + 10 < M) :
    Runs M toomRecombineStmt st (900 * m + 240) fun st' =>
      RE 66 st st' ∧ ME outPtr (outPtr + 6 * m) st st' ∧
      VL B st'.mem outPtr (6 * m) ∧
      oL B st'.mem outPtr (6 * m) =
        (a0 + a1 * B ^ m + a2 * B ^ (2 * m)) * (b0 + b1 * B ^ m + b2 * B ^ (2 * m)) := by
  set W := 2 * m + 2
  set c0 := a0 * b0; set c1 := a0 * b1 + a1 * b0; set c2 := a0 * b2 + a1 * b1 + a2 * b0
  set c3 := a1 * b2 + a2 * b1; set c4 := a2 * b2
  have hB2m : B ^ (2 * m) = B ^ m * B ^ m := by rw [two_mul, pow_add]
  have hBm_pos : 0 < B ^ m := Nat.pos_of_ne_zero (by positivity)
  have hmul_lt : ∀ x y, x < B ^ m → y < B ^ m → x * y < B ^ (2 * m) := fun x y hx hy => by
    rw [hB2m]; exact Nat.mul_lt_mul_of_lt_of_lt hx hy
  have h3B : 3 * B ^ (2 * m) ≤ B ^ (2 * m + 1) := by
    rw [pow_succ, mul_comm (B ^ (2 * m)) B]; exact Nat.mul_le_mul_right _ (by omega)
  have hc1_tr : oL B st.mem (r0Ptr + W) (2 * m + 1) = c1 := by
    have := hmul_lt a0 b1 ha0 hb1; have := hmul_lt a1 b0 ha1 hb0
    exact (oLTL (len2 := W) (by omega) (by rw [hc1]; omega)).trans hc1
  have hc2_tr : oL B st.mem (r0Ptr + 5 * W) (2 * m + 1) = c2 := by
    have := hmul_lt a0 b2 ha0 hb2; have := hmul_lt a1 b1 ha1 hb1; have := hmul_lt a2 b0 ha2 hb0
    exact (oLTL (len2 := W) (by omega) (by rw [hc2]; omega)).trans hc2
  have hc3_tr : oL B st.mem (r0Ptr + 7 * W) (2 * m + 1) = c3 := by
    have := hmul_lt a1 b2 ha1 hb2; have := hmul_lt a2 b1 ha2 hb1
    exact (oLTL (len2 := W) (by omega) (by rw [hc3]; omega)).trans hc3
  have htot_lt : c0 + c1 * B ^ m + c2 * B ^ (2 * m) + c3 * B ^ (3 * m) + c4 * B ^ (4 * m) < B ^ (6 * m) := by
    rw [← toom3_recombine B m a0 a1 a2 b0 b1 b2]
    have hpoly : ∀ x0 x1 x2, x0 < B ^ m → x1 < B ^ m → x2 < B ^ m → x0 + x1 * B ^ m + x2 * B ^ (2 * m) < B ^ (3 * m) := by
      intro x0 x1 x2 h0 h1 h2
      have ha1' : x1 * B ^ m ≤ (B ^ m - 1) * B ^ m := Nat.mul_le_mul_right _ (by omega)
      have ha2' : x2 * B ^ (2 * m) ≤ (B ^ m - 1) * B ^ (2 * m) := Nat.mul_le_mul_right _ (by omega)
      have h3 : (B ^ m - 1) * B ^ m + B ^ m = B ^ (2 * m) := by
        rw [hB2m]; have := (Nat.add_mul (B ^ m - 1) 1 (B ^ m)).symm
        rw [one_mul, Nat.sub_add_cancel (by omega : 1 ≤ B ^ m)] at this; exact this
      have h4 : (B ^ m - 1) * B ^ (2 * m) + B ^ (2 * m) = B ^ (3 * m) := by
        have h3m : B ^ (3 * m) = B ^ m * B ^ (2 * m) := by rw [← pow_add, show m + 2 * m = 3 * m by omega]
        rw [h3m]; have := (Nat.add_mul (B ^ m - 1) 1 (B ^ (2 * m))).symm
        rw [one_mul, Nat.sub_add_cancel (by omega : 1 ≤ B ^ m)] at this; exact this
      omega
    have h6m : B ^ (6 * m) = B ^ (3 * m) * B ^ (3 * m) := by rw [← pow_add, show 3 * m + 3 * m = 6 * m by omega]
    rw [h6m]; exact Nat.mul_lt_mul_of_lt_of_lt (hpoly a0 a1 a2 ha0 ha1 ha2) (hpoly b0 b1 b2 hb0 hb1 hb2)
  unfold toomRecombineStmt
  refine Runs.weaken (T := (320 * m + 100) + (580 * m + 140)) ?_ (by omega) (fun _ h => h)
  refine Runs.seq (eval_toomRecInitStmt hB hm_pos hstd hm hout hp0 hp1 hdisj hv0
    (fun i hi => hv1 i (by omega)) hc0 hc1_tr (by omega) hM haddrM) ?_
  intro s1 ⟨hr1, hp2_1, hp3_1, hb_1, hp4_1, hm1, hvd1, hval1⟩
  have hstd1 : SR B s1 := hstd.of_eq (fun r h => hr1 r (by omega) (by dsimp only [R4_B]; omega))
  refine Runs.weaken (eval_toomRecTailStmt hB hm_pos hstd1
    (by rw [hr1 R4_M (by decide) (by decide), hm]) (by rw [hr1 R4O (by decide) (by decide), hout])
    hp2_1 hp3_1 hb_1 (hp4_1.trans hp4)
    (by rw [hr1 R4_A (by decide) (by decide), ha]) (by rw [hr1 R4H (by decide) (by decide), hhip])
    hdisj hvd1 hval1 (hm1.valid (fun i hi => hva i (by omega)) (by omega))
    (hm1.valid (fun i hi => hvhip i (by omega)) (by omega)) (hm1.valid hv4 (by omega))
    ((hm1.val (by omega)).trans hc2_tr) ((hm1.val (by omega)).trans hc3_tr) ((hm1.val (by omega)).trans hc4)
    htot_lt hM haddrM) (le_refl _) ?_
  intro s2 ⟨hr2, hm2, hvd2, hval2⟩
  exact ⟨fun r h => (hr2 r (by omega) (by dsimp only [R4_HIQ]; omega)).trans (hr1 r (by omega) (by dsimp only [R4_B]; omega)),
    hm1.trans hm2, hvd2, by rw [hval2, ← toom3_recombine B m a0 a1 a2 b0 b1 b2]⟩
@[simp] lemma eLit_eval {s v} : (eC v).eval s = v := rfl
@[simp] lemma eReg_eval {s r} : (eR r).eval s = s.reg r := rfl
@[simp] lemma eAdd_eval {s l r} : (eA l r).eval s = l.eval s + r.eval s := rfl
@[simp] lemma eSub_eval {s l r} : (eS l r).eval s = l.eval s - r.eval s := rfl
@[simp] lemma eMul_eval {s l r} : (eM l r).eval s = l.eval s * r.eval s := rfl
@[simp] lemma eDiv_eval {s l r} : (eD l r).eval s = l.eval s / r.eval s := rfl
@[simp] lemma eRem_eval {s l r} : (eQ l r).eval s = l.eval s % r.eval s := rfl
@[simp] lemma eMem_eval {s a} : (eX a).eval s = s.mem (a.eval s) := rfl
@[simp] lemma eLit_safe {M s v} : (eC v).safe M s ↔ v < M := Iff.rfl
@[simp] lemma eReg_safe {M s r} : (eR r).safe M s ↔ s.reg r < M := Iff.rfl
@[simp] lemma eAdd_safe {M s l r} : (eA l r).safe M s ↔ l.safe M s ∧ r.safe M s ∧ l.eval s + r.eval s < M := Iff.rfl
@[simp] lemma eSub_safe {M s l r} : (eS l r).safe M s ↔ l.safe M s ∧ r.safe M s ∧ r.eval s ≤ l.eval s ∧ l.eval s < M := Iff.rfl
@[simp] lemma eMul_safe {M s l r} : (eM l r).safe M s ↔ l.safe M s ∧ r.safe M s ∧ l.eval s * r.eval s < M := Iff.rfl
@[simp] lemma eDiv_safe {M s l r} : (eD l r).safe M s ↔ l.safe M s ∧ r.safe M s := Iff.rfl
@[simp] lemma eRem_safe {M s l r} : (eQ l r).safe M s ↔ l.safe M s ∧ r.safe M s := Iff.rfl
@[simp] lemma eMem_safe {M s a} : (eX a).safe M s ↔ a.safe M s := Iff.rfl
@[simp] lemma eLit_uses {b v} : (eC v).usesLt b = true := rfl
@[simp] lemma eReg_uses {b r} : (eR r).usesLt b = decide (r < b) := rfl
@[simp] lemma eAdd_uses {b l r} : (eA l r).usesLt b = (l.usesLt b && r.usesLt b) := rfl
@[simp] lemma eSub_uses {b l r} : (eS l r).usesLt b = (l.usesLt b && r.usesLt b) := rfl
@[simp] lemma eMul_uses {b l r} : (eM l r).usesLt b = (l.usesLt b && r.usesLt b) := rfl
@[simp] lemma eDiv_uses {b l r} : (eD l r).usesLt b = (l.usesLt b && r.usesLt b) := rfl
@[simp] lemma eRem_uses {b l r} : (eQ l r).usesLt b = (l.usesLt b && r.usesLt b) := rfl
@[simp] lemma eMem_uses {b a} : (eX a).usesLt b = a.usesLt b := rfl
@[simp] lemma eLit_cost {v} : (eC v).cost = 1 := rfl
@[simp] lemma eReg_cost {r} : (eR r).cost = 1 := rfl
@[simp] lemma eAdd_cost {l r} : (eA l r).cost = l.cost + r.cost + 1 := rfl
@[simp] lemma eSub_cost {l r} : (eS l r).cost = l.cost + r.cost + 1 := rfl
@[simp] lemma eMul_cost {l r} : (eM l r).cost = l.cost + r.cost + 1 := rfl
@[simp] lemma eDiv_cost {l r} : (eD l r).cost = l.cost + r.cost + 1 := rfl
@[simp] lemma eRem_cost {l r} : (eQ l r).cost = l.cost + r.cost + 1 := rfl
@[simp] lemma eMem_cost {a} : (eX a).cost = a.cost + 1 := rfl
lemma rhS {M dst v : ℕ} {e : Expr} {st : State}
    (hd : dst < 100) (hu : e.usesLt 100 = true) (hz : st.reg RZ = 0)
    (hs : e.safe M st) (hv : e.eval st = v) (hvM : v < M) :
    Runs M (hSet dst e) st (e.cost + 1) fun s' =>
      s'.mem = st.mem ∧ s'.reg dst = v ∧ (∀ r < 100, r ≠ dst → s'.reg r = st.reg r) := by
  obtain ⟨s', he, hm, hdst, hr⟩ := eval_hSet hd hu hz hs (hv.symm ▸ hvM)
  exact ⟨s', _, he, le_refl _, hm, hdst.trans hv, hr⟩
lemma rhT {M av vv : ℕ} {addr val : Expr} {st : State}
    (hua : addr.usesLt 100 = true) (huv : val.usesLt 100 = true) (hz : st.reg RZ = 0)
    (hsa : addr.safe M st) (hsv : val.safe M st) (hav : addr.eval st = av) (hvv : val.eval st = vv) :
    Runs M (hStore addr val) st (addr.cost + val.cost + 1) fun s' =>
      s'.mem = update st.mem av vv ∧ RE 100 st s' := by
  obtain ⟨s', he, hm, hr⟩ := eval_hStore hua huv hz hsa hsv
  exact ⟨s', _, he, le_refl _, by rw [hm, hav, hvv], hr⟩
lemma rhIT {M : ℕ} {l r : Expr} {thn els : Stmt} {st : State} {T : ℕ} {P : State → Prop}
    (hul : l.usesLt 100 = true) (hur : r.usesLt 100 = true) (hz : st.reg RZ = 0)
    (hsl : l.safe M st) (hsr : r.safe M st) (hlt : l.eval st < r.eval st)
    (hthn : ∀ s : State, s.mem = st.mem → RE 100 st s → Runs M thn s T P) :
    Runs M (hIfLT l r thn els) st (l.cost + r.cost + T + 2) P :=
  Runs.weaken (eval_hIfLT (bt := T) (be := T) hul hur hz hsl hsr (fun _ => hthn) (fun h => absurd hlt h))
    (by omega) (fun _ hp => hp)
lemma rhIF {M : ℕ} {l r : Expr} {thn els : Stmt} {st : State} {T : ℕ} {P : State → Prop}
    (hul : l.usesLt 100 = true) (hur : r.usesLt 100 = true) (hz : st.reg RZ = 0)
    (hsl : l.safe M st) (hsr : r.safe M st) (hge : r.eval st ≤ l.eval st)
    (hels : ∀ s : State, s.mem = st.mem → RE 100 st s → Runs M els s T P) :
    Runs M (hIfLT l r thn els) st (l.cost + r.cost + T + 2) P :=
  Runs.weaken (eval_hIfLT (bt := T) (be := T) hul hur hz hsl hsr (fun h => absurd h (not_lt.mpr hge)) (fun _ => hels))
    (by omega) (fun _ hp => hp)
lemma runs_whileLT_step {M l r : ℕ} {body : Stmt} {st : State} {T1 T2 : ℕ} {P Q : State → Prop}
    (hlt : st.reg l < st.reg r) (h1 : Runs M body st T1 P)
    (h2 : ∀ s', P s' → Runs M (.whileLT l r body) s' T2 Q) :
    Runs M (.whileLT l r body) st (T1 + 2 + T2) Q := by
  rcases h1 with ⟨s1, t1, he1, ht1, hp1⟩
  rcases h2 s1 hp1 with ⟨s2, t2, he2, ht2, hq2⟩
  exact ⟨s2, 1 + t1 + 1 + t2, Eval.whileLT_true hlt he1 he2, by omega, hq2⟩
lemma runs_whileLT_done {M l r : ℕ} {body : Stmt} {st : State} {P : State → Prop}
    (hge : st.reg r ≤ st.reg l) (hp : P st) :
    Runs M (.whileLT l r body) st 2 P :=
  ⟨st, 2, Eval.whileLT_false (not_lt.mpr hge), le_refl _, hp⟩
def tW (k : ℕ) : ℕ := 9 * (3 ^ k - 1) + 18 * k
def tS (k : ℕ) : ℕ := 5000 * 5 ^ k - (2000 * 3 ^ k + 1500)
lemma toomWork_zero : tW 0 = 0 := rfl
lemma toomWork_succ (k : ℕ) : tW (k + 1) = 9 * (2 * 3 ^ k + 2) + tW k := by
  unfold tW; have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
  have h2 : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k; omega
lemma toomSteps_bound (k : ℕ) : 2000 * 3 ^ k + 1500 ≤ 5000 * 5 ^ k := by
  have := Nat.pow_le_pow_left (show 3 ≤ 5 by decide) k
  have := Nat.one_le_pow k 5 (by decide); omega
lemma toomSteps_zero : 80 ≤ tS 0 := by decide
lemma toomSteps_succ (k : ℕ) : 5 * tS k + 3100 * 3 ^ k + 4500 ≤ tS (k + 1) := by
  unfold tS; have hb := toomSteps_bound k
  have := pow_succ' 3 k; have := pow_succ' 5 k; omega
def eFbase : Expr := eA (eR RTB) (eM (eS (eR R4_SP) (eC 1)) (eC 8))
def eCbase : Expr := eA (eR RTB) (eM (eR R4_SP) (eC 8))
def toomBaseStmt : Stmt :=
  stmts [
    hSet R4_X0 (eM (eX (eR R4_A)) (eX (eR R4_B))),
    hStore (eR R4O) (eQ (eR R4_X0) (eR R_B)),
    hStore (eA (eR R4O) (eC 1)) (eD (eR R4_X0) (eR R_B)),
    hSet R4_SP (eS (eR R4_SP) (eC 1))
  ]
def toomPushStmt (ca cb cout : Expr) : Stmt :=
  stmts [
    hSet R40 eCbase,
    hStore (eR R40) ca,
    hStore (eA (eR R40) (eC 1)) cb,
    hStore (eA (eR R40) (eC 2)) cout,
    hStore (eA (eR R40) (eC 3)) (eR R4_M),
    hStore (eA (eR R40) (eC 4)) (eA (eR R4W) (eM (eC 9) (eR R4_W))),
    hStore (eA (eR R40) (eC 5)) (eC 0),
    hSet R4_SP (eA (eR R4_SP) (eC 1))
  ]
def toomEvalPairStmt (x : ℕ) : Stmt :=
  stmts [
    hSet R4O (eA (eR R4W) (eM (eC 5) (eR R4_W))),
    toomEvalOneStmt R4_A R4O R4H x,
    hSet R4O (eA (eR R4W) (eM (eC 6) (eR R4_W))),
    toomEvalOneStmt R4_B R4O R4_HIQ x
  ]
def toomSavePushStmt (nextPhase rIdx : ℕ) : Stmt :=
  stmts [
    hSet R40 eFbase,
    hStore (eA (eR R40) (eC 5)) (eC nextPhase),
    hStore (eA (eR R40) (eC 6)) (eR R4H),
    hStore (eA (eR R40) (eC 7)) (eR R4_HIQ),
    toomPushStmt
      (eA (eR R4W) (eM (eC 5) (eR R4_W)))
      (eA (eR R4W) (eM (eC 6) (eR R4_W)))
      (eA (eR R4W) (eM (eC rIdx) (eR R4_W)))
  ]
def tEPS (x nextPhase rIdx : ℕ) : Stmt :=
  .seq (toomEvalPairStmt x) (toomSavePushStmt nextPhase rIdx)
def toomLoadFinishAStmt (rIdx : ℕ) : Stmt :=
  stmts [
    hSet R40 eFbase,
    hSet R4H (eX (eA (eR R40) (eC 6))),
    hSet R4_HIQ (eX (eA (eR R40) (eC 7))),
    hSet R4_A (eA (eR R4W) (eM (eC 5) (eR R4_W))),
    hSet R4_B (eA (eR R4W) (eM (eC 6) (eR R4_W))),
    hSet R4O (eA (eR R4W) (eM (eC rIdx) (eR R4_W))),
    toomFinishPtStmt R4_A R4_B R4O
  ]
def toomLoadFinishBStmt : Stmt :=
  stmts [
    hSet R40 eFbase,
    hSet R4_A (eX (eR R40)),
    hSet R4_B (eX (eA (eR R40) (eC 1)))
  ]
def tLFS (rIdx : ℕ) : Stmt := .seq (toomLoadFinishAStmt rIdx) toomLoadFinishBStmt
def toomPh0Stmt : Stmt :=
  .seq (hStore (eA eFbase (eC 5)) (eC 1)) (toomPushStmt (eR R4_A) (eR R4_B) (eR R4W))
def toomPh1Stmt : Stmt :=
  stmts [
    hStore (eA (eR R4W) (eM (eC 2) (eR R4_M))) (eC 0),
    hStore (eA (eA (eR R4W) (eM (eC 2) (eR R4_M))) (eC 1)) (eC 0),
    tEPS 1 2 1
  ]
def toomPh4PushStmt : Stmt :=
  .seq (hStore (eA eFbase (eC 5)) (eC 5))
    (toomPushStmt
      (eA (eR R4_A) (eM (eC 2) (eR R4_M)))
      (eA (eR R4_B) (eM (eC 2) (eR R4_M)))
      (eA (eR R4W) (eM (eC 4) (eR R4_W))))
def toomPh4Stmt : Stmt := .seq (tLFS 3) toomPh4PushStmt
def toomPh5SetupAStmt : Stmt :=
  stmts [
    hSet R4_P4 (eA (eR R4W) (eM (eC 4) (eR R4_W))),
    hStore (eA (eR R4_P4) (eM (eC 2) (eR R4_M))) (eC 0),
    hStore (eA (eA (eR R4_P4) (eM (eC 2) (eR R4_M))) (eC 1)) (eC 0),
    hSet R40 (eR R4W),
    hSet R41 (eA (eR R4W) (eR R4_W)),
    hSet R42 (eA (eR R4W) (eM (eC 2) (eR R4_W)))
  ]
def toomPh5SetupBStmt : Stmt :=
  stmts [
    hSet R43 (eA (eR R4W) (eM (eC 3) (eR R4_W))),
    hSet R4_A (eA (eR R4W) (eM (eC 5) (eR R4_W))),
    hSet R4_B (eA (eR R4W) (eM (eC 6) (eR R4_W))),
    hSet R4H (eA (eR R4W) (eM (eC 7) (eR R4_W))),
    hSet R4_HIQ (eA (eR R4W) (eM (eC 8) (eR R4_W)))
  ]
def toomPh5RunStmt : Stmt :=
  stmts [toomInterpT123Stmt, toomInterpC123Stmt, toomRecombineStmt, hSet R4_SP (eS (eR R4_SP) (eC 1))]
def toomPh5Stmt : Stmt := stmts [toomPh5SetupAStmt, toomPh5SetupBStmt, toomPh5RunStmt]
def toomRecDispatchStmt : Stmt :=
  stmts [
    hSet R4_M (eD (eR R4_L) (eC 3)),
    hSet R4_W (eA (eM (eC 2) (eR R4_M)) (eC 2)),
    hIfLT (eR R4_PHASE) (eC 1) toomPh0Stmt
      (hIfLT (eR R4_PHASE) (eC 2) toomPh1Stmt
        (hIfLT (eR R4_PHASE) (eC 3) (.seq (tLFS 1) (tEPS 2 3 2))
          (hIfLT (eR R4_PHASE) (eC 4) (.seq (tLFS 2) (tEPS 3 4 3))
            (hIfLT (eR R4_PHASE) (eC 5) toomPh4Stmt toomPh5Stmt))))
  ]
def toomLoadFrameStmt : Stmt :=
  stmts [
    hSet R40 eFbase,
    hSet R4_A (eX (eR R40)),
    hSet R4_B (eX (eA (eR R40) (eC 1))),
    hSet R4O (eX (eA (eR R40) (eC 2))),
    hSet R4_L (eX (eA (eR R40) (eC 3))),
    hSet R4W (eX (eA (eR R40) (eC 4))),
    hSet R4_PHASE (eX (eA (eR R40) (eC 5)))
  ]
def toomLoopBody : Stmt :=
  .seq toomLoadFrameStmt (hIfLT (eR R4_L) (eC 2) toomBaseStmt toomRecDispatchStmt)
def tLS : Stmt := .whileLT RZ R4_SP toomLoopBody
def HTF (mem : ℕ → ℕ) (sbase sp aPtr bPtr outPtr L workPtr phase : ℕ) : Prop :=
  let fb := sbase + (sp - 1) * 8
  mem fb = aPtr ∧ mem (fb + 1) = bPtr ∧ mem (fb + 2) = outPtr ∧
  mem (fb + 3) = L ∧ mem (fb + 4) = workPtr ∧ mem (fb + 5) = phase
lemma HTF.of_mem {m1 m2 : ℕ → ℕ} {sbase sp a b o L w ph : ℕ}
    (h : HTF m1 sbase sp a b o L w ph)
    (heq : ∀ i < 6, m2 (sbase + (sp - 1) * 8 + i) = m1 (sbase + (sp - 1) * 8 + i)) :
    HTF m2 sbase sp a b o L w ph :=
  ⟨by simpa using (heq 0 (by decide)).trans h.1, (heq 1 (by decide)).trans h.2.1,
   (heq 2 (by decide)).trans h.2.2.1, (heq 3 (by decide)).trans h.2.2.2.1,
   (heq 4 (by decide)).trans h.2.2.2.2.1, (heq 5 (by decide)).trans h.2.2.2.2.2⟩
lemma eval_toomLoadFrameStmt {M B sbase sp aPtr bPtr outPtr L workPtr phase : ℕ} {st : State}
    (hsp : 1 ≤ sp) (hstd : SR B st) (hsb : st.reg RTB = sbase) (hsp_r : st.reg R4_SP = sp)
    (hfr : HTF st.mem sbase sp aPtr bPtr outPtr L workPtr phase)
    (hM : sbase + sp * 8 + 10 < M)
    (hvalM : aPtr < M ∧ bPtr < M ∧ outPtr < M ∧ L < M ∧ workPtr < M ∧ phase < M) :
    Runs M toomLoadFrameStmt st 40 fun st' =>
      st'.mem = st.mem ∧ RE 66 st st' ∧
      st'.reg R4_A = aPtr ∧ st'.reg R4_B = bPtr ∧ st'.reg R4O = outPtr ∧
      st'.reg R4_L = L ∧ st'.reg R4W = workPtr ∧ st'.reg R4_PHASE = phase := by
  set fb := sbase + (sp - 1) * 8
  have hfb : fb + 8 < M := by omega
  have hload : ∀ {dst off v : ℕ} {s : State}, dst < 100 → off < 8 →
      s.reg RZ = 0 → s.reg R40 = fb → s.mem (fb + off) = v → v < M →
      Runs M (hSet dst (eX (eA (eR R40) (eC off)))) s 5 fun s' =>
        s'.mem = s.mem ∧ s'.reg dst = v ∧ (∀ r < 100, r ≠ dst → s'.reg r = s.reg r) := fun hd hoff hz hp hm hv =>
    rhS hd (by simp) hz (by simp [hp]; repeat' apply And.intro <;> omega) (by simp [hp, hm]) hv
  unfold toomLoadFrameStmt; dsimp only [stmts]
  refine Runs.weaken (T := 8 + (3 + (5 + (5 + (5 + (5 + 5)))))) ?_ (by omega) (fun _ h => h)
  refine Runs.seq (rhS (dst := R40) (e := eFbase) (v := fb) (by decide) (by simp [eFbase]) hstd.z
    (by simp [eFbase, hsb, hsp_r]; repeat' apply And.intro <;> omega) (by simp [eFbase, hsb, hsp_r, fb]) (by omega)) ?_
  intro s1 ⟨hm1, hp1, hr1⟩
  have h1 : ∀ r < 76, s1.reg r = st.reg r := fun r h => hr1 r (by omega) (by dsimp only [R40]; omega)
  refine Runs.seq (rhS (dst := R4_A) (e := eX (eR R40)) (v := aPtr) (by decide) (by simp)
    (by rw [h1 RZ (by decide), hstd.z]) (by simp [hp1]; omega) (by simp [hp1, hm1]; exact hfr.1) hvalM.1) ?_
  intro s2 ⟨hm2, ha2, hr2⟩
  have h2z : s2.reg RZ = 0 := by rw [hr2 RZ (by decide) (by decide), h1 RZ (by decide), hstd.z]
  have h2p : s2.reg R40 = fb := by rw [hr2 R40 (by decide) (by decide), hp1]
  refine Runs.seq (hload (by decide) (by decide) h2z h2p (by rw [hm2, hm1]; exact hfr.2.1) hvalM.2.1) ?_
  intro s3 ⟨hm3, hb3, hr3⟩
  refine Runs.seq (hload (by decide) (by decide) (by rw [hr3 RZ (by decide) (by decide), h2z])
    (by rw [hr3 R40 (by decide) (by decide), h2p]) (by rw [hm3, hm2, hm1]; exact hfr.2.2.1) hvalM.2.2.1) ?_
  intro s4 ⟨hm4, ho4, hr4⟩
  refine Runs.seq (hload (by decide) (by decide) (by rw [hr4 RZ (by decide) (by decide), hr3 RZ (by decide) (by decide), h2z])
    (by rw [hr4 R40 (by decide) (by decide), hr3 R40 (by decide) (by decide), h2p])
    (by rw [hm4, hm3, hm2, hm1]; exact hfr.2.2.2.1) hvalM.2.2.2.1) ?_
  intro s5 ⟨hm5, hl5, hr5⟩
  refine Runs.seq (hload (by decide) (by decide)
    (by rw [hr5 RZ (by decide) (by decide), hr4 RZ (by decide) (by decide), hr3 RZ (by decide) (by decide), h2z])
    (by rw [hr5 R40 (by decide) (by decide), hr4 R40 (by decide) (by decide), hr3 R40 (by decide) (by decide), h2p])
    (by rw [hm5, hm4, hm3, hm2, hm1]; exact hfr.2.2.2.2.1) hvalM.2.2.2.2.1) ?_
  intro s6 ⟨hm6, hw6, hr6⟩
  refine Runs.weaken (hload (by decide) (by decide)
    (by rw [hr6 RZ (by decide) (by decide), hr5 RZ (by decide) (by decide),
      hr4 RZ (by decide) (by decide), hr3 RZ (by decide) (by decide), h2z])
    (by rw [hr6 R40 (by decide) (by decide), hr5 R40 (by decide) (by decide),
      hr4 R40 (by decide) (by decide), hr3 R40 (by decide) (by decide), h2p])
    (by rw [hm6, hm5, hm4, hm3, hm2, hm1]; exact hfr.2.2.2.2.2) hvalM.2.2.2.2.2) (le_refl _) ?_
  intro s7 ⟨hm7, hph7, hr7⟩
  exact ⟨by rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1],
    fun r h => by
      rw [hr7 r (by omega) (by dsimp only [R4_PHASE]; omega), hr6 r (by omega) (by dsimp only [R4W]; omega),
        hr5 r (by omega) (by dsimp only [R4_L]; omega), hr4 r (by omega) (by dsimp only [R4O]; omega),
        hr3 r (by omega) (by dsimp only [R4_B]; omega), hr2 r (by omega) (by dsimp only [R4_A]; omega), h1 r (by omega)],
    by rw [hr7 R4_A (by decide) (by decide), hr6 R4_A (by decide) (by decide), hr5 R4_A (by decide) (by decide),
      hr4 R4_A (by decide) (by decide), hr3 R4_A (by decide) (by decide), ha2],
    by rw [hr7 R4_B (by decide) (by decide), hr6 R4_B (by decide) (by decide), hr5 R4_B (by decide) (by decide),
      hr4 R4_B (by decide) (by decide), hb3],
    by rw [hr7 R4O (by decide) (by decide), hr6 R4O (by decide) (by decide), hr5 R4O (by decide) (by decide), ho4],
    by rw [hr7 R4_L (by decide) (by decide), hr6 R4_L (by decide) (by decide), hl5],
    by rw [hr7 R4W (by decide) (by decide), hw6], hph7⟩
lemma eval_toomBaseStmt {M B sp aPtr bPtr outPtr : ℕ} {st : State}
    (hB : 2 ≤ B) (hsp : 1 ≤ sp) (hstd : SR B st)
    (hsp_r : st.reg R4_SP = sp) (ha : st.reg R4_A = aPtr) (hb : st.reg R4_B = bPtr) (ho : st.reg R4O = outPtr)
    (hva : st.mem aPtr < B) (hvb : st.mem bPtr < B)
    (hM : B * B + 10 < M) (haddrM : max (max aPtr bPtr) (max outPtr sp) + 10 < M) :
    Runs M toomBaseStmt st 22 fun st' =>
      RE 65 st st' ∧ st'.reg R4_SP = sp - 1 ∧
      ME outPtr (outPtr + 2) st st' ∧ VL B st'.mem outPtr 2 ∧
      oL B st'.mem outPtr 2 = st.mem aPtr * st.mem bPtr := by
  have hBM : B < M := by have := Nat.mul_le_mul_right B (show 2 ≤ B by omega); omega
  have hprod : st.mem aPtr * st.mem bPtr < B * B := Nat.mul_lt_mul_of_lt_of_lt hva hvb
  have hdiv : (st.mem aPtr * st.mem bPtr) / B < B := (Nat.div_lt_iff_lt_mul (by omega)).mpr hprod
  unfold toomBaseStmt; dsimp only [stmts]
  refine Runs.weaken (T := 6 + (5 + (7 + 4))) ?_ (by omega) (fun _ h => h)
  refine Runs.seq (rhS (dst := R4_X0) (e := eM (eX (eR R4_A)) (eX (eR R4_B))) (v := st.mem aPtr * st.mem bPtr)
    (by decide) (by simp) hstd.z (by simp [ha, hb]; repeat' apply And.intro <;> omega) (by simp [ha, hb]) (by omega)) ?_
  intro s1 ⟨hm1, hx1, hr1⟩
  have h1 : RE 81 st s1 := fun r h => hr1 r (by omega) (by dsimp only [R4_X0]; omega)
  refine Runs.seq (rhT (addr := eR R4O) (val := eQ (eR R4_X0) (eR R_B))
    (av := outPtr) (vv := (st.mem aPtr * st.mem bPtr) % B) (by simp) (by simp)
    (by rw [h1 RZ (by decide), hstd.z]) (by simp [h1 R4O (by decide), ho]; omega)
    (by simp [hx1, h1 R_B (by decide), hstd.base]; repeat' apply And.intro <;> omega)
    (by simp [h1 R4O (by decide), ho]) (by simp [hx1, h1 R_B (by decide), hstd.base])) ?_
  intro s2 ⟨hm2, hr2⟩
  have h2 : RE 81 st s2 := h1.trans (RE.mono (by decide) hr2)
  refine Runs.seq (rhT (addr := eA (eR R4O) (eC 1)) (val := eD (eR R4_X0) (eR R_B))
    (av := outPtr + 1) (vv := (st.mem aPtr * st.mem bPtr) / B) (by simp) (by simp)
    (by rw [h2 RZ (by decide), hstd.z])
    (by simp [h2 R4O (by decide), ho]; repeat' apply And.intro <;> omega)
    (by simp [hr2 R4_X0 (by decide), hx1, h2 R_B (by decide), hstd.base]; repeat' apply And.intro <;> omega)
    (by simp [h2 R4O (by decide), ho]) (by simp [hr2 R4_X0 (by decide), hx1, h2 R_B (by decide), hstd.base])) ?_
  intro s3 ⟨hm3, hr3⟩
  have h3 : RE 81 st s3 := h2.trans (RE.mono (by decide) hr3)
  refine Runs.weaken (rhS (dst := R4_SP) (e := eS (eR R4_SP) (eC 1)) (v := sp - 1)
    (by decide) (by simp) (by rw [h3 RZ (by decide), hstd.z])
    (by simp [h3 R4_SP (by decide), hsp_r]; repeat' apply And.intro <;> omega)
    (by simp [h3 R4_SP (by decide), hsp_r]) (by omega)) (le_refl _) ?_
  intro s4 ⟨hm4, hsp4, hr4⟩
  have hmem : s4.mem = update (update st.mem outPtr ((st.mem aPtr * st.mem bPtr) % B))
      (outPtr + 1) ((st.mem aPtr * st.mem bPtr) / B) := by rw [hm4, hm3, hm2, hm1]
  exact ⟨fun r h => by rw [hr4 r (by omega) (by dsimp only [R4_SP]; omega), h3 r (by omega)], hsp4,
    fun a ha => by rw [hmem, update_of_ne (by omega), update_of_ne (by omega)],
    fun i hi => by rw [hmem]; interval_cases i <;> simp [Nat.mod_lt _ (by omega : 0 < B), hdiv],
    by rw [oLS, oLS, ofLimbs_zero, hmem]; simp [pow_one]
       have := Nat.div_add_mod (st.mem aPtr * st.mem bPtr) B; linarith⟩
lemma eval_toomPushStmt {M B sbase sp m W workPtr caVal cbVal coutVal : ℕ} {ca cb cout : Expr} {st : State}
    (hstd : SR B st) (hsb : st.reg RTB = sbase) (hsp_r : st.reg R4_SP = sp)
    (hm : st.reg R4_M = m) (hw : st.reg R4_W = W) (hwork : st.reg R4W = workPtr)
    (hca_u : ca.usesLt 76 = true) (hcb_u : cb.usesLt 76 = true) (hco_u : cout.usesLt 76 = true)
    (hca_m : ∀ s : State, RE 76 st s → ca.eval s = caVal ∧ ca.safe M s)
    (hcb_m : ∀ s : State, RE 76 st s → cb.eval s = cbVal ∧ cb.safe M s)
    (hco_m : ∀ s : State, RE 76 st s → cout.eval s = coutVal ∧ cout.safe M s)
    (hM : max (max (sbase + (sp + 1) * 8) (workPtr + 9 * W)) m + 10 < M) :
    Runs M (toomPushStmt ca cb cout) st (ca.cost + cb.cost + cout.cost + 44) fun st' =>
      RE 65 st st' ∧ st'.reg R4_SP = sp + 1 ∧
      ME (sbase + sp * 8) (sbase + (sp + 1) * 8) st st' ∧
      HTF st'.mem sbase (sp + 1) caVal cbVal coutVal m (workPtr + 9 * W) 0 := by
  set cb0 := sbase + sp * 8
  have hstW : ∀ {off val : ℕ} {e : Expr} {s : State}, off < 6 → e.usesLt 100 = true →
      s.reg RZ = 0 → s.reg R40 = cb0 → e.safe M s → e.eval s = val →
      Runs M (hStore (eA (eR R40) (eC off)) e) s (e.cost + 4) fun s' =>
        s'.mem = update s.mem (cb0 + off) val ∧ RE 100 s s' := fun hoff heu hz hp hes hev =>
    Runs.weaken (rhT (by simp) heu hz (by simp [hp]; repeat' apply And.intro <;> omega) hes (by simp [hp]) hev)
      (by simp; omega) (fun _ h => h)
  unfold toomPushStmt; dsimp only [stmts]
  refine Runs.weaken (T := 6 + ((ca.cost + 2) + ((cb.cost + 4) + ((cout.cost + 4) + (5 + (9 + (5 + 4))))))) ?_ (by omega) (fun _ h => h)
  refine Runs.seq (rhS (dst := R40) (e := eCbase) (v := cb0) (by decide) (by simp [eCbase]) hstd.z
    (by simp [eCbase, hsb, hsp_r]; repeat' apply And.intro <;> omega) (by simp [eCbase, hsb, hsp_r, cb0]) (by omega)) ?_
  intro s1 ⟨hm1, hp1, hr1⟩
  have h1 : RE 76 st s1 := fun r h => hr1 r (by omega) (by dsimp only [R40]; omega)
  refine Runs.seq (Runs.weaken (rhT (addr := eR R40) (val := ca) (av := cb0) (vv := caVal)
    (by simp) (Expr.usesLt_mono (by decide) hca_u) (by rw [h1 RZ (by decide), hstd.z])
    (by simp [hp1]; omega) (hca_m s1 h1).2 (by simp [hp1]) (hca_m s1 h1).1) (by simp; omega) (fun _ h => h)) ?_
  intro s2 ⟨hm2, hr2⟩
  have h2 := h1.trans (RE.mono (by decide) hr2)
  have hp2 : s2.reg R40 = cb0 := by rw [hr2 R40 (by decide), hp1]
  refine Runs.seq (hstW (by decide) (Expr.usesLt_mono (by decide) hcb_u) (by rw [h2 RZ (by decide), hstd.z]) hp2
    (hcb_m s2 h2).2 (hcb_m s2 h2).1) ?_
  intro s3 ⟨hm3, hr3⟩
  have h3 := h2.trans (RE.mono (by decide) hr3)
  have hp3 : s3.reg R40 = cb0 := by rw [hr3 R40 (by decide), hp2]
  refine Runs.seq (hstW (by decide) (Expr.usesLt_mono (by decide) hco_u) (by rw [h3 RZ (by decide), hstd.z]) hp3
    (hco_m s3 h3).2 (hco_m s3 h3).1) ?_
  intro s4 ⟨hm4, hr4⟩
  have h4 := h3.trans (RE.mono (by decide) hr4)
  have hp4 : s4.reg R40 = cb0 := by rw [hr4 R40 (by decide), hp3]
  refine Runs.seq (hstW (val := m) (by decide) (by simp) (by rw [h4 RZ (by decide), hstd.z]) hp4
    (by simp [h4 R4_M (by decide), hm]; omega) (by simp [h4 R4_M (by decide), hm])) ?_
  intro s5 ⟨hm5, hr5⟩
  have h5 := h4.trans (RE.mono (by decide) hr5)
  have hp5 : s5.reg R40 = cb0 := by rw [hr5 R40 (by decide), hp4]
  refine Runs.seq (hstW (val := workPtr + 9 * W) (by decide) (by simp) (by rw [h5 RZ (by decide), hstd.z]) hp5
    (by simp [h5 R4W (by decide), hwork, h5 R4_W (by decide), hw]; repeat' apply And.intro <;> omega)
    (by simp [h5 R4W (by decide), hwork, h5 R4_W (by decide), hw])) ?_
  intro s6 ⟨hm6, hr6⟩
  have h6 := h5.trans (RE.mono (by decide) hr6)
  have hp6 : s6.reg R40 = cb0 := by rw [hr6 R40 (by decide), hp5]
  refine Runs.seq (hstW (val := 0) (by decide) (by simp) (by rw [h6 RZ (by decide), hstd.z]) hp6
    (by simp; omega) (by simp)) ?_
  intro s7 ⟨hm7, hr7⟩
  have h7 := h6.trans (RE.mono (by decide) hr7)
  refine Runs.weaken (rhS (dst := R4_SP) (e := eA (eR R4_SP) (eC 1)) (v := sp + 1)
    (by decide) (by simp) (by rw [h7 RZ (by decide), hstd.z])
    (by simp [h7 R4_SP (by decide), hsp_r]; repeat' apply And.intro <;> omega)
    (by simp [h7 R4_SP (by decide), hsp_r]) (by omega)) (le_refl _) ?_
  intro s8 ⟨hm8, hsp8, hr8⟩
  have hmem8 : s8.mem = update (update (update (update (Function.update
      (update st.mem cb0 caVal) (cb0 + 1) cbVal) (cb0 + 2) coutVal) (cb0 + 3) m)
      (cb0 + 4) (workPtr + 9 * W)) (cb0 + 5) 0 := by rw [hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  refine ⟨fun r h => by rw [hr8 r (by omega) (by dsimp only [R4_SP]; omega), h7 r (by omega)], hsp8,
    fun a ha => by
      rw [hmem8]; simp only [update_of_ne (show a ≠ cb0 + 5 by omega),
        update_of_ne (show a ≠ cb0 + 4 by omega), update_of_ne (show a ≠ cb0 + 3 by omega),
        update_of_ne (show a ≠ cb0 + 2 by omega), update_of_ne (show a ≠ cb0 + 1 by omega),
        update_of_ne (show a ≠ cb0 by omega)], ?_⟩
  unfold HTF; rw [hmem8, Nat.add_sub_cancel]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [cb0]
lemma eval_toomEvalPairStmt {M B aPtr bPtr m workPtr x : ℕ} {st : State}
    (hB : 32 ≤ B) (hx : x ≤ 3) (hstd : SR B st)
    (ha : st.reg R4_A = aPtr) (hb : st.reg R4_B = bPtr) (hm : st.reg R4_M = m)
    (hw : st.reg R4_W = 2 * m + 2) (hwork : st.reg R4W = workPtr)
    (hdisjA : aPtr + 3 * m ≤ workPtr ∨ workPtr + 9 * (2 * m + 2) ≤ aPtr)
    (hdisjB : bPtr + 3 * m ≤ workPtr ∨ workPtr + 9 * (2 * m + 2) ≤ bPtr)
    (hva : VL B st.mem aPtr (3 * m)) (hvb : VL B st.mem bPtr (3 * m))
    (hM : 100 * B + 200 < M)
    (haddrM : max (max (aPtr + 3 * m) (bPtr + 3 * m)) (workPtr + 9 * (2 * m + 2)) + 10 < M) :
    let W := 2 * m + 2
    Runs M (toomEvalPairStmt x) st (160 * m + 100) fun st' =>
      (∀ r < 76, r ≠ R4O → r ≠ R4H → r ≠ R4_HIQ → st'.reg r = st.reg r) ∧
      ME (workPtr + 5 * W) (workPtr + 7 * W) st st' ∧
      st'.reg R4H ≤ x + x * x ∧ st'.reg R4_HIQ ≤ x + x * x ∧
      VL B st'.mem (workPtr + 5 * W) m ∧ VL B st'.mem (workPtr + 6 * W) m ∧
      oL B st'.mem (workPtr + 5 * W) m + st'.reg R4H * B ^ m =
        oL B st.mem aPtr m + x * oL B st.mem (aPtr + m) m + (x * x) * oL B st.mem (aPtr + 2 * m) m ∧
      oL B st'.mem (workPtr + 6 * W) m + st'.reg R4_HIQ * B ^ m =
        oL B st.mem bPtr m + x * oL B st.mem (bPtr + m) m + (x * x) * oL B st.mem (bPtr + 2 * m) m := by
  set W := 2 * m + 2
  unfold toomEvalPairStmt; dsimp only [stmts]
  refine Runs.weaken (T := 6 + ((80 * m + 40) + (6 + (80 * m + 40)))) ?_ (by omega) (fun _ h => h)
  refine Runs.seq (rhS (dst := R4O) (e := eA (eR R4W) (eM (eC 5) (eR R4_W))) (v := workPtr + 5 * W)
    (by decide) (by simp) hstd.z (by simp [hwork, hw]; repeat' apply And.intro <;> omega) (by simp [hwork, hw]) (by omega)) ?_
  intro s1 ⟨hm1, ho1, hr1⟩
  have h1 : ∀ r < 76, r ≠ R4O → s1.reg r = st.reg r := fun r h hne => hr1 r (by omega) hne
  have hstd1 : SR B s1 := hstd.of_eq (fun r h => h1 r (by omega) (by dsimp only [R4O]; omega))
  refine Runs.seq (eval_toomEvalOneStmt (M := M) (B := B) (srcReg := R4_A) (dstReg := R4O) (hiReg := R4H)
    (src := aPtr) (dst := workPtr + 5 * W) (m := m) (x := x) (st := s1)
    hB hx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hstd1.z hstd1.one hstd1.base (by rw [h1 R4_A (by decide) (by decide), ha]) ho1
    (by rw [h1 R4_M (by decide) (by decide), hm]) (by omega) (by rw [hm1]; exact hva) (by omega) (by omega)) ?_
  intro s2 ⟨hr2, hm2, hvp2, hhip2, hevP2⟩
  rw [hm1] at hevP2
  have h2 : ∀ r < 76, r ≠ R4O → r ≠ R4H → s2.reg r = st.reg r := fun r h h1' h2' => by rw [hr2 r h h2', h1 r h h1']
  refine Runs.seq (rhS (dst := R4O) (e := eA (eR R4W) (eM (eC 6) (eR R4_W))) (v := workPtr + 6 * W)
    (by decide) (by simp) (by rw [h2 RZ (by decide) (by decide) (by decide), hstd.z])
    (by simp [h2 R4W (by decide) (by decide) (by decide), hwork, h2 R4_W (by decide) (by decide) (by decide), hw]; repeat' apply And.intro <;> omega)
    (by simp [h2 R4W (by decide) (by decide) (by decide), hwork, h2 R4_W (by decide) (by decide) (by decide), hw]) (by omega)) ?_
  intro s3 ⟨hm3, ho3, hr3⟩
  have h3 : ∀ r < 76, r ≠ R4O → r ≠ R4H → s3.reg r = st.reg r := fun r h h1' h2' => by rw [hr3 r (by omega) h1', h2 r h h1' h2']
  have hstd3 : SR B s3 := hstd.of_eq (fun r h => h3 r (by omega) (by dsimp only [R4O]; omega) (by dsimp only [R4H]; omega))
  have hm03 : ME (workPtr + 5 * W) (workPtr + 5 * W + m) st s3 := fun a ha => by rw [hm3, hm2 a ha, hm1]
  refine Runs.weaken (eval_toomEvalOneStmt (M := M) (B := B) (srcReg := R4_B) (dstReg := R4O) (hiReg := R4_HIQ)
    (src := bPtr) (dst := workPtr + 6 * W) (m := m) (x := x) (st := s3)
    hB hx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hstd3.z hstd3.one hstd3.base (by rw [h3 R4_B (by decide) (by decide) (by decide), hb]) ho3
    (by rw [h3 R4_M (by decide) (by decide) (by decide), hm]) (by omega) (hm03.valid hvb (by omega)) (by omega) (by omega)) (le_refl _) ?_
  intro s4 ⟨hr4, hm4, hvq4, hhiq4, hevQ4⟩
  have hhip4 : s4.reg R4H = s2.reg R4H := by rw [hr4 R4H (by decide) (by decide), hr3 R4H (by decide) (by decide)]
  have hm24 : ME (workPtr + 6 * W) (workPtr + 6 * W + m) s2 s4 := fun a ha => by rw [hm4 a ha, hm3]
  rw [hm03.val (p := bPtr) (by omega), hm03.val (p := bPtr + m) (by omega), hm03.val (p := bPtr + 2 * m) (by omega)] at hevQ4
  exact ⟨fun r h h1' h2' h3' => by rw [hr4 r h h3', h3 r h h1' h2'],
    ME.trans (ME.mono (le_refl _) (by omega) hm03) (ME.mono (by omega) (by omega) hm4),
    by rw [hhip4]; exact hhip2, hhiq4, hm24.valid hvp2 (by omega), hvq4,
    by rw [hm24.val (by omega), hhip4]; exact hevP2, hevQ4⟩
lemma eval_toomSavePushStmt {M B sbase sp m workPtr hiP hiQ nextPhase rIdx : ℕ} {st : State}
    (hsp : 1 ≤ sp) (hnextM : nextPhase < M) (hrIdx : rIdx ≤ 3) (hhipM : hiP < M) (hhiqM : hiQ < M)
    (hstd : SR B st) (hsb : st.reg RTB = sbase) (hsp_r : st.reg R4_SP = sp)
    (hm : st.reg R4_M = m) (hw : st.reg R4_W = 2 * m + 2) (hwork : st.reg R4W = workPtr)
    (hhip : st.reg R4H = hiP) (hhiq : st.reg R4_HIQ = hiQ)
    (hM : max (sbase + (sp + 1) * 8) (workPtr + 9 * (2 * m + 2)) + 10 < M) :
    let W := 2 * m + 2
    Runs M (toomSavePushStmt nextPhase rIdx) st 90 fun st' =>
      RE 65 st st' ∧ st'.reg R4_SP = sp + 1 ∧
      ME (sbase + (sp - 1) * 8 + 5) (sbase + (sp + 1) * 8) st st' ∧
      st'.mem (sbase + (sp - 1) * 8 + 5) = nextPhase ∧
      st'.mem (sbase + (sp - 1) * 8 + 6) = hiP ∧ st'.mem (sbase + (sp - 1) * 8 + 7) = hiQ ∧
      HTF st'.mem sbase (sp + 1) (workPtr + 5 * W) (workPtr + 6 * W) (workPtr + rIdx * W) m (workPtr + 9 * W) 0 := by
  set W := 2 * m + 2; set fb := sbase + (sp - 1) * 8
  unfold toomSavePushStmt; dsimp only [stmts]
  refine Runs.weaken (T := 8 + (5 + (5 + (5 + (5 + 5 + 5 + 44))))) ?_ (by omega) (fun _ h => h)
  refine Runs.seq (rhS (dst := R40) (e := eFbase) (v := fb) (by decide) (by simp [eFbase]) hstd.z
    (by simp [eFbase, hsb, hsp_r]; repeat' apply And.intro <;> omega) (by simp [eFbase, hsb, hsp_r, fb]) (by omega)) ?_
  intro s1 ⟨hm1, hp1, hr1⟩
  have h1 : RE 76 st s1 := fun r h => hr1 r (by omega) (by dsimp only [R40]; omega)
  refine Runs.seq (rhT (addr := eA (eR R40) (eC 5)) (val := eC nextPhase) (av := fb + 5) (vv := nextPhase)
    (by simp) (by simp) (by rw [h1 RZ (by decide), hstd.z]) (by simp [hp1]; repeat' apply And.intro <;> omega)
    (by simp; omega) (by simp [hp1]) (by simp)) ?_
  intro s2 ⟨hm2, hr2⟩
  have h2 := h1.trans (RE.mono (by decide) hr2)
  have hp2 : s2.reg R40 = fb := by rw [hr2 R40 (by decide), hp1]
  refine Runs.seq (rhT (addr := eA (eR R40) (eC 6)) (val := eR R4H) (av := fb + 6) (vv := hiP)
    (by simp) (by simp) (by rw [h2 RZ (by decide), hstd.z]) (by simp [hp2]; repeat' apply And.intro <;> omega)
    (by simp [h2 R4H (by decide), hhip]; omega) (by simp [hp2]) (by simp [h2 R4H (by decide), hhip])) ?_
  intro s3 ⟨hm3, hr3⟩
  have h3 := h2.trans (RE.mono (by decide) hr3)
  have hp3 : s3.reg R40 = fb := by rw [hr3 R40 (by decide), hp2]
  refine Runs.seq (rhT (addr := eA (eR R40) (eC 7)) (val := eR R4_HIQ) (av := fb + 7) (vv := hiQ)
    (by simp) (by simp) (by rw [h3 RZ (by decide), hstd.z]) (by simp [hp3]; repeat' apply And.intro <;> omega)
    (by simp [h3 R4_HIQ (by decide), hhiq]; omega) (by simp [hp3]) (by simp [h3 R4_HIQ (by decide), hhiq])) ?_
  intro s4 ⟨hm4, hr4⟩
  have h4 := h3.trans (RE.mono (by decide) hr4)
  have hWe : ∀ k ≤ 6, ∀ s : State, RE 76 s4 s →
      (eA (eR R4W) (eM (eC k) (eR R4_W))).eval s = workPtr + k * W ∧
      (eA (eR R4W) (eM (eC k) (eR R4_W))).safe M s := fun k hk s hs => by
    have hwk : s.reg R4W = workPtr := by rw [hs R4W (by decide), h4 R4W (by decide), hwork]
    have hww : s.reg R4_W = W := by rw [hs R4_W (by decide), h4 R4_W (by decide), hw]
    have hkw : k * W ≤ 9 * W := Nat.mul_le_mul_right W (by omega)
    exact ⟨by simp [hwk, hww], by simp [hwk, hww]; repeat' apply And.intro <;> omega⟩
  refine Runs.weaken (eval_toomPushStmt (h4.std (by decide) hstd) (by rw [h4 RTB (by decide), hsb])
    (by rw [h4 R4_SP (by decide), hsp_r]) (by rw [h4 R4_M (by decide), hm]) (by rw [h4 R4_W (by decide), hw])
    (by rw [h4 R4W (by decide), hwork]) (by simp; decide) (by simp; decide) (by simp; decide)
    (hWe 5 (by decide)) (hWe 6 (by decide)) (hWe rIdx (by omega)) (by omega)) (by simp) ?_
  intro s5 ⟨hr5, hsp5, hm5, hfr5⟩
  have hm4' : s4.mem = update (update (update st.mem (fb + 5) nextPhase) (fb + 6) hiP) (fb + 7) hiQ := by
    rw [hm4, hm3, hm2, hm1]
  exact ⟨(RE.mono (by decide) h4).trans hr5, hsp5,
    fun a ha => by rw [hm5 a (by omega), hm4', update_of_ne (by omega), update_of_ne (by omega), update_of_ne (by omega)],
    by rw [hm5 _ (by omega), hm4', update_of_ne (by omega), update_of_ne (by omega), update_self],
    by rw [hm5 _ (by omega), hm4', update_of_ne (by omega), update_self],
    by rw [hm5 _ (by omega), hm4', update_self], hfr5⟩
lemma eval_toomLoadFinishStmt {M B sbase sp aPtr bPtr m workPtr hiP hiQ rIdx : ℕ} {st : State}
    (hB : 32 ≤ B) (hsp : 1 ≤ sp) (hhiP : hiP ≤ 12) (hhiQ : hiQ ≤ 12) (hrIdx : 1 ≤ rIdx ∧ rIdx ≤ 3)
    (hstd : SR B st) (hsb : st.reg RTB = sbase) (hsp_r : st.reg R4_SP = sp)
    (hm : st.reg R4_M = m) (hw : st.reg R4_W = 2 * m + 2) (hwork : st.reg R4W = workPtr)
    (hfa : st.mem (sbase + (sp - 1) * 8) = aPtr) (hfb1 : st.mem (sbase + (sp - 1) * 8 + 1) = bPtr)
    (hf6 : st.mem (sbase + (sp - 1) * 8 + 6) = hiP) (hf7 : st.mem (sbase + (sp - 1) * 8 + 7) = hiQ)
    (hdisjS : sbase + sp * 8 ≤ workPtr ∨ workPtr + 9 * (2 * m + 2) ≤ sbase + (sp - 1) * 8)
    (hvp : VL B st.mem (workPtr + 5 * (2 * m + 2)) m)
    (hvq : VL B st.mem (workPtr + 6 * (2 * m + 2)) m)
    (hvr : VL B st.mem (workPtr + rIdx * (2 * m + 2)) (2 * m))
    (hprod : oL B st.mem (workPtr + rIdx * (2 * m + 2)) (2 * m) =
      oL B st.mem (workPtr + 5 * (2 * m + 2)) m * oL B st.mem (workPtr + 6 * (2 * m + 2)) m)
    (hM : 100 * B + 200 < M) (haddrM : max (max aPtr bPtr) (max (sbase + sp * 8) (workPtr + 9 * (2 * m + 2))) + 10 < M) :
    let W := 2 * m + 2
    Runs M (tLFS rIdx) st (90 * m + 190) fun st' =>
      (∀ r < 74, r ≠ R4_A → r ≠ R4_B → r ≠ R4O → st'.reg r = st.reg r) ∧
      st'.reg R4_A = aPtr ∧ st'.reg R4_B = bPtr ∧
      ME (workPtr + rIdx * W) (workPtr + (rIdx + 1) * W) st st' ∧
      VL B st'.mem (workPtr + rIdx * W) W ∧
      oL B st'.mem (workPtr + rIdx * W) W =
        (oL B st.mem (workPtr + 5 * W) m + hiP * B ^ m) *
        (oL B st.mem (workPtr + 6 * W) m + hiQ * B ^ m) := by
  set W := 2 * m + 2; set fb := sbase + (sp - 1) * 8
  have hrW : rIdx * W + W = (rIdx + 1) * W := by ring
  have h5W : 5 * W ≤ 9 * W := Nat.mul_le_mul_right W (by decide)
  have h6W : 6 * W ≤ 9 * W := Nat.mul_le_mul_right W (by decide)
  have hrW_le : (rIdx + 1) * W ≤ 4 * W := Nat.mul_le_mul_right W (by omega)
  have h4W : 4 * W ≤ 9 * W := Nat.mul_le_mul_right W (by decide)
  have hrW_3 : rIdx * W ≤ 3 * W := Nat.mul_le_mul_right W (by omega)
  have hA : Runs M (toomLoadFinishAStmt rIdx) st (90 * m + 168) fun s' =>
      (∀ r < 74, r ≠ R4_A → r ≠ R4_B → r ≠ R4O → s'.reg r = st.reg r) ∧
      ME (workPtr + rIdx * W) (workPtr + (rIdx + 1) * W) st s' ∧
      VL B s'.mem (workPtr + rIdx * W) W ∧
      oL B s'.mem (workPtr + rIdx * W) W =
        (oL B st.mem (workPtr + 5 * W) m + hiP * B ^ m) *
        (oL B st.mem (workPtr + 6 * W) m + hiQ * B ^ m) := by
    unfold toomLoadFinishAStmt; dsimp only [stmts]
    refine Runs.weaken (T := 8 + (5 + (5 + (6 + (6 + (6 + (90 * m + 130))))))) ?_ (by omega) (fun _ h => h)
    refine Runs.seq (rhS (dst := R40) (e := eFbase) (v := fb) (by decide) (by simp [eFbase]) hstd.z
      (by simp [eFbase, hsb, hsp_r]; repeat' apply And.intro <;> omega) (by simp [eFbase, hsb, hsp_r, fb]) (by omega)) ?_
    intro s1 ⟨hm1, hp1, hr1⟩
    have h1 : RE 76 st s1 := fun r h => hr1 r (by omega) (by dsimp only [R40]; omega)
    refine Runs.seq (rhS (dst := R4H) (e := eX (eA (eR R40) (eC 6))) (v := hiP) (by decide) (by simp)
      (by rw [h1 RZ (by decide), hstd.z]) (by simp [hp1]; repeat' apply And.intro <;> omega) (by simp [hp1, hm1, hf6]) (by omega)) ?_
    intro s2 ⟨hm2, hhip2, hr2⟩
    have h2 : RE 74 st s2 := fun r h => by rw [hr2 r (by omega) (by dsimp only [R4H]; omega), h1 r (by omega)]
    have hp2 : s2.reg R40 = fb := by rw [hr2 R40 (by decide) (by decide), hp1]
    refine Runs.seq (rhS (dst := R4_HIQ) (e := eX (eA (eR R40) (eC 7))) (v := hiQ) (by decide) (by simp)
      (by rw [h2 RZ (by decide), hstd.z]) (by simp [hp2]; repeat' apply And.intro <;> omega) (by simp [hp2, hm2, hm1, hf7]) (by omega)) ?_
    intro s3 ⟨hm3, hhiq3, hr3⟩
    have h3 : RE 74 st s3 := fun r h => by rw [hr3 r (by omega) (by dsimp only [R4_HIQ]; omega), h2 r h]
    have hhip3 : s3.reg R4H = hiP := by rw [hr3 R4H (by decide) (by decide), hhip2]
    refine Runs.seq (rhS (dst := R4_A) (e := eA (eR R4W) (eM (eC 5) (eR R4_W))) (v := workPtr + 5 * W) (by decide) (by simp)
      (by rw [h3 RZ (by decide), hstd.z]) (by simp [h3 R4W (by decide), hwork, h3 R4_W (by decide), hw]; repeat' apply And.intro <;> omega)
      (by simp [h3 R4W (by decide), hwork, h3 R4_W (by decide), hw]) (by omega)) ?_
    intro s4 ⟨hm4, ha4, hr4⟩
    have h4 : ∀ r < 74, r ≠ R4_A → s4.reg r = st.reg r := fun r h hne => by rw [hr4 r (by omega) hne, h3 r h]
    refine Runs.seq (rhS (dst := R4_B) (e := eA (eR R4W) (eM (eC 6) (eR R4_W))) (v := workPtr + 6 * W) (by decide) (by simp)
      (by rw [h4 RZ (by decide) (by decide), hstd.z])
      (by simp [h4 R4W (by decide) (by decide), hwork, h4 R4_W (by decide) (by decide), hw]; repeat' apply And.intro <;> omega)
      (by simp [h4 R4W (by decide) (by decide), hwork, h4 R4_W (by decide) (by decide), hw]) (by omega)) ?_
    intro s5 ⟨hm5, hb5, hr5⟩
    have h5 : ∀ r < 74, r ≠ R4_A → r ≠ R4_B → s5.reg r = st.reg r := fun r h h1' h2' => by rw [hr5 r (by omega) h2', h4 r h h1']
    refine Runs.seq (rhS (dst := R4O) (e := eA (eR R4W) (eM (eC rIdx) (eR R4_W))) (v := workPtr + rIdx * W) (by decide) (by simp)
      (by rw [h5 RZ (by decide) (by decide) (by decide), hstd.z])
      (by simp [h5 R4W (by decide) (by decide) (by decide), hwork, h5 R4_W (by decide) (by decide) (by decide), hw]; repeat' apply And.intro <;> omega)
      (by simp [h5 R4W (by decide) (by decide) (by decide), hwork, h5 R4_W (by decide) (by decide) (by decide), hw]) (by omega)) ?_
    intro s6 ⟨hm6, ho6, hr6⟩
    have h6 : ∀ r < 74, r ≠ R4_A → r ≠ R4_B → r ≠ R4O → s6.reg r = st.reg r := fun r h h1' h2' h3' => by rw [hr6 r (by omega) h3', h5 r h h1' h2']
    have hstd6 : SR B s6 := hstd.of_eq (fun r h => h6 r (by omega) (by dsimp only [R4_A]; omega) (by dsimp only [R4_B]; omega) (by dsimp only [R4O]; omega))
    have hmem6 : s6.mem = st.mem := by rw [hm6, hm5, hm4, hm3, hm2, hm1]
    refine Runs.weaken (eval_toomFinishPtStmt (M := M) (B := B) (pReg := R4_A) (qReg := R4_B) (rReg := R4O)
      (pPtr := workPtr + 5 * W) (qPtr := workPtr + 6 * W) (rPtr := workPtr + rIdx * W) (m := m) (hiP := hiP) (hiQ := hiQ) (st := s6)
      hB hhiP hhiQ (by decide) (by decide) (by decide) hstd6.z hstd6.one hstd6.base
      (by rw [hr6 R4_A (by decide) (by decide), hr5 R4_A (by decide) (by decide), ha4])
      (by rw [hr6 R4_B (by decide) (by decide), hb5]) ho6
      (by rw [h6 R4_M (by decide) (by decide) (by decide) (by decide), hm])
      (by rw [h6 R4_W (by decide) (by decide) (by decide) (by decide), hw])
      (by rw [hr6 R4H (by decide) (by decide), hr5 R4H (by decide) (by decide), hr4 R4H (by decide) (by decide), hhip3])
      (by rw [hr6 R4_HIQ (by decide) (by decide), hr5 R4_HIQ (by decide) (by decide), hr4 R4_HIQ (by decide) (by decide), hhiq3])
      (by omega) (by omega) (by rw [hmem6]; exact hvp) (by rw [hmem6]; exact hvq) (by rw [hmem6]; exact hvr)
      (by rw [hmem6]; exact hprod) hM (by omega)) (le_refl _) ?_
    intro s7 ⟨hr7, hm7, hvr7, hval7⟩
    exact ⟨fun r h h1' h2' h3' => by rw [hr7 r (by omega), h6 r h h1' h2' h3'],
      fun a ha => by rw [hm7 a (by omega), hmem6], hvr7, by rw [hval7, hmem6]⟩
  unfold tLFS
  refine Runs.weaken (T := (90 * m + 168) + (8 + (3 + 5))) ?_ (by omega) (fun _ h => h)
  refine Runs.seq hA ?_
  intro s1 ⟨hr1, hm1, hvr1, hval1⟩
  unfold toomLoadFinishBStmt; dsimp only [stmts]
  have h1z : s1.reg RZ = 0 := by rw [hr1 RZ (by decide) (by decide) (by decide) (by decide), hstd.z]
  have h1sb : s1.reg RTB = sbase := by rw [hr1 RTB (by decide) (by decide) (by decide) (by decide), hsb]
  have h1sp : s1.reg R4_SP = sp := by rw [hr1 R4_SP (by decide) (by decide) (by decide) (by decide), hsp_r]
  refine Runs.seq (rhS (dst := R40) (e := eFbase) (v := fb) (by decide) (by simp [eFbase]) h1z
    (by simp [eFbase, h1sb, h1sp]; repeat' apply And.intro <;> omega) (by simp [eFbase, h1sb, h1sp, fb]) (by omega)) ?_
  intro s2 ⟨hm2, hp2, hr2⟩
  have hfa2 : s2.mem fb = aPtr := by rw [hm2, hm1 fb (by omega), hfa]
  have hfb2 : s2.mem (fb + 1) = bPtr := by rw [hm2, hm1 (fb + 1) (by omega), hfb1]
  refine Runs.seq (rhS (dst := R4_A) (e := eX (eR R40)) (v := aPtr) (by decide) (by simp)
    (by rw [hr2 RZ (by decide) (by decide), h1z]) (by simp [hp2]; omega) (by simp [hp2, hfa2]) (by omega)) ?_
  intro s3 ⟨hm3, ha3, hr3⟩
  refine Runs.weaken (rhS (dst := R4_B) (e := eX (eA (eR R40) (eC 1))) (v := bPtr) (by decide) (by simp)
    (by rw [hr3 RZ (by decide) (by decide), hr2 RZ (by decide) (by decide), h1z])
    (by simp [hr3 R40 (by decide) (by decide), hp2]; repeat' apply And.intro <;> omega)
    (by simp [hr3 R40 (by decide) (by decide), hp2, hm3, hfb2]) (by omega)) (le_refl _) ?_
  intro s4 ⟨hm4, hb4, hr4⟩
  have hmem14 : s4.mem = s1.mem := by rw [hm4, hm3, hm2]
  exact ⟨fun r h h1' h2' h3' => by
      rw [hr4 r (by omega) h2', hr3 r (by omega) h1', hr2 r (by omega) (by dsimp only [R40]; omega), hr1 r h h1' h2' h3'],
    by rw [hr4 R4_A (by decide) (by decide), ha3], hb4,
    fun a ha => by rw [hmem14, hm1 a ha], by rw [hmem14]; exact hvr1, by rw [hmem14]; exact hval1⟩
lemma eval_toomEvalPushStmt {M B sbase sp aPtr bPtr m workPtr x nextPhase rIdx : ℕ} {st : State}
    (hB : 32 ≤ B) (hsp : 1 ≤ sp) (hx : x ≤ 3) (hnextM : nextPhase < M) (hrIdx : rIdx ≤ 3)
    (hstd : SR B st) (hsb : st.reg RTB = sbase) (hsp_r : st.reg R4_SP = sp)
    (ha : st.reg R4_A = aPtr) (hb : st.reg R4_B = bPtr) (hm : st.reg R4_M = m)
    (hw : st.reg R4_W = 2 * m + 2) (hwork : st.reg R4W = workPtr)
    (hdisjS : sbase + (sp + 1) * 8 ≤ workPtr ∨ workPtr + 9 * (2 * m + 2) ≤ sbase + (sp - 1) * 8)
    (hdisjA : aPtr + 3 * m ≤ workPtr ∨ workPtr + 9 * (2 * m + 2) ≤ aPtr)
    (hdisjB : bPtr + 3 * m ≤ workPtr ∨ workPtr + 9 * (2 * m + 2) ≤ bPtr)
    (hva : VL B st.mem aPtr (3 * m)) (hvb : VL B st.mem bPtr (3 * m))
    (hM : 100 * B + 200 < M)
    (haddrM : max (max (aPtr + 3 * m) (bPtr + 3 * m)) (max (sbase + (sp + 1) * 8) (workPtr + 9 * (2 * m + 2))) + 10 < M) :
    let W := 2 * m + 2
    Runs M (tEPS x nextPhase rIdx) st (160 * m + 190) fun st' =>
      RE 65 st st' ∧ st'.reg R4_SP = sp + 1 ∧
      (∀ a, (a < sbase + (sp - 1) * 8 + 5 ∨ sbase + (sp + 1) * 8 ≤ a) →
        (a < workPtr + 5 * W ∨ workPtr + 7 * W ≤ a) → st'.mem a = st.mem a) ∧
      st'.mem (sbase + (sp - 1) * 8 + 5) = nextPhase ∧
      st'.mem (sbase + (sp - 1) * 8 + 6) ≤ 12 ∧ st'.mem (sbase + (sp - 1) * 8 + 7) ≤ 12 ∧
      VL B st'.mem (workPtr + 5 * W) m ∧ VL B st'.mem (workPtr + 6 * W) m ∧
      oL B st'.mem (workPtr + 5 * W) m + st'.mem (sbase + (sp - 1) * 8 + 6) * B ^ m =
        oL B st.mem aPtr m + x * oL B st.mem (aPtr + m) m + (x * x) * oL B st.mem (aPtr + 2 * m) m ∧
      oL B st'.mem (workPtr + 6 * W) m + st'.mem (sbase + (sp - 1) * 8 + 7) * B ^ m =
        oL B st.mem bPtr m + x * oL B st.mem (bPtr + m) m + (x * x) * oL B st.mem (bPtr + 2 * m) m ∧
      HTF st'.mem sbase (sp + 1) (workPtr + 5 * W) (workPtr + 6 * W) (workPtr + rIdx * W) m (workPtr + 9 * W) 0 := by
  set W := 2 * m + 2; have hxx : x * x ≤ 9 := Nat.mul_le_mul hx hx
  unfold tEPS
  refine Runs.weaken (T := (160 * m + 100) + 90) ?_ (by omega) (fun _ h => h)
  refine Runs.seq (eval_toomEvalPairStmt hB hx hstd ha hb hm hw hwork hdisjA hdisjB hva hvb hM (by omega)) ?_
  intro s1 ⟨hr1, hm1, hhip1, hhiq1, hvp1, hvq1, hevP1, hevQ1⟩
  have hstd1 : SR B s1 := hstd.of_eq (fun r h => hr1 r (by omega) (by dsimp only [R4O]; omega) (by dsimp only [R4H]; omega) (by dsimp only [R4_HIQ]; omega))
  refine Runs.weaken (eval_toomSavePushStmt hsp hnextM hrIdx (by omega) (by omega) hstd1
    (by rw [hr1 RTB (by decide) (by decide) (by decide) (by decide), hsb])
    (by rw [hr1 R4_SP (by decide) (by decide) (by decide) (by decide), hsp_r])
    (by rw [hr1 R4_M (by decide) (by decide) (by decide) (by decide), hm])
    (by rw [hr1 R4_W (by decide) (by decide) (by decide) (by decide), hw])
    (by rw [hr1 R4W (by decide) (by decide) (by decide) (by decide), hwork]) rfl rfl (by omega)) (le_refl _) ?_
  intro s2 ⟨hr2, hsp2, hm2, hf5, hf6, hf7, hfr2⟩
  exact ⟨fun r h => (hr2 r h).trans (hr1 r (by omega) (by dsimp only [R4O]; omega) (by dsimp only [R4H]; omega) (by dsimp only [R4_HIQ]; omega)),
    hsp2, fun a h1 h2 => by rw [hm2 a h1, hm1 a h2], hf5, by rw [hf6]; omega, by rw [hf7]; omega,
    hm2.valid hvp1 (by omega), hm2.valid hvq1 (by omega),
    by rw [hm2.val (by omega), hf6]; exact hevP1, by rw [hm2.val (by omega), hf7]; exact hevQ1, hfr2⟩
lemma eval_toomPh0Stmt {M B sbase sp aPtr bPtr m workPtr : ℕ} {st : State}
    (hsp : 1 ≤ sp) (hstd : SR B st) (hsb : st.reg RTB = sbase) (hsp_r : st.reg R4_SP = sp)
    (ha : st.reg R4_A = aPtr) (hb : st.reg R4_B = bPtr) (hm : st.reg R4_M = m)
    (hw : st.reg R4_W = 2 * m + 2) (hwork : st.reg R4W = workPtr)
    (hM : max (max aPtr bPtr) (max (sbase + (sp + 1) * 8) (workPtr + 9 * (2 * m + 2))) + 10 < M) :
    Runs M toomPh0Stmt st 65 fun st' =>
      RE 65 st st' ∧ st'.reg R4_SP = sp + 1 ∧
      ME (sbase + (sp - 1) * 8 + 5) (sbase + (sp + 1) * 8) st st' ∧
      st'.mem (sbase + (sp - 1) * 8 + 5) = 1 ∧
      HTF st'.mem sbase (sp + 1) aPtr bPtr workPtr m (workPtr + 9 * (2 * m + 2)) 0 := by
  set W := 2 * m + 2; set fb := sbase + (sp - 1) * 8
  unfold toomPh0Stmt
  refine Runs.weaken (T := 11 + (1 + 1 + 1 + 44)) ?_ (by omega) (fun _ h => h)
  refine Runs.seq (rhT (addr := eA eFbase (eC 5)) (val := eC 1) (av := fb + 5) (vv := 1)
    (by simp [eFbase]) (by simp) hstd.z (by simp [eFbase, hsb, hsp_r]; repeat' apply And.intro <;> omega)
    (by simp; omega) (by simp [eFbase, hsb, hsp_r, fb]) (by simp)) ?_
  intro s1 ⟨hm1, hr1⟩
  refine Runs.weaken (eval_toomPushStmt (caVal := aPtr) (cbVal := bPtr) (coutVal := workPtr) (hr1.std (by decide) hstd) (by rw [hr1 RTB (by decide), hsb])
    (by rw [hr1 R4_SP (by decide), hsp_r]) (by rw [hr1 R4_M (by decide), hm]) (by rw [hr1 R4_W (by decide), hw])
    (by rw [hr1 R4W (by decide), hwork]) (by decide) (by decide) (by decide)
    (fun s hs => ⟨by simp [hs R4_A (by decide), hr1 R4_A (by decide), ha], by simp [hs R4_A (by decide), hr1 R4_A (by decide), ha]; omega⟩)
    (fun s hs => ⟨by simp [hs R4_B (by decide), hr1 R4_B (by decide), hb], by simp [hs R4_B (by decide), hr1 R4_B (by decide), hb]; omega⟩)
    (fun s hs => ⟨by simp [hs R4W (by decide), hr1 R4W (by decide), hwork], by simp [hs R4W (by decide), hr1 R4W (by decide), hwork]; omega⟩)
    (by omega)) (by simp) ?_
  intro s2 ⟨hr2, hsp2, hm2, hfr2⟩
  exact ⟨(RE.mono (by decide) hr1).trans hr2, hsp2,
    fun a h => by rw [hm2 a (by omega), hm1, update_of_ne (by omega)],
    by rw [hm2 _ (by omega), hm1, update_self], hfr2⟩
lemma eval_toomPh1Stmt {M B sbase sp aPtr bPtr m workPtr : ℕ} {st : State}
    (hB : 32 ≤ B) (hsp : 1 ≤ sp) (hstd : SR B st) (hsb : st.reg RTB = sbase) (hsp_r : st.reg R4_SP = sp)
    (ha : st.reg R4_A = aPtr) (hb : st.reg R4_B = bPtr) (hm : st.reg R4_M = m)
    (hw : st.reg R4_W = 2 * m + 2) (hwork : st.reg R4W = workPtr)
    (hdisjS : sbase + (sp + 1) * 8 ≤ workPtr ∨ workPtr + 9 * (2 * m + 2) ≤ sbase + (sp - 1) * 8)
    (hdisjA : aPtr + 3 * m ≤ workPtr ∨ workPtr + 9 * (2 * m + 2) ≤ aPtr)
    (hdisjB : bPtr + 3 * m ≤ workPtr ∨ workPtr + 9 * (2 * m + 2) ≤ bPtr)
    (hva : VL B st.mem aPtr (3 * m)) (hvb : VL B st.mem bPtr (3 * m))
    (hvr0 : VL B st.mem workPtr (2 * m))
    (hM : 100 * B + 200 < M)
    (haddrM : max (max (aPtr + 3 * m) (bPtr + 3 * m)) (max (sbase + (sp + 1) * 8) (workPtr + 9 * (2 * m + 2))) + 10 < M) :
    let W := 2 * m + 2
    Runs M toomPh1Stmt st (160 * m + 215) fun st' =>
      RE 65 st st' ∧ st'.reg R4_SP = sp + 1 ∧
      (∀ a, (a < sbase + (sp - 1) * 8 + 5 ∨ sbase + (sp + 1) * 8 ≤ a) →
        (a < workPtr + 2 * m ∨ workPtr + W ≤ a) →
        (a < workPtr + 5 * W ∨ workPtr + 7 * W ≤ a) → st'.mem a = st.mem a) ∧
      st'.mem (sbase + (sp - 1) * 8 + 5) = 2 ∧
      st'.mem (sbase + (sp - 1) * 8 + 6) ≤ 12 ∧ st'.mem (sbase + (sp - 1) * 8 + 7) ≤ 12 ∧
      VL B st'.mem workPtr W ∧ oL B st'.mem workPtr W = oL B st.mem workPtr (2 * m) ∧
      VL B st'.mem (workPtr + 5 * W) m ∧ VL B st'.mem (workPtr + 6 * W) m ∧
      oL B st'.mem (workPtr + 5 * W) m + st'.mem (sbase + (sp - 1) * 8 + 6) * B ^ m =
        oL B st.mem aPtr m + oL B st.mem (aPtr + m) m + oL B st.mem (aPtr + 2 * m) m ∧
      oL B st'.mem (workPtr + 6 * W) m + st'.mem (sbase + (sp - 1) * 8 + 7) * B ^ m =
        oL B st.mem bPtr m + oL B st.mem (bPtr + m) m + oL B st.mem (bPtr + 2 * m) m ∧
      HTF st'.mem sbase (sp + 1) (workPtr + 5 * W) (workPtr + 6 * W) (workPtr + W) m (workPtr + 9 * W) 0 := by
  set W := 2 * m + 2
  unfold toomPh1Stmt; dsimp only [stmts]
  refine Runs.weaken (T := 7 + (9 + (160 * m + 190))) ?_ (by omega) (fun _ h => h)
  refine Runs.seq (rhT (addr := eA (eR R4W) (eM (eC 2) (eR R4_M))) (val := eC 0)
    (av := workPtr + 2 * m) (vv := 0) (by simp) (by simp) hstd.z
    (by simp [hwork, hm]; repeat' apply And.intro <;> omega) (by simp; omega) (by simp [hwork, hm]) (by simp)) ?_
  intro s1 ⟨hm1, hr1⟩
  refine Runs.seq (rhT (addr := eA (eA (eR R4W) (eM (eC 2) (eR R4_M))) (eC 1)) (val := eC 0)
    (av := workPtr + 2 * m + 1) (vv := 0) (by simp) (by simp) (by rw [hr1 RZ (by decide), hstd.z])
    (by simp [hr1 R4W (by decide), hwork, hr1 R4_M (by decide), hm]; repeat' apply And.intro <;> omega)
    (by simp; omega) (by simp [hr1 R4W (by decide), hwork, hr1 R4_M (by decide), hm]) (by simp)) ?_
  intro s2 ⟨hm2, hr2⟩
  have h12 : RE 100 st s2 := hr1.trans hr2
  have hm02 : ME (workPtr + 2 * m) (workPtr + W) st s2 := fun a ha => by
    rw [hm2, hm1, update_of_ne (by omega), update_of_ne (by omega)]
  refine Runs.weaken (eval_toomEvalPushStmt hB hsp (by decide) (by omega) (by decide)
    (h12.std (by decide) hstd) (by rw [h12 RTB (by decide), hsb]) (by rw [h12 R4_SP (by decide), hsp_r])
    (by rw [h12 R4_A (by decide), ha]) (by rw [h12 R4_B (by decide), hb]) (by rw [h12 R4_M (by decide), hm])
    (by rw [h12 R4_W (by decide), hw]) (by rw [h12 R4W (by decide), hwork])
    hdisjS hdisjA hdisjB (hm02.valid hva (by omega)) (hm02.valid hvb (by omega)) hM haddrM) (le_refl _) ?_
  intro s3 ⟨hr3, hsp3, hm3, hf5, hf6, hf7, hvp3, hvq3, hevP3, hevQ3, hfr3⟩
  rw [hm02.val (p := aPtr) (by omega), hm02.val (p := aPtr + m) (by omega), hm02.val (p := aPtr + 2 * m) (by omega)] at hevP3; simp only [one_mul] at hevP3
  rw [hm02.val (p := bPtr) (by omega), hm02.val (p := bPtr + m) (by omega), hm02.val (p := bPtr + 2 * m) (by omega)] at hevQ3; simp only [one_mul] at hevQ3
  have hr0_v : VL B s3.mem workPtr W := fun i hi => by
    rw [hm3 _ (by omega) (by omega), hm2, hm1]
    by_cases h2m : i < 2 * m
    · rw [update_of_ne (by omega), update_of_ne (by omega)]; exact hvr0 i h2m
    · by_cases h2m1 : i = 2 * m
      · subst h2m1; rw [update_of_ne (by omega), update_self]; omega
      · have : workPtr + i = workPtr + 2 * m + 1 := by omega
        rw [this, update_self]; omega
  have hr0_val : oL B s3.mem workPtr W = oL B st.mem workPtr (2 * m) := by
    rw [oLZT (l1 := 2 * m) (by omega) (fun i h1' h2' => by
      rw [hm3 _ (by omega) (by omega), hm2, hm1]
      by_cases h2m1 : i = 2 * m
      · subst h2m1; rw [update_of_ne (by omega), update_self]
      · have : workPtr + i = workPtr + 2 * m + 1 := by omega
        rw [this, update_self])]
    exact oLC (fun i hi => by rw [hm3 _ (by omega) (by omega), hm02 _ (by omega)])
  exact ⟨(RE.mono (by decide) h12).trans hr3, hsp3,
    fun a h1' h2' h3' => by rw [hm3 a h1' h3', hm02 a h2'],
    hf5, hf6, hf7, hr0_v, hr0_val, hvp3, hvq3, hevP3, hevQ3, by simpa [one_mul] using hfr3⟩
lemma eval_toomPh4PushStmt {M B sbase sp aPtr bPtr m workPtr : ℕ} {st : State}
    (hsp : 1 ≤ sp) (hstd : SR B st) (hsb : st.reg RTB = sbase) (hsp_r : st.reg R4_SP = sp)
    (ha : st.reg R4_A = aPtr) (hb : st.reg R4_B = bPtr) (hm : st.reg R4_M = m)
    (hw : st.reg R4_W = 2 * m + 2) (hwork : st.reg R4W = workPtr)
    (hM : max (max (aPtr + 3 * m) (bPtr + 3 * m)) (max (sbase + (sp + 1) * 8) (workPtr + 9 * (2 * m + 2))) + 10 < M) :
    let W := 2 * m + 2
    Runs M toomPh4PushStmt st 75 fun st' =>
      RE 65 st st' ∧ st'.reg R4_SP = sp + 1 ∧
      ME (sbase + (sp - 1) * 8 + 5) (sbase + (sp + 1) * 8) st st' ∧
      st'.mem (sbase + (sp - 1) * 8 + 5) = 5 ∧
      HTF st'.mem sbase (sp + 1) (aPtr + 2 * m) (bPtr + 2 * m) (workPtr + 4 * W) m (workPtr + 9 * W) 0 := by
  set W := 2 * m + 2; set fb := sbase + (sp - 1) * 8
  unfold toomPh4PushStmt
  refine Runs.weaken (T := 11 + (5 + 5 + 5 + 44)) ?_ (by omega) (fun _ h => h)
  refine Runs.seq (rhT (addr := eA eFbase (eC 5)) (val := eC 5) (av := fb + 5) (vv := 5)
    (by simp [eFbase]) (by simp) hstd.z (by simp [eFbase, hsb, hsp_r]; repeat' apply And.intro <;> omega)
    (by simp; omega) (by simp [eFbase, hsb, hsp_r, fb]) (by simp)) ?_
  intro s1 ⟨hm1, hr1⟩
  refine Runs.weaken (eval_toomPushStmt (caVal := aPtr + 2 * m) (cbVal := bPtr + 2 * m) (coutVal := workPtr + 4 * W) (hr1.std (by decide) hstd) (by rw [hr1 RTB (by decide), hsb])
    (by rw [hr1 R4_SP (by decide), hsp_r]) (by rw [hr1 R4_M (by decide), hm]) (by rw [hr1 R4_W (by decide), hw])
    (by rw [hr1 R4W (by decide), hwork]) (by decide) (by decide) (by decide)
    (fun s hs => ⟨by simp [hs R4_A (by decide), hr1 R4_A (by decide), ha, hs R4_M (by decide), hr1 R4_M (by decide), hm],
      by simp [hs R4_A (by decide), hr1 R4_A (by decide), ha, hs R4_M (by decide), hr1 R4_M (by decide), hm]; repeat' apply And.intro <;> omega⟩)
    (fun s hs => ⟨by simp [hs R4_B (by decide), hr1 R4_B (by decide), hb, hs R4_M (by decide), hr1 R4_M (by decide), hm],
      by simp [hs R4_B (by decide), hr1 R4_B (by decide), hb, hs R4_M (by decide), hr1 R4_M (by decide), hm]; repeat' apply And.intro <;> omega⟩)
    (fun s hs => ⟨by simp [hs R4W (by decide), hr1 R4W (by decide), hwork, hs R4_W (by decide), hr1 R4_W (by decide), hw],
      by simp [hs R4W (by decide), hr1 R4W (by decide), hwork, hs R4_W (by decide), hr1 R4_W (by decide), hw]; repeat' apply And.intro <;> omega⟩)
    (by omega)) (by simp) ?_
  intro s2 ⟨hr2, hsp2, hm2, hfr2⟩
  exact ⟨(RE.mono (by decide) hr1).trans hr2, hsp2,
    fun a h => by rw [hm2 a (by omega), hm1, update_of_ne (by omega)],
    by rw [hm2 _ (by omega), hm1, update_self], hfr2⟩
lemma eval_toomPh5SetupAStmt {M B m workPtr v4 : ℕ} {st : State}
    (hB : 32 ≤ B) (hstd : SR B st) (hm : st.reg R4_M = m)
    (hw : st.reg R4_W = 2 * m + 2) (hwork : st.reg R4W = workPtr)
    (hv4 : VL B st.mem (workPtr + 4 * (2 * m + 2)) (2 * m))
    (hval4 : oL B st.mem (workPtr + 4 * (2 * m + 2)) (2 * m) = v4)
    (haddrM : workPtr + 9 * (2 * m + 2) + 10 < M) :
    let W := 2 * m + 2
    Runs M toomPh5SetupAStmt st 42 fun s' =>
      RE 76 st s' ∧ ME (workPtr + 4 * W + 2 * m) (workPtr + 5 * W) st s' ∧
      s'.reg R40 = workPtr ∧ s'.reg R41 = workPtr + W ∧ s'.reg R42 = workPtr + 2 * W ∧ s'.reg R4_P4 = workPtr + 4 * W ∧
      VL B s'.mem (workPtr + 4 * W) W ∧ oL B s'.mem (workPtr + 4 * W) W = v4 := by
  set W := 2 * m + 2
  unfold toomPh5SetupAStmt; dsimp only [stmts]
  refine Runs.weaken (T := 6 + (7 + (9 + (2 + (4 + 6))))) ?_ (by omega) (fun _ h => h)
  refine Runs.seq (rhS (dst := R4_P4) (e := eA (eR R4W) (eM (eC 4) (eR R4_W))) (v := workPtr + 4 * W)
    (by decide) (by simp) hstd.z (by simp [hwork, hw]; repeat' apply And.intro <;> omega) (by simp [hwork, hw]) (by omega)) ?_
  intro s1 ⟨hm1, hp4, hr1⟩
  have h1 : RE 76 st s1 := fun r h => hr1 r (by omega) (by dsimp only [R4_P4]; omega)
  refine Runs.seq (rhT (addr := eA (eR R4_P4) (eM (eC 2) (eR R4_M))) (val := eC 0)
    (av := workPtr + 4 * W + 2 * m) (vv := 0) (by simp) (by simp) (by rw [h1 RZ (by decide), hstd.z])
    (by simp [hp4, h1 R4_M (by decide), hm]; repeat' apply And.intro <;> omega) (by simp; omega)
    (by simp [hp4, h1 R4_M (by decide), hm]) (by simp)) ?_
  intro s2 ⟨hm2, hr2⟩
  have h2 := h1.trans (RE.mono (by decide) hr2)
  have hp4_2 : s2.reg R4_P4 = workPtr + 4 * W := by rw [hr2 R4_P4 (by decide), hp4]
  refine Runs.seq (rhT (addr := eA (eA (eR R4_P4) (eM (eC 2) (eR R4_M))) (eC 1)) (val := eC 0)
    (av := workPtr + 4 * W + 2 * m + 1) (vv := 0) (by simp) (by simp) (by rw [h2 RZ (by decide), hstd.z])
    (by simp [hp4_2, h2 R4_M (by decide), hm]; repeat' apply And.intro <;> omega) (by simp; omega)
    (by simp [hp4_2, h2 R4_M (by decide), hm]) (by simp)) ?_
  intro s3 ⟨hm3, hr3⟩
  have h3 := h2.trans (RE.mono (by decide) hr3)
  have hp4_3 : s3.reg R4_P4 = workPtr + 4 * W := by rw [hr3 R4_P4 (by decide), hp4_2]
  refine Runs.seq (rhS (dst := R40) (e := eR R4W) (v := workPtr) (by decide) (by simp)
    (by rw [h3 RZ (by decide), hstd.z]) (by simp [h3 R4W (by decide), hwork]; omega)
    (by simp [h3 R4W (by decide), hwork]) (by omega)) ?_
  intro s4 ⟨hm4, hp0, hr4⟩
  have h4 : RE 76 st s4 := fun r h => by rw [hr4 r (by omega) (by dsimp only [R40]; omega), h3 r h]
  refine Runs.seq (rhS (dst := R41) (e := eA (eR R4W) (eR R4_W)) (v := workPtr + W) (by decide) (by simp)
    (by rw [h4 RZ (by decide), hstd.z]) (by simp [h4 R4W (by decide), hwork, h4 R4_W (by decide), hw]; repeat' apply And.intro <;> omega)
    (by simp [h4 R4W (by decide), hwork, h4 R4_W (by decide), hw]) (by omega)) ?_
  intro s5 ⟨hm5, hp1, hr5⟩
  have h5 : RE 76 st s5 := fun r h => by rw [hr5 r (by omega) (by dsimp only [R41]; omega), h4 r h]
  refine Runs.weaken (rhS (dst := R42) (e := eA (eR R4W) (eM (eC 2) (eR R4_W))) (v := workPtr + 2 * W) (by decide) (by simp)
    (by rw [h5 RZ (by decide), hstd.z]) (by simp [h5 R4W (by decide), hwork, h5 R4_W (by decide), hw]; repeat' apply And.intro <;> omega)
    (by simp [h5 R4W (by decide), hwork, h5 R4_W (by decide), hw]) (by omega)) (le_refl _) ?_
  intro s6 ⟨hm6, hp2, hr6⟩
  have hmem : s6.mem = update (update st.mem (workPtr + 4 * W + 2 * m) 0) (workPtr + 4 * W + 2 * m + 1) 0 := by
    rw [hm6, hm5, hm4, hm3, hm2, hm1]
  exact ⟨fun r h => by rw [hr6 r (by omega) (by dsimp only [R42]; omega), h5 r h],
    fun a ha => by rw [hmem, update_of_ne (by omega), update_of_ne (by omega)],
    by rw [hr6 R40 (by decide) (by decide), hr5 R40 (by decide) (by decide), hp0],
    by rw [hr6 R41 (by decide) (by decide), hp1], hp2,
    by rw [hr6 R4_P4 (by decide) (by decide), hr5 R4_P4 (by decide) (by decide), hr4 R4_P4 (by decide) (by decide), hp4_3],
    fun i hi => by
      rw [hmem]; by_cases h2m : i < 2 * m
      · rw [update_of_ne (by omega), update_of_ne (by omega)]; exact hv4 i h2m
      · by_cases h2m1 : i = 2 * m
        · subst h2m1; rw [update_of_ne (by omega), update_self]; omega
        · have : workPtr + 4 * W + i = workPtr + 4 * W + 2 * m + 1 := by omega
          rw [this, update_self]; omega,
    by rw [oLZT (l1 := 2 * m) (by omega) (fun i h1' h2' => by
         rw [hmem]; by_cases h2m1 : i = 2 * m
         · subst h2m1; rw [update_of_ne (by omega), update_self]
         · have : workPtr + 4 * W + i = workPtr + 4 * W + 2 * m + 1 := by omega
           rw [this, update_self])]
       rw [← hval4]; exact oLC (fun i hi => by rw [hmem, update_of_ne (by omega), update_of_ne (by omega)])⟩
lemma eval_toomPh5SetupBStmt {M B W workPtr : ℕ} {st : State}
    (hstd : SR B st) (hw : st.reg R4_W = W) (hwork : st.reg R4W = workPtr)
    (haddrM : workPtr + 9 * W + 10 < M) :
    Runs M toomPh5SetupBStmt st 35 fun s' =>
      s'.mem = st.mem ∧
      (∀ r < 81, r ≠ R43 → r ≠ R4_A → r ≠ R4_B → r ≠ R4H → r ≠ R4_HIQ → s'.reg r = st.reg r) ∧
      s'.reg R43 = workPtr + 3 * W ∧ s'.reg R4_A = workPtr + 5 * W ∧
      s'.reg R4_B = workPtr + 6 * W ∧ s'.reg R4H = workPtr + 7 * W ∧ s'.reg R4_HIQ = workPtr + 8 * W := by
  have hstep : ∀ (dst k : ℕ) (s : State), dst < 100 → k ≤ 8 →
      s.reg RZ = 0 → s.reg R4W = workPtr → s.reg R4_W = W →
      Runs M (hSet dst (eA (eR R4W) (eM (eC k) (eR R4_W)))) s 6 fun s' =>
        s'.mem = s.mem ∧ s'.reg dst = workPtr + k * W ∧ (∀ r < 100, r ≠ dst → s'.reg r = s.reg r) := fun dst k s hd hk hz hwk hww => by
    have hkw : k * W ≤ 9 * W := Nat.mul_le_mul_right W (by omega)
    exact rhS hd (by simp) hz (by simp [hwk, hww]; repeat' apply And.intro <;> omega) (by simp [hwk, hww]) (by omega)
  unfold toomPh5SetupBStmt; dsimp only [stmts]
  refine Runs.weaken (T := 6 + (6 + (6 + (6 + 6)))) ?_ (by omega) (fun _ h => h)
  refine Runs.seq (hstep R43 3 st (by decide) (by decide) hstd.z hwork hw) ?_
  intro s2 ⟨hm2, hp3, hr2⟩
  refine Runs.seq (hstep R4_A 5 s2 (by decide) (by decide) (by rw [hr2 RZ (by decide) (by decide), hstd.z])
    (by rw [hr2 R4W (by decide) (by decide), hwork]) (by rw [hr2 R4_W (by decide) (by decide), hw])) ?_
  intro s3 ⟨hm3, ha3, hr3⟩
  refine Runs.seq (hstep R4_B 6 s3 (by decide) (by decide)
    (by rw [hr3 RZ (by decide) (by decide), hr2 RZ (by decide) (by decide), hstd.z])
    (by rw [hr3 R4W (by decide) (by decide), hr2 R4W (by decide) (by decide), hwork])
    (by rw [hr3 R4_W (by decide) (by decide), hr2 R4_W (by decide) (by decide), hw])) ?_
  intro s4 ⟨hm4, hb4, hr4⟩
  refine Runs.seq (hstep R4H 7 s4 (by decide) (by decide)
    (by rw [hr4 RZ (by decide) (by decide), hr3 RZ (by decide) (by decide), hr2 RZ (by decide) (by decide), hstd.z])
    (by rw [hr4 R4W (by decide) (by decide), hr3 R4W (by decide) (by decide), hr2 R4W (by decide) (by decide), hwork])
    (by rw [hr4 R4_W (by decide) (by decide), hr3 R4_W (by decide) (by decide), hr2 R4_W (by decide) (by decide), hw])) ?_
  intro s5 ⟨hm5, hhip5, hr5⟩
  refine Runs.weaken (hstep R4_HIQ 8 s5 (by decide) (by decide)
    (by rw [hr5 RZ (by decide) (by decide), hr4 RZ (by decide) (by decide), hr3 RZ (by decide) (by decide), hr2 RZ (by decide) (by decide), hstd.z])
    (by rw [hr5 R4W (by decide) (by decide), hr4 R4W (by decide) (by decide), hr3 R4W (by decide) (by decide), hr2 R4W (by decide) (by decide), hwork])
    (by rw [hr5 R4_W (by decide) (by decide), hr4 R4_W (by decide) (by decide), hr3 R4_W (by decide) (by decide), hr2 R4_W (by decide) (by decide), hw])) (le_refl _) ?_
  intro s6 ⟨hm6, hhiq6, hr6⟩
  exact ⟨by rw [hm6, hm5, hm4, hm3, hm2],
    fun r h h1 h2 h3 h4 h5 => by rw [hr6 r (by omega) h5, hr5 r (by omega) h4, hr4 r (by omega) h3, hr3 r (by omega) h2, hr2 r (by omega) h1],
    by rw [hr6 R43 (by decide) (by decide), hr5 R43 (by decide) (by decide), hr4 R43 (by decide) (by decide), hr3 R43 (by decide) (by decide), hp3],
    by rw [hr6 R4_A (by decide) (by decide), hr5 R4_A (by decide) (by decide), hr4 R4_A (by decide) (by decide), ha3],
    by rw [hr6 R4_B (by decide) (by decide), hr5 R4_B (by decide) (by decide), hb4],
    by rw [hr6 R4H (by decide) (by decide), hhip5], hhiq6⟩
set_option maxHeartbeats 800000 in
lemma eval_toomPh5RunStmt {M B sp m outPtr workPtr a0 a1 a2 b0 b1 b2 : ℕ} {st : State}
    (hB : 32 ≤ B) (hm_pos : 1 ≤ m) (hsp : 1 ≤ sp) (hstd : SR B st)
    (hsp_r : st.reg R4_SP = sp) (ho : st.reg R4O = outPtr) (hm : st.reg R4_M = m)
    (hw : st.reg R4_W = 2 * m + 2)
    (hp0 : st.reg R40 = workPtr) (hp1 : st.reg R41 = workPtr + (2 * m + 2))
    (hp2 : st.reg R42 = workPtr + 2 * (2 * m + 2)) (hp3 : st.reg R43 = workPtr + 3 * (2 * m + 2))
    (hp4 : st.reg R4_P4 = workPtr + 4 * (2 * m + 2))
    (ha : st.reg R4_A = workPtr + 5 * (2 * m + 2)) (hb : st.reg R4_B = workPtr + 6 * (2 * m + 2))
    (hhip : st.reg R4H = workPtr + 7 * (2 * m + 2)) (hhiq : st.reg R4_HIQ = workPtr + 8 * (2 * m + 2))
    (hdisj : outPtr + 6 * m ≤ workPtr ∨ workPtr + 9 * (2 * m + 2) ≤ outPtr)
    (ha0 : a0 < B ^ m) (ha1 : a1 < B ^ m) (ha2 : a2 < B ^ m)
    (hb0 : b0 < B ^ m) (hb1 : b1 < B ^ m) (hb2 : b2 < B ^ m)
    (hv0 : VL B st.mem workPtr (2 * m + 2))
    (hv1 : VL B st.mem (workPtr + (2 * m + 2)) (2 * m + 2))
    (hv2 : VL B st.mem (workPtr + 2 * (2 * m + 2)) (2 * m + 2))
    (hv3 : VL B st.mem (workPtr + 3 * (2 * m + 2)) (2 * m + 2))
    (hv4 : VL B st.mem (workPtr + 4 * (2 * m + 2)) (2 * m + 2))
    (hval_r0 : oL B st.mem workPtr (2 * m + 2) = a0 * b0)
    (hr0_2m : oL B st.mem workPtr (2 * m) = a0 * b0)
    (hval_r1 : oL B st.mem (workPtr + (2 * m + 2)) (2 * m + 2) = (a0 + a1 + a2) * (b0 + b1 + b2))
    (hval_r2 : oL B st.mem (workPtr + 2 * (2 * m + 2)) (2 * m + 2) = (a0 + 2 * a1 + 4 * a2) * (b0 + 2 * b1 + 4 * b2))
    (hval_r3 : oL B st.mem (workPtr + 3 * (2 * m + 2)) (2 * m + 2) = (a0 + 3 * a1 + 9 * a2) * (b0 + 3 * b1 + 9 * b2))
    (hval_r4 : oL B st.mem (workPtr + 4 * (2 * m + 2)) (2 * m + 2) = a2 * b2)
    (hr4_2m : oL B st.mem (workPtr + 4 * (2 * m + 2)) (2 * m) = a2 * b2)
    (hM : 100 * B + 200 < M) (haddrM : max (max sp (outPtr + 6 * m)) (workPtr + 9 * (2 * m + 2)) + 10 < M) :
    Runs M toomPh5RunStmt st (2300 * m + 1900) fun st' =>
      RE 65 st st' ∧ st'.reg R4_SP = sp - 1 ∧
      (∀ a, (a < outPtr ∨ outPtr + 6 * m ≤ a) → (a < workPtr ∨ workPtr + 9 * (2 * m + 2) ≤ a) → st'.mem a = st.mem a) ∧
      VL B st'.mem outPtr (6 * m) ∧
      oL B st'.mem outPtr (6 * m) =
        (a0 + a1 * B ^ m + a2 * B ^ (2 * m)) * (b0 + b1 * B ^ m + b2 * B ^ (2 * m)) := by
  set W := 2 * m + 2
  unfold toomPh5RunStmt; dsimp only [stmts]
  refine Runs.weaken (T := (420 * W + 150) + ((280 * W + 80) + ((900 * m + 240) + 4))) ?_ (by omega) (fun _ h => h)
  refine Runs.seq (eval_toomInterpT123Stmt hB hstd hw hp0 hp1 hp2 hp3 hp4 ha
    hv0 hv1 hv2 hv3 hv4 hval_r0 hval_r1 hval_r2 hval_r3 hval_r4 (by omega) (by omega)) ?_
  intro s3 ⟨hr3, hm3, hv1_3, hv2_3, hv3_3, ht1_3, ht2_3, ht3_3⟩
  refine Runs.seq (eval_toomInterpC123Stmt hB (hr3.std (by decide) hstd) (by rw [hr3 R4_W (by decide), hw])
    (by rw [hr3 R41 (by decide), hp1]) (by rw [hr3 R42 (by decide), hp2]) (by rw [hr3 R43 (by decide), hp3])
    (by rw [hr3 R4_A (by decide), ha]) (by rw [hr3 R4_B (by decide), hb])
    (by rw [hr3 R4H (by decide), hhip]) (by rw [hr3 R4_HIQ (by decide), hhiq])
    hv1_3 hv2_3 hv3_3 ht1_3 ht2_3 ht3_3 (by omega) (by omega)) ?_
  intro s4 ⟨hr4, hm4, hv1_4, hva_4, hvhip_4, hc1_4, hc2_4, hc3_4⟩
  have hr24 := hr3.trans hr4
  have hm04 : ∀ a, a < workPtr + W ∨ (workPtr + 4 * W ≤ a ∧ a < workPtr + 5 * W) ∨ workPtr + 9 * W ≤ a → s4.mem a = st.mem a := by
    intro a ha'
    rcases ha' with h | ⟨h1, h2⟩ | h
    · rw [hm4 a (Or.inl h), hm3 a (Or.inl h)]
    · rw [hm4 a (Or.inr (Or.inl ⟨by omega, h2⟩)), hm3 a (Or.inr (Or.inl ⟨h1, h2⟩))]
    · rw [hm4 a (Or.inr (Or.inr h)), hm3 a (Or.inr (Or.inr (by omega)))]
  have hm04_0 : ∀ i < 2 * m, s4.mem (workPtr + i) = st.mem (workPtr + i) :=
    fun i hi => hm04 (workPtr + i) (Or.inl (by omega))
  have hm04_4 : ∀ i < 2 * m, s4.mem (workPtr + 4 * W + i) = st.mem (workPtr + 4 * W + i) :=
    fun i hi => hm04 (workPtr + 4 * W + i) (Or.inr (Or.inl ⟨by omega, by omega⟩))
  refine Runs.seq (eval_toomRecombineStmt hB hm_pos (hr24.std (by decide) hstd)
    (by rw [hr24 R4_M (by decide), hm]) (by rw [hr24 R4O (by decide), ho])
    (by rw [hr24 R40 (by decide), hp0]) (by rw [hr24 R41 (by decide), hp1])
    (by rw [hr24 R4_P4 (by decide), hp4]) (by rw [hr24 R4_A (by decide), ha]) (by rw [hr24 R4H (by decide), hhip])
    hdisj ha0 ha1 ha2 hb0 hb1 hb2
    (fun i hi => by rw [hm04_0 i hi]; exact hv0 i (by omega)) hv1_4
    (fun i hi => by rw [hm04_4 i hi]; exact hv4 i (by omega)) hva_4 hvhip_4
    ((oLC hm04_0).trans hr0_2m) hc1_4 hc2_4 hc3_4
    ((oLC hm04_4).trans hr4_2m) (by omega) (by omega)) ?_
  intro s5 ⟨hr5, hm5, hvd5, hval5⟩
  have hr05 : RE 66 st s5 := (RE.mono (by decide) hr24).trans hr5
  refine Runs.weaken (rhS (dst := R4_SP) (e := eS (eR R4_SP) (eC 1)) (v := sp - 1) (by decide) (by simp)
    (by rw [hr05 RZ (by decide), hstd.z]) (by simp [hr05 R4_SP (by decide), hsp_r]; repeat' apply And.intro <;> omega)
    (by simp [hr05 R4_SP (by decide), hsp_r]) (by omega)) (le_refl _) ?_
  intro s6 ⟨hm6, hsp6, hr6⟩
  exact ⟨fun r h => by rw [hr6 r (by omega) (by dsimp only [R4_SP]; omega), hr05 r (by omega)], hsp6,
    fun a h1' h2' => by
      have ha4 : a < workPtr + W ∨ (workPtr + 2 * W ≤ a ∧ a < workPtr + 5 * W) ∨ workPtr + 9 * W ≤ a :=
        h2'.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (Or.inr h))
      have ha3 : a < workPtr + W ∨ (workPtr + 4 * W ≤ a ∧ a < workPtr + 5 * W) ∨ workPtr + 6 * W ≤ a :=
        h2'.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (Or.inr (by omega)))
      rw [hm6, hm5 a h1', hm4 a ha4, hm3 a ha3],
    by rw [hm6]; exact hvd5, by rw [hm6]; exact hval5⟩
lemma eval_toomPh5Stmt {M B sp m outPtr workPtr a0 a1 a2 b0 b1 b2 : ℕ} {st : State}
    (hB : 32 ≤ B) (hm_pos : 1 ≤ m) (hsp : 1 ≤ sp) (hstd : SR B st)
    (hsp_r : st.reg R4_SP = sp) (ho : st.reg R4O = outPtr) (hm : st.reg R4_M = m)
    (hw : st.reg R4_W = 2 * m + 2) (hwork : st.reg R4W = workPtr)
    (hdisj : outPtr + 6 * m ≤ workPtr ∨ workPtr + 9 * (2 * m + 2) ≤ outPtr)
    (ha0 : a0 < B ^ m) (ha1 : a1 < B ^ m) (ha2 : a2 < B ^ m)
    (hb0 : b0 < B ^ m) (hb1 : b1 < B ^ m) (hb2 : b2 < B ^ m)
    (hv0 : VL B st.mem workPtr (2 * m + 2))
    (hv1 : VL B st.mem (workPtr + (2 * m + 2)) (2 * m + 2))
    (hv2 : VL B st.mem (workPtr + 2 * (2 * m + 2)) (2 * m + 2))
    (hv3 : VL B st.mem (workPtr + 3 * (2 * m + 2)) (2 * m + 2))
    (hv4 : VL B st.mem (workPtr + 4 * (2 * m + 2)) (2 * m))
    (hval_r0 : oL B st.mem workPtr (2 * m + 2) = a0 * b0)
    (hr0_2m : oL B st.mem workPtr (2 * m) = a0 * b0)
    (hval_r1 : oL B st.mem (workPtr + (2 * m + 2)) (2 * m + 2) = (a0 + a1 + a2) * (b0 + b1 + b2))
    (hval_r2 : oL B st.mem (workPtr + 2 * (2 * m + 2)) (2 * m + 2) = (a0 + 2 * a1 + 4 * a2) * (b0 + 2 * b1 + 4 * b2))
    (hval_r3 : oL B st.mem (workPtr + 3 * (2 * m + 2)) (2 * m + 2) = (a0 + 3 * a1 + 9 * a2) * (b0 + 3 * b1 + 9 * b2))
    (hval_r4 : oL B st.mem (workPtr + 4 * (2 * m + 2)) (2 * m) = a2 * b2)
    (hM : 100 * B + 200 < M) (haddrM : max (max sp (outPtr + 6 * m)) (workPtr + 9 * (2 * m + 2)) + 10 < M) :
    Runs M toomPh5Stmt st (2300 * m + 2000) fun st' =>
      RE 65 st st' ∧ st'.reg R4_SP = sp - 1 ∧
      (∀ a, (a < outPtr ∨ outPtr + 6 * m ≤ a) → (a < workPtr ∨ workPtr + 9 * (2 * m + 2) ≤ a) → st'.mem a = st.mem a) ∧
      VL B st'.mem outPtr (6 * m) ∧
      oL B st'.mem outPtr (6 * m) =
        (a0 + a1 * B ^ m + a2 * B ^ (2 * m)) * (b0 + b1 * B ^ m + b2 * B ^ (2 * m)) := by
  set W := 2 * m + 2
  unfold toomPh5Stmt; dsimp only [stmts]
  refine Runs.weaken (T := 42 + (35 + (2300 * m + 1900))) ?_ (by omega) (fun _ h => h)
  refine Runs.seq (eval_toomPh5SetupAStmt hB hstd hm hw hwork hv4 hval_r4 (by omega)) ?_
  intro s1 ⟨h1, hm1, hp0, hp1, hp2, hp4, hv4_1, hr4_1⟩
  refine Runs.seq (eval_toomPh5SetupBStmt (h1.std (by decide) hstd) (by rw [h1 R4_W (by decide), hw])
    (by rw [h1 R4W (by decide), hwork]) (by omega)) ?_
  intro s2 ⟨hm2, h12, hp3_2, ha2', hb2', hhip2, hhiq2⟩
  have h02 : RE 66 st s2 := fun r h => by
    rw [h12 r (by omega) (by dsimp only [R43]; omega) (by dsimp only [R4_A]; omega) (by dsimp only [R4_B]; omega)
      (by dsimp only [R4H]; omega) (by dsimp only [R4_HIQ]; omega), h1 r (by omega)]
  have hm02 : ME (workPtr + 4 * W + 2 * m) (workPtr + 5 * W) st s2 := fun a ha => by rw [hm2, hm1 a ha]
  refine Runs.weaken (eval_toomPh5RunStmt hB hm_pos hsp (h02.std (by decide) hstd)
    (by rw [h02 R4_SP (by decide), hsp_r])
    (by rw [h12 R4O (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1 R4O (by decide), ho])
    (by rw [h12 R4_M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1 R4_M (by decide), hm])
    (by rw [h12 R4_W (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1 R4_W (by decide), hw])
    (by rw [h12 R40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hp0])
    (by rw [h12 R41 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hp1])
    (by rw [h12 R42 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hp2])
    hp3_2
    (by rw [h12 R4_P4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hp4])
    ha2' hb2' hhip2 hhiq2 hdisj ha0 ha1 ha2 hb0 hb1 hb2
    (hm02.valid hv0 (by omega)) (hm02.valid hv1 (by omega)) (hm02.valid hv2 (by omega)) (hm02.valid hv3 (by omega))
    (by rw [hm2]; exact hv4_1)
    ((hm02.val (by omega)).trans hval_r0) ((hm02.val (by omega)).trans hr0_2m)
    ((hm02.val (by omega)).trans hval_r1) ((hm02.val (by omega)).trans hval_r2) ((hm02.val (by omega)).trans hval_r3)
    (by rw [hm2]; exact hr4_1) ((hm02.val (by omega)).trans hval_r4) hM haddrM) (le_refl _) ?_
  intro s3 ⟨hr3, hsp3, hm3, hvd3, hval3⟩
  exact ⟨(RE.mono (by decide) h02).trans hr3, hsp3,
    fun a h1' h2' => by rw [hm3 a h1' h2', hm02 a (by omega)], hvd3, hval3⟩
lemma eval_toomRecStep {M B sbase sp aPtr bPtr outPtr m workPtr ph Tph : ℕ} {s : State} {P : State → Prop}
    (hsp : 1 ≤ sp) (hm_pos : 1 ≤ m) (hph : ph ≤ 5) (hstd : SR B s)
    (hsb : s.reg RTB = sbase) (hsp_r : s.reg R4_SP = sp)
    (hfr : HTF s.mem sbase sp aPtr bPtr outPtr (3 * m) workPtr ph)
    (haddrM : max (max (aPtr + 3 * m) (bPtr + 3 * m))
      (max (max (sbase + sp * 8) (outPtr + 6 * m)) (workPtr + 9 * (2 * m + 2))) + 10 < M)
    (hbr : ∀ s' : State, s'.mem = s.mem → RE 66 s s' →
      s'.reg R4_A = aPtr → s'.reg R4_B = bPtr → s'.reg R4O = outPtr →
      s'.reg R4_L = 3 * m → s'.reg R4W = workPtr → s'.reg R4_PHASE = ph →
      s'.reg R4_M = m → s'.reg R4_W = 2 * m + 2 →
      Runs M (if ph = 0 then toomPh0Stmt else if ph = 1 then toomPh1Stmt
        else if ph = 2 then .seq (tLFS 1) (tEPS 2 3 2)
        else if ph = 3 then .seq (tLFS 2) (tEPS 3 4 3)
        else if ph = 4 then toomPh4Stmt else toomPh5Stmt) s' Tph P) :
    Runs M toomLoopBody s (Tph + 85) P := by
  set W := 2 * m + 2
  unfold toomLoopBody
  refine Runs.weaken (T := 40 + (1 + 1 + (4 + (6 + (Tph + 24))) + 2)) ?_ (by omega) (fun _ h => h)
  refine Runs.seq (eval_toomLoadFrameStmt (phase := ph) hsp hstd hsb hsp_r hfr (by omega) ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩) ?_
  intro s1 ⟨hm1, hr1, ha1, hb1, ho1, hl1, hw1, hph1⟩
  have hstd1 := hr1.std (by decide) hstd
  refine rhIF (l := eR R4_L) (r := eC 2) (by simp) (by simp) hstd1.z (by simp [hl1]; omega) (by simp; omega) (by simp [hl1]; omega) ?_
  intro s2 hm2 hr2
  have h02 := hr1.trans (RE.mono (by decide) hr2)
  have hstd2 := h02.std (by decide) hstd
  unfold toomRecDispatchStmt; dsimp only [stmts]
  refine Runs.seq (rhS (dst := R4_M) (e := eD (eR R4_L) (eC 3)) (v := m) (by decide) (by simp) hstd2.z
    (by simp [hr2 R4_L (by decide), hl1]; repeat' apply And.intro <;> omega)
    (by simp [hr2 R4_L (by decide), hl1, Nat.mul_div_cancel_left m (by decide : 0 < 3)]) (by omega)) ?_
  intro s3 ⟨hm3, hm3_r, hr3⟩
  have h03 : RE 66 s s3 := fun r h => by rw [hr3 r (by omega) (by dsimp only [R4_M]; omega), h02 r h]
  have hstd3 := h03.std (by decide) hstd
  refine Runs.seq (rhS (dst := R4_W) (e := eA (eM (eC 2) (eR R4_M)) (eC 2)) (v := W) (by decide) (by simp) hstd3.z
    (by simp [hm3_r]; repeat' apply And.intro <;> omega) (by simp [hm3_r, W]) (by omega)) ?_
  intro s4 ⟨hm4, hw4_r, hr4⟩
  have h04 : RE 66 s s4 := fun r h => by rw [hr4 r (by omega) (by dsimp only [R4_W]; omega), h03 r h]
  have hstd4 := h04.std (by decide) hstd
  have hm04 : s4.mem = s.mem := by rw [hm4, hm3, hm2, hm1]
  have hph4 : s4.reg R4_PHASE = ph := by rw [hr4 R4_PHASE (by decide) (by decide), hr3 R4_PHASE (by decide) (by decide), hr2 R4_PHASE (by decide), hph1]
  have hcall : ∀ s' : State, s'.mem = s4.mem → RE 100 s4 s' →
      Runs M (if ph = 0 then toomPh0Stmt else if ph = 1 then toomPh1Stmt
        else if ph = 2 then .seq (tLFS 1) (tEPS 2 3 2)
        else if ph = 3 then .seq (tLFS 2) (tEPS 3 4 3)
        else if ph = 4 then toomPh4Stmt else toomPh5Stmt) s' Tph P := fun s' hms' hrs' =>
    hbr s' (hms'.trans hm04) (h04.trans (RE.mono (by decide) hrs'))
      (by rw [hrs' R4_A (by decide), hr4 R4_A (by decide) (by decide), hr3 R4_A (by decide) (by decide), hr2 R4_A (by decide), ha1])
      (by rw [hrs' R4_B (by decide), hr4 R4_B (by decide) (by decide), hr3 R4_B (by decide) (by decide), hr2 R4_B (by decide), hb1])
      (by rw [hrs' R4O (by decide), hr4 R4O (by decide) (by decide), hr3 R4O (by decide) (by decide), hr2 R4O (by decide), ho1])
      (by rw [hrs' R4_L (by decide), hr4 R4_L (by decide) (by decide), hr3 R4_L (by decide) (by decide), hr2 R4_L (by decide), hl1])
      (by rw [hrs' R4W (by decide), hr4 R4W (by decide) (by decide), hr3 R4W (by decide) (by decide), hr2 R4W (by decide), hw1])
      (by rw [hrs' R4_PHASE (by decide), hph4]) (by rw [hrs' R4_M (by decide), hr4 R4_M (by decide) (by decide), hm3_r])
      (by rw [hrs' R4_W (by decide), hw4_r])
  have hbranch : ∀ (k : ℕ) (thn els : Stmt) (s0 : State) (T0 : ℕ), s0.mem = s4.mem → RE 100 s4 s0 → k < M →
      (ph < k → ∀ s', s'.mem = s4.mem → RE 100 s4 s' → Runs M thn s' T0 P) →
      (k ≤ ph → ∀ s', s'.mem = s4.mem → RE 100 s4 s' → Runs M els s' T0 P) →
      Runs M (hIfLT (eR R4_PHASE) (eC k) thn els) s0 (T0 + 4) P := by
    intro k thn els s0 T0 hm0 hr0 hkM ht he
    have hz0 : s0.reg RZ = 0 := by rw [hr0 RZ (by decide), hstd4.z]
    have hp0 : s0.reg R4_PHASE = ph := by rw [hr0 R4_PHASE (by decide), hph4]
    by_cases hlt : ph < k
    · exact Runs.weaken (rhIT (l := eR R4_PHASE) (r := eC k) (by simp) (by simp) hz0
        (by simp [hp0]; omega) (by simp; omega) (by simp [hp0]; exact hlt)
        (fun s' hm' hr' => ht hlt s' (hm'.trans hm0) (hr0.trans hr'))) (by simp; omega) (fun _ h => h)
    · exact Runs.weaken (rhIF (l := eR R4_PHASE) (r := eC k) (by simp) (by simp) hz0
        (by simp [hp0]; omega) (by simp; omega) (by simp [hp0]; omega)
        (fun s' hm' hr' => he (by omega) s' (hm'.trans hm0) (hr0.trans hr'))) (by simp; omega) (fun _ h => h)
  refine Runs.weaken (hbranch 1 _ _ s4 (Tph + 20) rfl (fun _ _ => rfl) (by omega)
    (fun h0 s' hm' hr' => Runs.weaken (by simpa [show ph = 0 by omega] using hcall s' hm' hr') (by omega) (fun _ h => h))
    (fun h1 s' hm' hr' => Runs.weaken (hbranch 2 _ _ s' (Tph + 16) hm' hr' (by omega)
      (fun h1' s' hm' hr' => Runs.weaken (by simpa [show ph = 1 by omega] using hcall s' hm' hr') (by omega) (fun _ h => h))
      (fun h2 s' hm' hr' => Runs.weaken (hbranch 3 _ _ s' (Tph + 12) hm' hr' (by omega)
        (fun h2' s' hm' hr' => Runs.weaken (by simpa [show ph = 2 by omega] using hcall s' hm' hr') (by omega) (fun _ h => h))
        (fun h3 s' hm' hr' => Runs.weaken (hbranch 4 _ _ s' (Tph + 8) hm' hr' (by omega)
          (fun h3' s' hm' hr' => Runs.weaken (by simpa [show ph = 3 by omega] using hcall s' hm' hr') (by omega) (fun _ h => h))
          (fun h4 s' hm' hr' => Runs.weaken (hbranch 5 _ _ s' Tph hm' hr' (by omega)
            (fun h4' s' hm' hr' => by simpa [show ph = 4 by omega] using hcall s' hm' hr')
            (fun h5 s' hm' hr' => by simpa [show ph = 5 by omega] using hcall s' hm' hr')) (by omega) (fun _ h => h)))
          (by omega) (fun _ h => h))) (by omega) (fun _ h => h))) (by omega) (fun _ h => h))) (by omega) (fun _ h => h)
set_option maxHeartbeats 2000000 in
lemma eval_toomLoop_cps (k : ℕ) :
    ∀ {M B sbase sp aPtr bPtr outPtr workPtr Tcont : ℕ} {st : State} {Q : State → Prop},
      32 ≤ B → 1 ≤ sp → SR B st → st.reg RTB = sbase → st.reg R4_SP = sp →
      HTF st.mem sbase sp aPtr bPtr outPtr (3 ^ k) workPtr 0 →
      (sbase + (sp + k) * 8 ≤ outPtr ∨ outPtr + 2 * 3 ^ k ≤ sbase + (sp - 1) * 8) →
      (sbase + (sp + k) * 8 ≤ workPtr ∨ workPtr + tW k ≤ sbase + (sp - 1) * 8) →
      (sbase + (sp + k) * 8 ≤ aPtr ∨ aPtr + 3 ^ k ≤ sbase + (sp - 1) * 8) →
      (sbase + (sp + k) * 8 ≤ bPtr ∨ bPtr + 3 ^ k ≤ sbase + (sp - 1) * 8) →
      (workPtr + tW k ≤ outPtr ∨ outPtr + 2 * 3 ^ k ≤ workPtr) →
      (workPtr + tW k ≤ aPtr ∨ aPtr + 3 ^ k ≤ workPtr) →
      (workPtr + tW k ≤ bPtr ∨ bPtr + 3 ^ k ≤ workPtr) →
      (outPtr + 2 * 3 ^ k ≤ aPtr ∨ aPtr + 3 ^ k ≤ outPtr) →
      (outPtr + 2 * 3 ^ k ≤ bPtr ∨ bPtr + 3 ^ k ≤ outPtr) →
      VL B st.mem aPtr (3 ^ k) → VL B st.mem bPtr (3 ^ k) →
      B * B + 100 * B + 200 < M →
      max (max (aPtr + 3 ^ k) (bPtr + 3 ^ k))
        (max (max (sbase + (sp + k) * 8) (outPtr + 2 * 3 ^ k)) (workPtr + tW k)) + 10 < M →
      (∀ st1 : State,
        (RE 65 st st1 ∧ st1.reg R4_SP = sp - 1 ∧
         (∀ a, (a < sbase + (sp - 1) * 8 ∨ sbase + (sp + k) * 8 ≤ a) →
           (a < outPtr ∨ outPtr + 2 * 3 ^ k ≤ a) → (a < workPtr ∨ workPtr + tW k ≤ a) →
           st1.mem a = st.mem a) ∧
         VL B st1.mem outPtr (2 * 3 ^ k) ∧
         oL B st1.mem outPtr (2 * 3 ^ k) = oL B st.mem aPtr (3 ^ k) * oL B st.mem bPtr (3 ^ k)) →
        Runs M tLS st1 Tcont Q) →
      Runs M tLS st (tS k + Tcont) Q := by
  induction k with
  | zero =>
      intro M B sbase sp aPtr bPtr outPtr workPtr Tcont st Q hB hsp hstd hsb hsp_r hfr
        _ _ _ _ _ _ _ _ _ hva hvb hM haddrM hcont
      simp only [pow_zero, toomWork_zero, Nat.add_zero] at *
      have hsp_lt : st.reg RZ < st.reg R4_SP := by rw [hstd.z, hsp_r]; omega
      refine Runs.weaken (T := (40 + (1 + 1 + 22 + 2)) + 2 + Tcont) ?_ (by have := toomSteps_zero; omega) (fun _ h => h)
      refine runs_whileLT_step hsp_lt ?_ hcont
      unfold toomLoopBody
      refine Runs.seq (eval_toomLoadFrameStmt (phase := 0) hsp hstd hsb hsp_r hfr (by omega) ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩) ?_
      intro s1 ⟨hm1, hr1, ha1, hb1, ho1, hl1, _, _⟩
      have hstd1 := hr1.std (by decide) hstd
      refine rhIT (M := M) (T := 22) (l := eR R4_L) (r := eC 2) (by simp) (by simp) hstd1.z (by simp [hl1]; omega) (by simp; omega) (by simp [hl1]) ?_
      intro s2 hm2 hr2
      have hr02 : RE 66 st s2 := hr1.trans (RE.mono (by decide) hr2)
      refine Runs.weaken (eval_toomBaseStmt (by omega) hsp (hr02.std (by decide) hstd)
        (by rw [hr02 R4_SP (by decide), hsp_r]) (by rw [hr2 R4_A (by decide), ha1])
        (by rw [hr2 R4_B (by decide), hb1]) (by rw [hr2 R4O (by decide), ho1])
        (by rw [hm2, hm1]; simpa using hva 0 (by decide)) (by rw [hm2, hm1]; simpa using hvb 0 (by decide))
        (by omega) (by omega)) (le_refl _) ?_
      intro s3 ⟨hr3, hsp3, hm3, hvd3, hval3⟩
      refine ⟨(RE.mono (by decide) hr02).trans hr3, hsp3, fun a _ h2 _ => by rw [hm3 a (by omega), hm2, hm1], hvd3, ?_⟩
      rw [mul_one, hval3, hm2, hm1, ofLimbs_one, ofLimbs_one]
  | succ k ih =>
      intro M B sbase sp aPtr bPtr outPtr workPtr Tcont st Q hB hsp hstd hsb hsp_r hfr
        hdSO hdSW hdSA hdSB hdWO hdWA hdWB hdOA hdOB hva hvb hM haddrM hcont
      set m := 3 ^ k; set W := 2 * m + 2
      have hm_pos : 1 ≤ m := Nat.one_le_pow k 3 (by decide)
      have h3m : 3 ^ (k + 1) = 3 * m := pow_succ' 3 k
      have htw : tW (k + 1) = 9 * W + tW k := toomWork_succ k
      rw [h3m] at hfr hdSO hdSA hdSB hdWO hdWA hdWB hdOA hdOB hva hvb haddrM hcont
      rw [htw] at hdSW hdWO hdWA hdWB haddrM hcont
      have hM_a : aPtr + 3 * m + 10 < M := by omega
      have hM_b : bPtr + 3 * m + 10 < M := by omega
      have hM_s : sbase + (sp + (k + 1)) * 8 + 10 < M := by omega
      have hM_o : outPtr + 2 * (3 * m) + 10 < M := by omega
      have hM_w : workPtr + (9 * W + tW k) + 10 < M := by omega
      have hSW_sub : ∀ x y, workPtr ≤ x → x + y ≤ workPtr + (9 * W + tW k) →
          sbase + (sp + 1 + k) * 8 ≤ x ∨ x + y ≤ sbase + sp * 8 :=
        fun x y h1 h2 => hdSW.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
      have hSW_ph1 : True → sbase + (sp + 1) * 8 ≤ workPtr ∨ workPtr + 9 * W ≤ sbase + (sp - 1) * 8 :=
        fun _ => hdSW.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
      have hSW_stk : ∀ x y i, workPtr ≤ x → x + y ≤ workPtr + (9 * W + tW k) → i < 8 →
          sbase + (sp - 1) * 8 + i < x ∨ x + y ≤ sbase + (sp - 1) * 8 + i :=
        fun x y i h1 h2 hi => hdSW.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
      have hSW_pt : ∀ p, workPtr ≤ p → p < workPtr + (9 * W + tW k) →
          p < sbase + (sp - 1) * 8 + 5 ∨ sbase + (sp + 1) * 8 ≤ p :=
        fun p h1 h2 => hdSW.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))
      have hSW_pt_k : ∀ p, workPtr ≤ p → p < workPtr + (9 * W + tW k) →
          p < sbase + sp * 8 ∨ sbase + (sp + 1 + k) * 8 ≤ p :=
        fun p h1 h2 => hdSW.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))
      have hSW_pt_full : ∀ p, workPtr ≤ p → p < workPtr + (9 * W + tW k) →
          p < sbase + (sp - 1) * 8 + 5 ∨ sbase + (sp + k + 1) * 8 ≤ p :=
        fun p h1 h2 => hdSW.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))
      have hSA_sub : ∀ off len, off + len ≤ 3 * m →
          sbase + (sp + 1 + k) * 8 ≤ aPtr + off ∨ aPtr + off + len ≤ sbase + sp * 8 :=
        fun off len h1 => hdSA.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
      have hSB_sub : ∀ off len, off + len ≤ 3 * m →
          sbase + (sp + 1 + k) * 8 ≤ bPtr + off ∨ bPtr + off + len ≤ sbase + sp * 8 :=
        fun off len h1 => hdSB.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
      have hSA_lo : ∀ off len, off + len ≤ 3 * m →
          aPtr + off + len ≤ sbase + (sp - 1) * 8 + 5 ∨ sbase + (sp + 1) * 8 ≤ aPtr + off :=
        fun off len h1 => hdSA.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))
      have hSB_lo : ∀ off len, off + len ≤ 3 * m →
          bPtr + off + len ≤ sbase + (sp - 1) * 8 + 5 ∨ sbase + (sp + 1) * 8 ≤ bPtr + off :=
        fun off len h1 => hdSB.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))
      have hSA_pt : ∀ i, i < 3 * m →
          aPtr + i < sbase + (sp - 1) * 8 + 5 ∨ sbase + (sp + k + 1) * 8 ≤ aPtr + i :=
        fun i hi => hdSA.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))
      have hSB_pt : ∀ i, i < 3 * m →
          bPtr + i < sbase + (sp - 1) * 8 + 5 ∨ sbase + (sp + k + 1) * 8 ≤ bPtr + i :=
        fun i hi => hdSB.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))
      have hWA_sub : ∀ x y off len, workPtr ≤ x → x + y ≤ workPtr + (9 * W + tW k) → off + len ≤ 3 * m →
          x + y ≤ aPtr + off ∨ aPtr + off + len ≤ x :=
        fun x y off len h1 h2 h3 => hdWA.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
      have hWB_sub : ∀ x y off len, workPtr ≤ x → x + y ≤ workPtr + (9 * W + tW k) → off + len ≤ 3 * m →
          x + y ≤ bPtr + off ∨ bPtr + off + len ≤ x :=
        fun x y off len h1 h2 h3 => hdWB.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
      have hWA_ph : True → aPtr + 3 * m ≤ workPtr ∨ workPtr + 9 * W ≤ aPtr :=
        fun _ => hdWA.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))
      have hWB_ph : True → bPtr + 3 * m ≤ workPtr ∨ workPtr + 9 * W ≤ bPtr :=
        fun _ => hdWB.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))
      have hWA_pt : ∀ i, i < 3 * m →
          aPtr + i < workPtr ∨ workPtr + 9 * W + tW k ≤ aPtr + i :=
        fun i hi => hdWA.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))
      have hWB_pt : ∀ i, i < 3 * m →
          bPtr + i < workPtr ∨ workPtr + 9 * W + tW k ≤ bPtr + i :=
        fun i hi => hdWB.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))
      have hWA_sub_pt : ∀ x y i, workPtr ≤ x → x + y ≤ workPtr + (9 * W + tW k) → i < 3 * m →
          aPtr + i < x ∨ x + y ≤ aPtr + i :=
        fun x y i h1 h2 hi => hdWA.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))
      have hWB_sub_pt : ∀ x y i, workPtr ≤ x → x + y ≤ workPtr + (9 * W + tW k) → i < 3 * m →
          bPtr + i < x ∨ x + y ≤ bPtr + i :=
        fun x y i h1 h2 hi => hdWB.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))
      have hWO_ph : True → outPtr + 6 * m ≤ workPtr ∨ workPtr + 9 * W ≤ outPtr :=
        fun _ => hdWO.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))
      clear hdSO hdSW hdSA hdSB hdWO hdWA hdWB hdOA hdOB haddrM
      set a0 := oL B st.mem aPtr m; set a1 := oL B st.mem (aPtr + m) m; set a2 := oL B st.mem (aPtr + 2 * m) m
      set b0 := oL B st.mem bPtr m; set b1 := oL B st.mem (bPtr + m) m; set b2 := oL B st.mem (bPtr + 2 * m) m
      have hva0 : VL B st.mem aPtr m := fun i hi => hva i (by omega)
      have hva1 : VL B st.mem (aPtr + m) m := fun i hi => by rw [Nat.add_assoc]; exact hva (m + i) (by omega)
      have hva2 : VL B st.mem (aPtr + 2 * m) m := fun i hi => by rw [Nat.add_assoc]; exact hva (2 * m + i) (by omega)
      have hvb0 : VL B st.mem bPtr m := fun i hi => hvb i (by omega)
      have hvb1 : VL B st.mem (bPtr + m) m := fun i hi => by rw [Nat.add_assoc]; exact hvb (m + i) (by omega)
      have hvb2 : VL B st.mem (bPtr + 2 * m) m := fun i hi => by rw [Nat.add_assoc]; exact hvb (2 * m + i) (by omega)
      have hA_split : oL B st.mem aPtr (3 * m) = a0 + a1 * B ^ m + a2 * B ^ (2 * m) := by
        rw [show 3 * m = (m + m) + m by omega, ofLimbs_add, ofLimbs_add, show m + m = 2 * m by omega]
      have hB_split : oL B st.mem bPtr (3 * m) = b0 + b1 * B ^ m + b2 * B ^ (2 * m) := by
        rw [show 3 * m = (m + m) + m by omega, ofLimbs_add, ofLimbs_add, show m + m = 2 * m by omega]
      have hrecStep : ∀ {s : State} {ph Tph : ℕ} {P : State → Prop}, SR B s → s.reg RTB = sbase → s.reg R4_SP = sp →
          HTF s.mem sbase sp aPtr bPtr outPtr (3 * m) workPtr ph → ph ≤ 5 →
          (∀ s' : State, s'.mem = s.mem → RE 66 s s' → s'.reg R4_A = aPtr → s'.reg R4_B = bPtr → s'.reg R4O = outPtr →
            s'.reg R4_L = 3 * m → s'.reg R4W = workPtr → s'.reg R4_PHASE = ph → s'.reg R4_M = m → s'.reg R4_W = W →
            Runs M (if ph = 0 then toomPh0Stmt else if ph = 1 then toomPh1Stmt else if ph = 2 then .seq (tLFS 1) (tEPS 2 3 2)
              else if ph = 3 then .seq (tLFS 2) (tEPS 3 4 3) else if ph = 4 then toomPh4Stmt else toomPh5Stmt) s' Tph P) →
          Runs M toomLoopBody s (Tph + 85) P := fun hsstd hssb hssp hsfr hph hbr =>
        eval_toomRecStep hsp hm_pos hph hsstd hssb hssp hsfr (by omega) hbr
      have htotT : (65 + 85) + 2 + (tS k + ((160 * m + 215 + 85) + 2 + (tS k +
          (((90 * m + 190 + (160 * m + 190)) + 85) + 2 + (tS k +
          (((90 * m + 190 + (160 * m + 190)) + 85) + 2 + (tS k +
          (((90 * m + 190 + 75) + 85) + 2 + (tS k +
          ((2300 * m + 2000 + 85) + 2 + Tcont)))))))))) ≤ tS (k + 1) + Tcont := by
        have := toomSteps_succ k; omega
      refine Runs.weaken ?_ htotT (fun _ h => h)
      refine runs_whileLT_step
        (P := fun s0 => RE 65 st s0 ∧ s0.reg R4_SP = sp + 1 ∧
          ME (sbase + (sp - 1) * 8 + 5) (sbase + (sp + 1) * 8) st s0 ∧
          s0.mem (sbase + (sp - 1) * 8 + 5) = 1 ∧
          HTF s0.mem sbase (sp + 1) aPtr bPtr workPtr m (workPtr + 9 * W) 0)
        (by rw [hstd.z, hsp_r]; omega)
        (hrecStep hstd hsb hsp_r hfr (by decide) fun s' hm' hr' ha' hb' _ _ hw' _ hm_r hw_r => by
          have hst0 : (if (0 : ℕ) = 0 then toomPh0Stmt else if (0 : ℕ) = 1 then toomPh1Stmt
              else if (0 : ℕ) = 2 then .seq (tLFS 1) (tEPS 2 3 2)
              else if (0 : ℕ) = 3 then .seq (tLFS 2) (tEPS 3 4 3)
              else if (0 : ℕ) = 4 then toomPh4Stmt else toomPh5Stmt) = toomPh0Stmt := rfl
          rw [hst0]
          refine Runs.weaken (eval_toomPh0Stmt (M := M) hsp (hr'.std (by decide) hstd) (by rw [hr' RTB (by decide), hsb])
            (by rw [hr' R4_SP (by decide), hsp_r]) ha' hb' hm_r hw_r hw' (by omega)) (le_refl _) ?_
          intro s0 ⟨hr0, hsp0, hm0, hf5_0, hfrC0⟩
          exact ⟨(RE.mono (by decide) hr').trans hr0, hsp0, fun a h => by rw [hm0 a h, hm'], hf5_0, hfrC0⟩) ?_
      intro s0 ⟨hr0, hsp0, hm0, hf5_0, hfrC0⟩
      have hstd0 := hr0.std (by decide) hstd
      have hsb0 : s0.reg RTB = sbase := by rw [hr0 RTB (by decide), hsb]
      have hfrP0 : HTF s0.mem sbase sp aPtr bPtr outPtr (3 * m) workPtr 1 :=
        ⟨by rw [hm0 _ (by omega)]; exact hfr.1, by rw [hm0 _ (by omega)]; exact hfr.2.1,
         by rw [hm0 _ (by omega)]; exact hfr.2.2.1, by rw [hm0 _ (by omega)]; exact hfr.2.2.2.1,
         by rw [hm0 _ (by omega)]; exact hfr.2.2.2.2.1, hf5_0⟩
      refine ih hB (by omega) hstd0 hsb0 hsp0 hfrC0
        (hSW_sub workPtr (2 * m) (by omega) (by omega))
        (hSW_sub (workPtr + 9 * W) (tW k) (by omega) (by omega))
        (by simpa using hSA_sub 0 m (by omega))
        (by simpa using hSB_sub 0 m (by omega))
        (Or.inr (by omega))
        (by simpa using hWA_sub (workPtr + 9 * W) (tW k) 0 m (by omega) (by omega) (by omega))
        (by simpa using hWB_sub (workPtr + 9 * W) (tW k) 0 m (by omega) (by omega) (by omega))
        (by simpa using hWA_sub workPtr (2 * m) 0 m (by omega) (by omega) (by omega))
        (by simpa using hWB_sub workPtr (2 * m) 0 m (by omega) (by omega) (by omega))
        (hm0.valid hva0 (by simpa using hSA_lo 0 m (by omega)))
        (hm0.valid hvb0 (by simpa using hSB_lo 0 m (by omega))) hM (by omega) ?_
      intro s1 ⟨hr1, hsp1, hm1, hvr0_1, hval0_1⟩
      have hr01 := hr0.trans hr1; have hstd1 := hr01.std (by decide) hstd
      have hsp1' : s1.reg R4_SP = sp := by omega
      have hkeep01 : ∀ a, (a < sbase + (sp - 1) * 8 + 5 ∨ sbase + (sp + k + 1) * 8 ≤ a) →
          (a < workPtr ∨ workPtr + 9 * W + tW k ≤ a) → s1.mem a = st.mem a := fun a h1' h2' => by
        rw [hm1 a (by omega) (by omega) (by omega), hm0 a (by omega)]
      have hr0_1' : oL B s1.mem workPtr (2 * m) = a0 * b0 := by
        rw [hval0_1, hm0.val (p := aPtr) (by simpa using hSA_lo 0 m (by omega)),
          hm0.val (p := bPtr) (by simpa using hSB_lo 0 m (by omega))]
      have hfrP1 : HTF s1.mem sbase sp aPtr bPtr outPtr (3 * m) workPtr 1 :=
        HTF.of_mem hfrP0 (fun i hi => hm1 _ (Or.inl (by omega))
          (hSW_stk workPtr (2 * m) i (by omega) (by omega) (by omega))
          (hSW_stk (workPtr + 9 * W) (tW k) i (by omega) (by omega) (by omega)))
      refine runs_whileLT_step
        (P := fun s2 => RE 65 s1 s2 ∧ s2.reg R4_SP = sp + 1 ∧
          (∀ a, (a < sbase + (sp - 1) * 8 + 5 ∨ sbase + (sp + 1) * 8 ≤ a) →
            (a < workPtr + 2 * m ∨ workPtr + W ≤ a) →
            (a < workPtr + 5 * W ∨ workPtr + 7 * W ≤ a) → s2.mem a = s1.mem a) ∧
          s2.mem (sbase + (sp - 1) * 8 + 5) = 2 ∧
          s2.mem (sbase + (sp - 1) * 8 + 6) ≤ 12 ∧ s2.mem (sbase + (sp - 1) * 8 + 7) ≤ 12 ∧
          VL B s2.mem workPtr W ∧ oL B s2.mem workPtr W = oL B s1.mem workPtr (2 * m) ∧
          VL B s2.mem (workPtr + 5 * W) m ∧ VL B s2.mem (workPtr + 6 * W) m ∧
          oL B s2.mem (workPtr + 5 * W) m + s2.mem (sbase + (sp - 1) * 8 + 6) * B ^ m =
            oL B s1.mem aPtr m + oL B s1.mem (aPtr + m) m + oL B s1.mem (aPtr + 2 * m) m ∧
          oL B s2.mem (workPtr + 6 * W) m + s2.mem (sbase + (sp - 1) * 8 + 7) * B ^ m =
            oL B s1.mem bPtr m + oL B s1.mem (bPtr + m) m + oL B s1.mem (bPtr + 2 * m) m ∧
          HTF s2.mem sbase (sp + 1) (workPtr + 5 * W) (workPtr + 6 * W) (workPtr + W) m (workPtr + 9 * W) 0)
        (by rw [hstd1.z, hsp1']; omega)
        (hrecStep hstd1 (by rw [hr01 RTB (by decide), hsb]) hsp1' hfrP1 (by decide)
          fun s' hm' hr' ha' hb' _ _ hw' _ hm_r hw_r => by
            have hst1 : (if (1 : ℕ) = 0 then toomPh0Stmt else if (1 : ℕ) = 1 then toomPh1Stmt
                else if (1 : ℕ) = 2 then .seq (tLFS 1) (tEPS 2 3 2)
                else if (1 : ℕ) = 3 then .seq (tLFS 2) (tEPS 3 4 3)
                else if (1 : ℕ) = 4 then toomPh4Stmt else toomPh5Stmt) = toomPh1Stmt := rfl
            rw [hst1]
            refine Runs.weaken (eval_toomPh1Stmt (M := M) hB hsp (hr'.std (by decide) hstd1)
              (by rw [hr' RTB (by decide), hr01 RTB (by decide), hsb])
              (by rw [hr' R4_SP (by decide), hsp1']) ha' hb' hm_r hw_r hw' (hSW_ph1 trivial) (hWA_ph trivial) (hWB_ph trivial)
              (by rw [hm']; exact fun i hi => by rw [hkeep01 _ (hSA_pt i hi) (hWA_pt i hi)]; exact hva i hi)
              (by rw [hm']; exact fun i hi => by rw [hkeep01 _ (hSB_pt i hi) (hWB_pt i hi)]; exact hvb i hi)
              (by rw [hm']; exact hvr0_1) (by omega) (by omega)) (le_refl _) ?_
            intro s2 ⟨hr2, hsp2, hm2, hf5_2, hf6_2, hf7_2, hvr0_2, hval0_2, hvp2, hvq2, hevP2, hevQ2, hfrC1⟩
            rw [hm'] at hval0_2 hevP2 hevQ2
            exact ⟨(RE.mono (by decide) hr').trans hr2, hsp2, fun a h1' h2' h3' => by rw [hm2 a h1' h2' h3', hm'],
              hf5_2, hf6_2, hf7_2, hvr0_2, hval0_2, hvp2, hvq2, hevP2, hevQ2, hfrC1⟩) ?_
      intro s2 ⟨hr2, hsp2, hm2, hf5_2, hf6_2, hf7_2, hvr0_2, hval0_2, hvp2, hvq2, hevP2, hevQ2, hfrC1⟩
      have hr02 := hr01.trans hr2; have hstd2 := hr02.std (by decide) hstd
      have hkeep02 : ∀ a, (a < sbase + (sp - 1) * 8 + 5 ∨ sbase + (sp + k + 1) * 8 ≤ a) →
          (a < workPtr ∨ workPtr + 9 * W + tW k ≤ a) → s2.mem a = st.mem a := fun a h1' h2' => by
        rw [hm2 a (by omega) (by omega) (by omega), hkeep01 a h1' h2']
      have hevP2' : oL B s2.mem (workPtr + 5 * W) m + s2.mem (sbase + (sp - 1) * 8 + 6) * B ^ m = a0 + a1 + a2 := by
        rw [hevP2,
          oLC (base := aPtr) (fun i hi => hkeep01 _ (hSA_pt i (by omega)) (hWA_pt i (by omega))),
          oLC (base := aPtr + m) (fun i hi => Nat.add_assoc aPtr m i ▸ hkeep01 _ (hSA_pt (m + i) (by omega)) (hWA_pt (m + i) (by omega))),
          oLC (base := aPtr + 2 * m) (fun i hi => Nat.add_assoc aPtr (2 * m) i ▸ hkeep01 _ (hSA_pt (2 * m + i) (by omega)) (hWA_pt (2 * m + i) (by omega)))]
      have hevQ2' : oL B s2.mem (workPtr + 6 * W) m + s2.mem (sbase + (sp - 1) * 8 + 7) * B ^ m = b0 + b1 + b2 := by
        rw [hevQ2,
          oLC (base := bPtr) (fun i hi => hkeep01 _ (hSB_pt i (by omega)) (hWB_pt i (by omega))),
          oLC (base := bPtr + m) (fun i hi => Nat.add_assoc bPtr m i ▸ hkeep01 _ (hSB_pt (m + i) (by omega)) (hWB_pt (m + i) (by omega))),
          oLC (base := bPtr + 2 * m) (fun i hi => Nat.add_assoc bPtr (2 * m) i ▸ hkeep01 _ (hSB_pt (2 * m + i) (by omega)) (hWB_pt (2 * m + i) (by omega)))]
      have hfrP2 : HTF s2.mem sbase sp aPtr bPtr outPtr (3 * m) workPtr 2 :=
        ⟨by rw [hm2 _ (Or.inl (by omega)) (hSW_stk (workPtr + 2 * m) (W - 2 * m) 0 (by omega) (by omega) (by decide) |>.imp (fun h => by omega) (fun h => by omega)) (hSW_stk (workPtr + 5 * W) (2 * W) 0 (by omega) (by omega) (by decide) |>.imp (fun h => by omega) (fun h => by omega))]; exact hfrP1.1,
         by rw [hm2 _ (Or.inl (by omega)) (hSW_stk (workPtr + 2 * m) (W - 2 * m) 1 (by omega) (by omega) (by decide) |>.imp (fun h => by omega) (fun h => by omega)) (hSW_stk (workPtr + 5 * W) (2 * W) 1 (by omega) (by omega) (by decide) |>.imp (fun h => by omega) (fun h => by omega))]; exact hfrP1.2.1,
         by rw [hm2 _ (Or.inl (by omega)) (hSW_stk (workPtr + 2 * m) (W - 2 * m) 2 (by omega) (by omega) (by decide) |>.imp (fun h => by omega) (fun h => by omega)) (hSW_stk (workPtr + 5 * W) (2 * W) 2 (by omega) (by omega) (by decide) |>.imp (fun h => by omega) (fun h => by omega))]; exact hfrP1.2.2.1,
         by rw [hm2 _ (Or.inl (by omega)) (hSW_stk (workPtr + 2 * m) (W - 2 * m) 3 (by omega) (by omega) (by decide) |>.imp (fun h => by omega) (fun h => by omega)) (hSW_stk (workPtr + 5 * W) (2 * W) 3 (by omega) (by omega) (by decide) |>.imp (fun h => by omega) (fun h => by omega))]; exact hfrP1.2.2.2.1,
         by rw [hm2 _ (Or.inl (by omega)) (hSW_stk (workPtr + 2 * m) (W - 2 * m) 4 (by omega) (by omega) (by decide) |>.imp (fun h => by omega) (fun h => by omega)) (hSW_stk (workPtr + 5 * W) (2 * W) 4 (by omega) (by omega) (by decide) |>.imp (fun h => by omega) (fun h => by omega))]; exact hfrP1.2.2.2.2.1, hf5_2⟩
      refine ih hB (by omega) hstd2 (by rw [hr02 RTB (by decide), hsb]) hsp2 hfrC1
        (hSW_sub (workPtr + W) (2 * m) (by omega) (by omega))
        (hSW_sub (workPtr + 9 * W) (tW k) (by omega) (by omega))
        (hSW_sub (workPtr + 5 * W) m (by omega) (by omega))
        (hSW_sub (workPtr + 6 * W) m (by omega) (by omega))
        (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        hvp2 hvq2 hM (by omega) ?_
      intro s3 ⟨hr3, hsp3, hm3, hvr1_3, hval1_3⟩
      have hr03 := hr02.trans hr3; have hstd3 := hr03.std (by decide) hstd; have hsp3' : s3.reg R4_SP = sp := by omega
      have hkeep03 : ∀ a, (a < sbase + (sp - 1) * 8 + 5 ∨ sbase + (sp + k + 1) * 8 ≤ a) →
          (a < workPtr ∨ workPtr + 9 * W + tW k ≤ a) → s3.mem a = st.mem a := fun a h1' h2' => by
        rw [hm3 a (by omega) (by omega) (by omega), hkeep02 a h1' h2']
      have hfrP3 : HTF s3.mem sbase sp aPtr bPtr outPtr (3 * m) workPtr 2 :=
        HTF.of_mem hfrP2 (fun i hi => hm3 _ (Or.inl (by omega))
          (hSW_stk (workPtr + W) (2 * m) i (by omega) (by omega) (by omega))
          (hSW_stk (workPtr + 9 * W) (tW k) i (by omega) (by omega) (by omega)))
      have hmidPh : ∀ {sCur : State} {x : ℕ}, (x = 2 ∨ x = 3) →
          RE 65 st sCur → sCur.reg R4_SP = sp →
          HTF sCur.mem sbase sp aPtr bPtr outPtr (3 * m) workPtr x →
          (∀ a, (a < sbase + (sp - 1) * 8 + 5 ∨ sbase + (sp + k + 1) * 8 ≤ a) →
            (a < workPtr ∨ workPtr + 9 * W + tW k ≤ a) → sCur.mem a = st.mem a) →
          sCur.mem (sbase + (sp - 1) * 8 + 6) ≤ 12 → sCur.mem (sbase + (sp - 1) * 8 + 7) ≤ 12 →
          VL B sCur.mem (workPtr + 5 * W) m → VL B sCur.mem (workPtr + 6 * W) m →
          VL B sCur.mem (workPtr + (x - 1) * W) (2 * m) →
          oL B sCur.mem (workPtr + (x - 1) * W) (2 * m) =
            oL B sCur.mem (workPtr + 5 * W) m * oL B sCur.mem (workPtr + 6 * W) m →
          oL B sCur.mem (workPtr + 5 * W) m + sCur.mem (sbase + (sp - 1) * 8 + 6) * B ^ m =
            a0 + (x - 1) * a1 + ((x - 1) * (x - 1)) * a2 →
          oL B sCur.mem (workPtr + 6 * W) m + sCur.mem (sbase + (sp - 1) * 8 + 7) * B ^ m =
            b0 + (x - 1) * b1 + ((x - 1) * (x - 1)) * b2 →
          ∀ {Tnext : ℕ},
          (∀ sNext : State,
            (RE 65 st sNext ∧ sNext.reg R4_SP = sp ∧
             HTF sNext.mem sbase sp aPtr bPtr outPtr (3 * m) workPtr (x + 1) ∧
             (∀ a, (a < sbase + (sp - 1) * 8 + 5 ∨ sbase + (sp + k + 1) * 8 ≤ a) →
               (a < workPtr + (x - 1) * W ∨ workPtr + x * W ≤ a) →
               (a < workPtr + x * W ∨ workPtr + (x + 1) * W ≤ a) →
               (a < workPtr + 5 * W ∨ workPtr + 9 * W + tW k ≤ a) → sNext.mem a = sCur.mem a) ∧
             VL B sNext.mem (workPtr + (x - 1) * W) W ∧
             oL B sNext.mem (workPtr + (x - 1) * W) W =
               (a0 + (x - 1) * a1 + ((x - 1) * (x - 1)) * a2) * (b0 + (x - 1) * b1 + ((x - 1) * (x - 1)) * b2) ∧
             sNext.mem (sbase + (sp - 1) * 8 + 6) ≤ 12 ∧ sNext.mem (sbase + (sp - 1) * 8 + 7) ≤ 12 ∧
             VL B sNext.mem (workPtr + 5 * W) m ∧ VL B sNext.mem (workPtr + 6 * W) m ∧
             VL B sNext.mem (workPtr + x * W) (2 * m) ∧
             oL B sNext.mem (workPtr + x * W) (2 * m) =
               oL B sNext.mem (workPtr + 5 * W) m * oL B sNext.mem (workPtr + 6 * W) m ∧
             oL B sNext.mem (workPtr + 5 * W) m + sNext.mem (sbase + (sp - 1) * 8 + 6) * B ^ m =
               a0 + x * a1 + (x * x) * a2 ∧
             oL B sNext.mem (workPtr + 6 * W) m + sNext.mem (sbase + (sp - 1) * 8 + 7) * B ^ m =
               b0 + x * b1 + (x * x) * b2) →
            Runs M tLS sNext Tnext Q) →
          Runs M tLS sCur (((90 * m + 190 + (160 * m + 190)) + 85) + 2 + (tS k + Tnext)) Q := by
        intro sCur x hx hrC hspC hfrC hkC hf6C hf7C hvpC hvqC hvrC hprC hevPC hevQC Tnext hnxt
        have hstdC := hrC.std (by decide) hstd
        refine runs_whileLT_step
          (P := fun sp1 => RE 65 sCur sp1 ∧ sp1.reg R4_SP = sp + 1 ∧
            (∀ a, (a < sbase + (sp - 1) * 8 + 5 ∨ sbase + (sp + 1) * 8 ≤ a) →
              (a < workPtr + (x - 1) * W ∨ workPtr + x * W ≤ a) →
              (a < workPtr + 5 * W ∨ workPtr + 7 * W ≤ a) → sp1.mem a = sCur.mem a) ∧
            sp1.mem (sbase + (sp - 1) * 8 + 5) = x + 1 ∧
            sp1.mem (sbase + (sp - 1) * 8 + 6) ≤ 12 ∧ sp1.mem (sbase + (sp - 1) * 8 + 7) ≤ 12 ∧
            VL B sp1.mem (workPtr + (x - 1) * W) W ∧
            oL B sp1.mem (workPtr + (x - 1) * W) W =
              (a0 + (x - 1) * a1 + ((x - 1) * (x - 1)) * a2) * (b0 + (x - 1) * b1 + ((x - 1) * (x - 1)) * b2) ∧
            VL B sp1.mem (workPtr + 5 * W) m ∧ VL B sp1.mem (workPtr + 6 * W) m ∧
            oL B sp1.mem (workPtr + 5 * W) m + sp1.mem (sbase + (sp - 1) * 8 + 6) * B ^ m =
              a0 + x * a1 + (x * x) * a2 ∧
            oL B sp1.mem (workPtr + 6 * W) m + sp1.mem (sbase + (sp - 1) * 8 + 7) * B ^ m =
              b0 + x * b1 + (x * x) * b2 ∧
            HTF sp1.mem sbase (sp + 1) (workPtr + 5 * W) (workPtr + 6 * W) (workPtr + x * W) m (workPtr + 9 * W) 0)
          (by rw [hstdC.z, hspC]; omega)
          (hrecStep hstdC (by rw [hrC RTB (by decide), hsb]) hspC hfrC (by omega)
            fun s' hm' hr' _ _ _ _ hw' _ hm_r hw_r => by
              have hstmt : (if x = 0 then toomPh0Stmt else if x = 1 then toomPh1Stmt
                  else if x = 2 then .seq (tLFS 1) (tEPS 2 3 2)
                  else if x = 3 then .seq (tLFS 2) (tEPS 3 4 3)
                  else if x = 4 then toomPh4Stmt else toomPh5Stmt) =
                  .seq (tLFS (x - 1)) (tEPS x (x + 1) x) := by rcases hx with rfl | rfl <;> rfl
              rw [hstmt]
              refine Runs.seq (eval_toomLoadFinishStmt (M := M) (aPtr := aPtr) (bPtr := bPtr) (rIdx := x - 1) hB hsp hf6C hf7C (by omega) (hr'.std (by decide) hstdC)
                (by rw [hr' RTB (by decide), hrC RTB (by decide), hsb])
                (by rw [hr' R4_SP (by decide), hspC]) hm_r hw_r hw'
                (by rw [hm']; exact hfrC.1) (by rw [hm']; exact hfrC.2.1)
                (by rw [hm']) (by rw [hm']) ((hSW_ph1 trivial).imp (fun h => by omega) id) (by rw [hm']; exact hvpC) (by rw [hm']; exact hvqC)
                (by rw [hm']; exact hvrC) (by rw [hm']; exact hprC) (by omega) (by omega)) ?_
              intro sf ⟨hrf, haf, hbf, hmf, hvrf, hvalf⟩
              rw [hm', hevPC, hevQC] at hvalf
              have hstdF : SR B sf := hstdC.of_eq (fun r h => by
                rw [hrf r (by omega) (by dsimp only [R4_A]; omega) (by dsimp only [R4_B]; omega) (by dsimp only [R4O]; omega), hr' r (by omega)])
              have hmf' : ME (workPtr + (x - 1) * W) (workPtr + x * W) sCur sf := fun a ha => by
                dsimp only [W] at ha
                have hx1 : (x - 1 + 1) * (2 * m + 2) = x * (2 * m + 2) := by rcases hx with rfl | rfl <;> ring
                rw [hmf a (by omega), hm']
              have hxmW : (x - 1) * W + W = x * W := by rcases hx with rfl | rfl <;> ring
              have hxW_le3 : x * W ≤ 3 * W := Nat.mul_le_mul_right W (by omega)
              refine Runs.weaken (eval_toomEvalPushStmt hB hsp (by omega) (by omega) (by omega) hstdF
                (by rw [hrf RTB (by decide) (by decide) (by decide) (by decide), hr' RTB (by decide), hrC RTB (by decide), hsb])
                (by rw [hrf R4_SP (by decide) (by decide) (by decide) (by decide), hr' R4_SP (by decide), hspC])
                haf hbf (by rw [hrf R4_M (by decide) (by decide) (by decide) (by decide), hm_r])
                (by rw [hrf R4_W (by decide) (by decide) (by decide) (by decide), hw_r])
                (by rw [hrf R4W (by decide) (by decide) (by decide) (by decide), hw'])
                (hSW_ph1 trivial) (hWA_ph trivial) (hWB_ph trivial)
                (fun i hi => by rw [hmf' _ (by simpa [Nat.add_assoc, hxmW] using hWA_sub_pt (workPtr + (x - 1) * W) W i (by omega) (by omega) hi), hkC _ (hSA_pt i hi) (hWA_pt i hi)]; exact hva i hi)
                (fun i hi => by rw [hmf' _ (by simpa [Nat.add_assoc, hxmW] using hWB_sub_pt (workPtr + (x - 1) * W) W i (by omega) (by omega) hi), hkC _ (hSB_pt i hi) (hWB_pt i hi)]; exact hvb i hi)
                (by omega) (by omega)) (le_refl _) ?_
              intro sp1 ⟨hrp1, hspp1, hmp1, hf5p1, hf6p1, hf7p1, hvpp1, hvqp1, hevPp1, hevQp1, hfrCp1⟩
              have hsf_a : ∀ i < 3 * m, sf.mem (aPtr + i) = st.mem (aPtr + i) := fun i hi => by
                rw [hmf' _ (by simpa [Nat.add_assoc, hxmW] using hWA_sub_pt (workPtr + (x - 1) * W) W i (by omega) (by omega) hi), hkC _ (hSA_pt i hi) (hWA_pt i hi)]
              have hsf_b : ∀ i < 3 * m, sf.mem (bPtr + i) = st.mem (bPtr + i) := fun i hi => by
                rw [hmf' _ (by simpa [Nat.add_assoc, hxmW] using hWB_sub_pt (workPtr + (x - 1) * W) W i (by omega) (by omega) hi), hkC _ (hSB_pt i hi) (hWB_pt i hi)]
              rw [oLC (base := aPtr) (fun i hi => hsf_a i (by omega)),
                oLC (base := aPtr + m) (fun i hi => Nat.add_assoc aPtr m i ▸ hsf_a (m + i) (by omega)),
                oLC (base := aPtr + 2 * m) (fun i hi => Nat.add_assoc aPtr (2 * m) i ▸ hsf_a (2 * m + i) (by omega))] at hevPp1
              rw [oLC (base := bPtr) (fun i hi => hsf_b i (by omega)),
                oLC (base := bPtr + m) (fun i hi => Nat.add_assoc bPtr m i ▸ hsf_b (m + i) (by omega)),
                oLC (base := bPtr + 2 * m) (fun i hi => Nat.add_assoc bPtr (2 * m) i ▸ hsf_b (2 * m + i) (by omega))] at hevQp1
              have hkeepF : ∀ i < W, sp1.mem (workPtr + (x - 1) * W + i) = sf.mem (workPtr + (x - 1) * W + i) := fun i hi =>
                hmp1 _ (hSW_pt (workPtr + (x - 1) * W + i) (by omega) (by omega)) (Or.inl (by omega))
              exact ⟨fun r h => (hrp1 r h).trans ((hrf r (by omega) (by dsimp only [R4_A]; omega) (by dsimp only [R4_B]; omega) (by dsimp only [R4O]; omega)).trans (hr' r (by omega))),
                hspp1, fun a h1' h2' h3' => by rw [hmp1 a h1' h3', hmf' a h2'],
                hf5p1, hf6p1, hf7p1, fun i hi => by rw [hkeepF i hi]; exact hvrf i hi,
                (oLC hkeepF).trans hvalf, hvpp1, hvqp1, hevPp1, hevQp1, hfrCp1⟩) ?_
        intro sp1 ⟨hrp1, hspp1, hmp1, hf5p1, hf6p1, hf7p1, hvrPrev, hvalPrev, hvpp1, hvqp1, hevPp1, hevQp1, hfrCp1⟩
        have hr0p1 := hrC.trans hrp1
        have hxmW : (x - 1) * W + W = x * W := by rcases hx with rfl | rfl <;> ring
        have hxW_le : (x + 1) * W ≤ 4 * W := Nat.mul_le_mul_right W (by omega)
        have hxW_le3 : x * W ≤ 3 * W := Nat.mul_le_mul_right W (by omega)
        have hfrPp1 : HTF sp1.mem sbase sp aPtr bPtr outPtr (3 * m) workPtr (x + 1) :=
          ⟨by rw [hmp1 _ (Or.inl (by omega)) (by simpa [Nat.add_assoc, hxmW] using hSW_stk (workPtr + (x - 1) * W) W 0 (by omega) (by omega) (by decide)) (hSW_stk (workPtr + 5 * W) (2 * W) 0 (by omega) (by omega) (by decide) |>.imp (fun h => by omega) (fun h => by omega))]; exact hfrC.1,
           by rw [hmp1 _ (Or.inl (by omega)) (by simpa [Nat.add_assoc, hxmW] using hSW_stk (workPtr + (x - 1) * W) W 1 (by omega) (by omega) (by decide)) (hSW_stk (workPtr + 5 * W) (2 * W) 1 (by omega) (by omega) (by decide) |>.imp (fun h => by omega) (fun h => by omega))]; exact hfrC.2.1,
           by rw [hmp1 _ (Or.inl (by omega)) (by simpa [Nat.add_assoc, hxmW] using hSW_stk (workPtr + (x - 1) * W) W 2 (by omega) (by omega) (by decide)) (hSW_stk (workPtr + 5 * W) (2 * W) 2 (by omega) (by omega) (by decide) |>.imp (fun h => by omega) (fun h => by omega))]; exact hfrC.2.2.1,
           by rw [hmp1 _ (Or.inl (by omega)) (by simpa [Nat.add_assoc, hxmW] using hSW_stk (workPtr + (x - 1) * W) W 3 (by omega) (by omega) (by decide)) (hSW_stk (workPtr + 5 * W) (2 * W) 3 (by omega) (by omega) (by decide) |>.imp (fun h => by omega) (fun h => by omega))]; exact hfrC.2.2.2.1,
           by rw [hmp1 _ (Or.inl (by omega)) (by simpa [Nat.add_assoc, hxmW] using hSW_stk (workPtr + (x - 1) * W) W 4 (by omega) (by omega) (by decide)) (hSW_stk (workPtr + 5 * W) (2 * W) 4 (by omega) (by omega) (by decide) |>.imp (fun h => by omega) (fun h => by omega))]; exact hfrC.2.2.2.2.1, hf5p1⟩
        refine ih hB (by omega) (hr0p1.std (by decide) hstd) (by rw [hr0p1 RTB (by decide), hsb]) hspp1 hfrCp1
          (hSW_sub (workPtr + x * W) (2 * m) (by omega) (by omega))
          (hSW_sub (workPtr + 9 * W) (tW k) (by omega) (by omega))
          (hSW_sub (workPtr + 5 * W) m (by omega) (by omega))
          (hSW_sub (workPtr + 6 * W) m (by omega) (by omega))
          (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          hvpp1 hvqp1 hM (by omega) ?_
        intro sNext ⟨hrN, hspN, hmN, hvrN, hvalN⟩
        have hmN_56 : ∀ p, (p = workPtr + 5 * W ∨ p = workPtr + 6 * W) → ∀ i < m, sNext.mem (p + i) = sp1.mem (p + i) :=
          fun p hp i hi => by rcases hp with rfl | rfl <;> exact hmN _ (hSW_pt_k _ (by omega) (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
        have hmN_prev : ∀ i < W, sNext.mem (workPtr + (x - 1) * W + i) = sp1.mem (workPtr + (x - 1) * W + i) := fun i hi =>
          hmN _ (hSW_pt_k _ (by omega) (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        exact hnxt sNext ⟨hr0p1.trans hrN, by omega,
          HTF.of_mem hfrPp1 (fun i hi => hmN _ (Or.inl (by omega))
            (hSW_stk (workPtr + x * W) (2 * m) i (by omega) (by omega) (by omega))
            (hSW_stk (workPtr + 9 * W) (tW k) i (by omega) (by omega) (by omega))),
          fun a h1' h2' h3' h4' => by
            have hxpW : (x + 1) * W = x * W + W := by rcases hx with rfl | rfl <;> ring
            rw [hmN a (by omega) (by omega) (by omega), hmp1 a (by omega) h2' (by omega)],
          fun i hi => by rw [hmN_prev i hi]; exact hvrPrev i hi,
          (oLC hmN_prev).trans hvalPrev,
          by rw [hmN _ (Or.inl (by omega)) (hSW_stk (workPtr + x * W) (2 * m) 6 (by omega) (by omega) (by decide)) (hSW_stk (workPtr + 9 * W) (tW k) 6 (by omega) (by omega) (by decide))]; exact hf6p1,
          by rw [hmN _ (Or.inl (by omega)) (hSW_stk (workPtr + x * W) (2 * m) 7 (by omega) (by omega) (by decide)) (hSW_stk (workPtr + 9 * W) (tW k) 7 (by omega) (by omega) (by decide))]; exact hf7p1,
          fun i hi => by rw [hmN_56 _ (Or.inl rfl) i hi]; exact hvpp1 i hi,
          fun i hi => by rw [hmN_56 _ (Or.inr rfl) i hi]; exact hvqp1 i hi,
          hvrN, by rw [hvalN, oLC (hmN_56 _ (Or.inl rfl)), oLC (hmN_56 _ (Or.inr rfl))],
          by rw [oLC (hmN_56 _ (Or.inl rfl)), hmN _ (Or.inl (by omega)) (hSW_stk (workPtr + x * W) (2 * m) 6 (by omega) (by omega) (by decide)) (hSW_stk (workPtr + 9 * W) (tW k) 6 (by omega) (by omega) (by decide))]; exact hevPp1,
          by rw [oLC (hmN_56 _ (Or.inr rfl)), hmN _ (Or.inl (by omega)) (hSW_stk (workPtr + x * W) (2 * m) 7 (by omega) (by omega) (by decide)) (hSW_stk (workPtr + 9 * W) (tW k) 7 (by omega) (by omega) (by decide))]; exact hevQp1⟩
      have hm3_56 : ∀ p, (p = workPtr + 5 * W ∨ p = workPtr + 6 * W) → ∀ i < m, s3.mem (p + i) = s2.mem (p + i) :=
        fun p hp i hi => by rcases hp with rfl | rfl <;> exact hm3 _ (hSW_pt_k _ (by omega) (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
      refine hmidPh (x := 2) (Or.inl rfl) hr03 hsp3' hfrP3 hkeep03
        (by rw [hm3 _ (Or.inl (by omega)) (hSW_stk (workPtr + W) (2 * m) 6 (by omega) (by omega) (by decide)) (hSW_stk (workPtr + 9 * W) (tW k) 6 (by omega) (by omega) (by decide))]; exact hf6_2)
        (by rw [hm3 _ (Or.inl (by omega)) (hSW_stk (workPtr + W) (2 * m) 7 (by omega) (by omega) (by decide)) (hSW_stk (workPtr + 9 * W) (tW k) 7 (by omega) (by omega) (by decide))]; exact hf7_2)
        (fun i hi => by rw [hm3_56 _ (Or.inl rfl) i hi]; exact hvp2 i hi)
        (fun i hi => by rw [hm3_56 _ (Or.inr rfl) i hi]; exact hvq2 i hi)
        (by simpa [one_mul] using hvr1_3)
        (by simpa [one_mul] using (by rw [hval1_3, oLC (hm3_56 _ (Or.inl rfl)), oLC (hm3_56 _ (Or.inr rfl))]))
        (by simpa [one_mul] using (by rw [oLC (hm3_56 _ (Or.inl rfl)), hm3 _ (Or.inl (by omega)) (hSW_stk (workPtr + W) (2 * m) 6 (by omega) (by omega) (by decide)) (hSW_stk (workPtr + 9 * W) (tW k) 6 (by omega) (by omega) (by decide))]; exact hevP2'))
        (by simpa [one_mul] using (by rw [oLC (hm3_56 _ (Or.inr rfl)), hm3 _ (Or.inl (by omega)) (hSW_stk (workPtr + W) (2 * m) 7 (by omega) (by omega) (by decide)) (hSW_stk (workPtr + 9 * W) (tW k) 7 (by omega) (by omega) (by decide))]; exact hevQ2')) ?_
      intro s4 ⟨hr04, hsp4, hfrP4, hm34, hvr1_4, hval1_4, hf6_4, hf7_4, hvp4, hvq4, hvr2_4, hval2_4, hevP4, hevQ4⟩
      have hkeep04 : ∀ a, (a < sbase + (sp - 1) * 8 + 5 ∨ sbase + (sp + k + 1) * 8 ≤ a) →
          (a < workPtr ∨ workPtr + 9 * W + tW k ≤ a) → s4.mem a = st.mem a := fun a h1' h2' => by
        rw [hm34 a h1' (by omega) (by omega) (by omega), hkeep03 a h1' h2']
      refine hmidPh (x := 3) (Or.inr rfl) hr04 hsp4 hfrP4 hkeep04 hf6_4 hf7_4 hvp4 hvq4 hvr2_4 hval2_4 hevP4 hevQ4 ?_
      intro s5 ⟨hr05, hsp5, hfrP5, hm45, hvr2_5, hval2_5, hf6_5, hf7_5, hvp5, hvq5, hvr3_5, hval3_5, hevP5, hevQ5⟩
      have hstd5 := hr05.std (by decide) hstd
      have hkeep05 : ∀ a, (a < sbase + (sp - 1) * 8 + 5 ∨ sbase + (sp + k + 1) * 8 ≤ a) →
          (a < workPtr ∨ workPtr + 9 * W + tW k ≤ a) → s5.mem a = st.mem a := fun a h1' h2' => by
        rw [hm45 a h1' (by omega) (by omega) (by omega), hkeep04 a h1' h2']
      refine runs_whileLT_step
        (P := fun s6 => RE 65 s5 s6 ∧ s6.reg R4_SP = sp + 1 ∧
          (∀ a, (a < sbase + (sp - 1) * 8 + 5 ∨ sbase + (sp + 1) * 8 ≤ a) →
            (a < workPtr + 3 * W ∨ workPtr + 4 * W ≤ a) → s6.mem a = s5.mem a) ∧
          s6.mem (sbase + (sp - 1) * 8 + 5) = 5 ∧
          VL B s6.mem (workPtr + 3 * W) W ∧
          oL B s6.mem (workPtr + 3 * W) W = (a0 + 3 * a1 + (3 * 3) * a2) * (b0 + 3 * b1 + (3 * 3) * b2) ∧
          HTF s6.mem sbase (sp + 1) (aPtr + 2 * m) (bPtr + 2 * m) (workPtr + 4 * W) m (workPtr + 9 * W) 0)
        (by rw [hstd5.z, hsp5]; omega)
        (hrecStep hstd5 (by rw [hr05 RTB (by decide), hsb]) hsp5 hfrP5 (by decide)
          fun s' hm' hr' _ _ _ _ hw' _ hm_r hw_r => by
            have hst4 : (if (4 : ℕ) = 0 then toomPh0Stmt else if (4 : ℕ) = 1 then toomPh1Stmt
                else if (4 : ℕ) = 2 then .seq (tLFS 1) (tEPS 2 3 2)
                else if (4 : ℕ) = 3 then .seq (tLFS 2) (tEPS 3 4 3)
                else if (4 : ℕ) = 4 then toomPh4Stmt else toomPh5Stmt) = toomPh4Stmt := rfl
            rw [hst4]
            unfold toomPh4Stmt
            refine Runs.weaken (T := (90 * m + 190) + 75) ?_ (by omega) (fun _ h => h)
            refine Runs.seq (eval_toomLoadFinishStmt (M := M) (aPtr := aPtr) (bPtr := bPtr) (rIdx := 3) hB hsp hf6_5 hf7_5 (by decide) (hr'.std (by decide) hstd5)
              (by rw [hr' RTB (by decide), hr05 RTB (by decide), hsb])
              (by rw [hr' R4_SP (by decide), hsp5]) hm_r hw_r hw'
              (by rw [hm']; exact hfrP5.1) (by rw [hm']; exact hfrP5.2.1)
              (by rw [hm']) (by rw [hm']) ((hSW_ph1 trivial).imp (fun h => by omega) id) (by rw [hm']; exact hvp5) (by rw [hm']; exact hvq5)
              (by rw [hm']; exact hvr3_5) (by rw [hm']; exact hval3_5) (by omega) (by omega)) ?_
            intro sf ⟨hrf, haf, hbf, hmf, hvrf, hvalf⟩
            rw [hm', hevP5, hevQ5] at hvalf
            have hstdF : SR B sf := hstd5.of_eq (fun r h => by
              rw [hrf r (by omega) (by dsimp only [R4_A]; omega) (by dsimp only [R4_B]; omega) (by dsimp only [R4O]; omega), hr' r (by omega)])
            refine Runs.weaken (eval_toomPh4PushStmt hsp hstdF
              (by rw [hrf RTB (by decide) (by decide) (by decide) (by decide), hr' RTB (by decide), hr05 RTB (by decide), hsb])
              (by rw [hrf R4_SP (by decide) (by decide) (by decide) (by decide), hr' R4_SP (by decide), hsp5])
              haf hbf (by rw [hrf R4_M (by decide) (by decide) (by decide) (by decide), hm_r])
              (by rw [hrf R4_W (by decide) (by decide) (by decide) (by decide), hw_r])
              (by rw [hrf R4W (by decide) (by decide) (by decide) (by decide), hw']) (by omega)) (le_refl _) ?_
            intro s6 ⟨hr6, hsp6, hm6, hf5_6, hfrC4⟩
            exact ⟨fun r h => (hr6 r h).trans ((hrf r (by omega) (by dsimp only [R4_A]; omega) (by dsimp only [R4_B]; omega) (by dsimp only [R4O]; omega)).trans (hr' r (by omega))),
              hsp6, fun a h1' h2' => by rw [hm6 a h1', hmf a h2', hm'], hf5_6,
              hm6.valid hvrf (by exact (hSW_ph1 trivial).elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
              (hm6.val (by exact (hSW_ph1 trivial).elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))).trans hvalf, hfrC4⟩) ?_
      intro s6 ⟨hr6, hsp6, hm56, hf5_6, hvr3_6, hval3_6, hfrC4⟩
      have hr06 := hr05.trans hr6; have hstd6 := hr06.std (by decide) hstd
      have hfrP6 : HTF s6.mem sbase sp aPtr bPtr outPtr (3 * m) workPtr 5 :=
        ⟨by rw [hm56 _ (Or.inl (by omega)) (hSW_stk (workPtr + 3 * W) W 0 (by omega) (by omega) (by decide) |>.imp (fun h => by omega) (fun h => by omega))]; exact hfrP5.1,
         by rw [hm56 _ (Or.inl (by omega)) (hSW_stk (workPtr + 3 * W) W 1 (by omega) (by omega) (by decide) |>.imp (fun h => by omega) (fun h => by omega))]; exact hfrP5.2.1,
         by rw [hm56 _ (Or.inl (by omega)) (hSW_stk (workPtr + 3 * W) W 2 (by omega) (by omega) (by decide) |>.imp (fun h => by omega) (fun h => by omega))]; exact hfrP5.2.2.1,
         by rw [hm56 _ (Or.inl (by omega)) (hSW_stk (workPtr + 3 * W) W 3 (by omega) (by omega) (by decide) |>.imp (fun h => by omega) (fun h => by omega))]; exact hfrP5.2.2.2.1,
         by rw [hm56 _ (Or.inl (by omega)) (hSW_stk (workPtr + 3 * W) W 4 (by omega) (by omega) (by decide) |>.imp (fun h => by omega) (fun h => by omega))]; exact hfrP5.2.2.2.2.1, hf5_6⟩
      have hkeep06 : ∀ a, (a < sbase + (sp - 1) * 8 + 5 ∨ sbase + (sp + k + 1) * 8 ≤ a) →
          (a < workPtr ∨ workPtr + 9 * W + tW k ≤ a) → s6.mem a = st.mem a := fun a h1' h2' => by
        rw [hm56 a (by omega) (by omega), hkeep05 a h1' h2']
      refine ih hB (by omega) hstd6 (by rw [hr06 RTB (by decide), hsb]) hsp6 hfrC4
        (hSW_sub (workPtr + 4 * W) (2 * m) (by omega) (by omega))
        (hSW_sub (workPtr + 9 * W) (tW k) (by omega) (by omega))
        (hSA_sub (2 * m) m (by omega))
        (hSB_sub (2 * m) m (by omega))
        (Or.inr (by omega))
        (hWA_sub (workPtr + 9 * W) (tW k) (2 * m) m (by omega) (by omega) (by omega))
        (hWB_sub (workPtr + 9 * W) (tW k) (2 * m) m (by omega) (by omega) (by omega))
        (hWA_sub (workPtr + 4 * W) (2 * m) (2 * m) m (by omega) (by omega) (by omega))
        (hWB_sub (workPtr + 4 * W) (2 * m) (2 * m) m (by omega) (by omega) (by omega))
        (fun i hi => by rw [Nat.add_assoc, hkeep06 _ (hSA_pt (2 * m + i) (by omega)) (hWA_pt (2 * m + i) (by omega)), ← Nat.add_assoc]; exact hva2 i hi)
        (fun i hi => by rw [Nat.add_assoc, hkeep06 _ (hSB_pt (2 * m + i) (by omega)) (hWB_pt (2 * m + i) (by omega)), ← Nat.add_assoc]; exact hvb2 i hi) hM (by omega) ?_
      intro s7 ⟨hr7, hsp7, hm67, hvr4_7, hval4_7⟩
      have hr07 := hr06.trans hr7; have hstd7 := hr07.std (by decide) hstd; have hsp7' : s7.reg R4_SP = sp := by omega
      have hfrP7 : HTF s7.mem sbase sp aPtr bPtr outPtr (3 * m) workPtr 5 :=
        HTF.of_mem hfrP6 (fun i hi => hm67 _ (Or.inl (by omega))
          (hSW_stk (workPtr + 4 * W) (2 * m) i (by omega) (by omega) (by omega))
          (hSW_stk (workPtr + 9 * W) (tW k) i (by omega) (by omega) (by omega)))
      have hm_r0 : ∀ i < W, s7.mem (workPtr + i) = s2.mem (workPtr + i) := fun i hi => by
        rw [hm67 _ (hSW_pt_k _ (by omega) (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
          hm56 _ (hSW_pt _ (by omega) (by omega)) (Or.inl (by omega)),
          hm45 _ (hSW_pt_full _ (by omega) (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
          hm34 _ (hSW_pt_full _ (by omega) (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
          hm3 _ (hSW_pt_k _ (by omega) (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
      have hm_r1 : ∀ i < W, s7.mem (workPtr + W + i) = s4.mem (workPtr + W + i) := fun i hi => by
        rw [hm67 _ (hSW_pt_k _ (by omega) (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
          hm56 _ (hSW_pt _ (by omega) (by omega)) (Or.inl (by omega)),
          hm45 _ (hSW_pt_full _ (by omega) (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
      have hm_r2 : ∀ i < W, s7.mem (workPtr + 2 * W + i) = s5.mem (workPtr + 2 * W + i) := fun i hi => by
        rw [hm67 _ (hSW_pt_k _ (by omega) (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
          hm56 _ (hSW_pt _ (by omega) (by omega)) (Or.inl (by omega))]
      have hm_r3 : ∀ i < W, s7.mem (workPtr + 3 * W + i) = s6.mem (workPtr + 3 * W + i) := fun i hi =>
        hm67 _ (hSW_pt_k _ (by omega) (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      have hr0_7_W : oL B s7.mem workPtr W = a0 * b0 := by rw [oLC hm_r0, hval0_2, hr0_1']
      have hr0_7_2m : oL B s7.mem workPtr (2 * m) = a0 * b0 := by
        rw [oLC (fun i hi => by rw [hm_r0 i (by omega), hm2 _ (hSW_pt _ (by omega) (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]), hr0_1']
      have hr4_7' : oL B s7.mem (workPtr + 4 * W) (2 * m) = a2 * b2 := by
        rw [hval4_7,
          oLC (base := aPtr + 2 * m) (fun i hi => Nat.add_assoc aPtr (2 * m) i ▸ hkeep06 _ (hSA_pt (2 * m + i) (by omega)) (hWA_pt (2 * m + i) (by omega))),
          oLC (base := bPtr + 2 * m) (fun i hi => Nat.add_assoc bPtr (2 * m) i ▸ hkeep06 _ (hSB_pt (2 * m + i) (by omega)) (hWB_pt (2 * m + i) (by omega)))]
      refine runs_whileLT_step
        (P := fun s8 => RE 65 s7 s8 ∧ s8.reg R4_SP = sp - 1 ∧
          (∀ a, (a < outPtr ∨ outPtr + 6 * m ≤ a) → (a < workPtr ∨ workPtr + 9 * W ≤ a) → s8.mem a = s7.mem a) ∧
          VL B s8.mem outPtr (6 * m) ∧
          oL B s8.mem outPtr (6 * m) =
            (a0 + a1 * B ^ m + a2 * B ^ (2 * m)) * (b0 + b1 * B ^ m + b2 * B ^ (2 * m)))
        (by rw [hstd7.z, hsp7']; omega)
        (hrecStep hstd7 (by rw [hr07 RTB (by decide), hsb]) hsp7' hfrP7 (by decide)
          fun s' hm' hr' _ _ ho' _ hw' _ hm_r hw_r => by
            have hst5 : (if (5 : ℕ) = 0 then toomPh0Stmt else if (5 : ℕ) = 1 then toomPh1Stmt
                else if (5 : ℕ) = 2 then .seq (tLFS 1) (tEPS 2 3 2)
                else if (5 : ℕ) = 3 then .seq (tLFS 2) (tEPS 3 4 3)
                else if (5 : ℕ) = 4 then toomPh4Stmt else toomPh5Stmt) = toomPh5Stmt := rfl
            rw [hst5]
            refine Runs.weaken (eval_toomPh5Stmt (M := M) hB hm_pos hsp (hr'.std (by decide) hstd7)
              (by rw [hr' R4_SP (by decide), hsp7']) ho' hm_r hw_r hw' (hWO_ph trivial)
              (oLL (by omega) hva0) (oLL (by omega) hva1) (oLL (by omega) hva2)
              (oLL (by omega) hvb0) (oLL (by omega) hvb1) (oLL (by omega) hvb2)
              (by rw [hm']; exact fun i hi => by rw [hm_r0 i hi]; exact hvr0_2 i hi)
              (by rw [hm']; exact fun i hi => by rw [hm_r1 i hi]; simpa [one_mul] using hvr1_4 i hi)
              (by rw [hm']; exact fun i hi => by rw [hm_r2 i hi]; exact hvr2_5 i hi)
              (by rw [hm']; exact fun i hi => by rw [hm_r3 i hi]; exact hvr3_6 i hi)
              (by rw [hm']; exact hvr4_7)
              (by rw [hm']; exact hr0_7_W) (by rw [hm']; exact hr0_7_2m)
              (by rw [hm', oLC hm_r1]; simpa [one_mul] using hval1_4)
              (by rw [hm', oLC hm_r2]; simpa using hval2_5)
              (by rw [hm', oLC hm_r3]; simpa using hval3_6)
              (by rw [hm']; exact hr4_7') (by omega) (by omega)) (le_refl _) ?_
            intro s8 ⟨hr8, hsp8, hm78, hvd8, hval8⟩
            exact ⟨(RE.mono (by decide) hr').trans hr8, hsp8, fun a h1' h2' => by rw [hm78 a h1' h2', hm'], hvd8, hval8⟩) ?_
      intro s8 ⟨hr8, hsp8, hm78, hvd8, hval8⟩
      exact hcont s8 ⟨hr07.trans hr8, hsp8, fun a h1' h2' h3' => by
        rw [hm78 a (by omega) (by omega), hm67 a (by omega) (by omega) (by omega), hkeep06 a (by omega) (by omega)],
        by simpa [show 2 * (3 * m) = 6 * m by omega] using hvd8,
        by rw [show 2 * (3 * m) = 6 * m by omega, hval8, hA_split, hB_split]⟩
abbrev R_IN_A : ℕ := 47
abbrev R_IN_LA : ℕ := 48
abbrev R_IN_B : ℕ := 49
abbrev R_IN_LB : ℕ := 50
abbrev R_IN_O : ℕ := 51
abbrev R3_L : ℕ := 52
abbrev R3D : ℕ := 53
abbrev R3_S : ℕ := 54
abbrev R3_POS : ℕ := 55
abbrev R3_CHUNK : ℕ := 56
abbrev R3B : ℕ := 57
abbrev R3L : ℕ := 58
abbrev R3C : ℕ := 59
abbrev R3_A : ℕ := 60
abbrev R3_LA : ℕ := 61
abbrev R3_B : ℕ := 62
abbrev R3_LB : ℕ := 63
abbrev R3_T : ℕ := 64
@[simp] lemma r_in_a_lt100 : R_IN_A < 100 := by decide
@[simp] lemma r_in_la_lt100 : R_IN_LA < 100 := by decide
@[simp] lemma r_in_b_lt100 : R_IN_B < 100 := by decide
@[simp] lemma r_in_lb_lt100 : R_IN_LB < 100 := by decide
@[simp] lemma r_in_o_lt100 : R_IN_O < 100 := by decide
@[simp] lemma r3_l_lt100 : R3_L < 100 := by decide
@[simp] lemma r3_dlen_lt100 : R3D < 100 := by decide
@[simp] lemma r3_s_lt100 : R3_S < 100 := by decide
@[simp] lemma r3_pos_lt100 : R3_POS < 100 := by decide
@[simp] lemma r3_chunk_lt100 : R3_CHUNK < 100 := by decide
@[simp] lemma r3_base_lt100 : R3B < 100 := by decide
@[simp] lemma r3_ld_lt100 : R3L < 100 := by decide
@[simp] lemma r3_cmp_lt100 : R3C < 100 := by decide
@[simp] lemma r3_a_lt100 : R3_A < 100 := by decide
@[simp] lemma r3_la_lt100 : R3_LA < 100 := by decide
@[simp] lemma r3_b_lt100 : R3_B < 100 := by decide
@[simp] lemma r3_lb_lt100 : R3_LB < 100 := by decide
@[simp] lemma r3_t_lt100 : R3_T < 100 := by decide
lemma nat_le_three_pow (k : ℕ) : k ≤ 3 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
      rw [pow_succ]; omega
lemma three_pow_le_five_pow (k : ℕ) : 3 ^ k ≤ 5 ^ k :=
  Nat.pow_le_pow_left (by decide) k
lemma toomWork_le (k : ℕ) : tW k ≤ 27 * 3 ^ k := by
  unfold tW
  have := nat_le_three_pow k
  omega
def p3C (s : ℕ) : ℕ :=
  if s ≤ 1 then 0 else Nat.log 3 (s - 1) + 1
lemma le_three_pow_ceilExp (s : ℕ) : s ≤ 3 ^ p3C s := by
  unfold p3C
  split_ifs with h
  · simp; omega
  · have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (s - 1)
    omega
lemma three_pow_lt_of_lt_ceilExp {s j : ℕ} (hj : j < p3C s) : 3 ^ j < s := by
  unfold p3C at hj
  split_ifs at hj with h
  · omega
  · have h1 : j ≤ Nat.log 3 (s - 1) := by omega
    have h2 : 3 ^ j ≤ 3 ^ Nat.log 3 (s - 1) := Nat.pow_le_pow_right (by decide) h1
    have h3 : 3 ^ Nat.log 3 (s - 1) ≤ s - 1 := Nat.pow_log_le_self 3 (by omega)
    omega
lemma pow3CeilExp_mono {s1 s2 : ℕ} (hle : s1 ≤ s2) : p3C s1 ≤ p3C s2 := by
  unfold p3C
  split_ifs with h1 h2
  · exact le_refl 0
  · exact Nat.zero_le _
  · omega
  · exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
lemma three_pow_ceilExp_lt_mul3 {s : ℕ} (hs : 2 ≤ s) : 3 ^ p3C s < 3 * s := by
  unfold p3C
  have hns : ¬ (s ≤ 1) := by omega
  simp only [hns, ↓reduceIte]
  rw [pow_succ']
  have h1 : 3 ^ Nat.log 3 (s - 1) ≤ s - 1 := Nat.pow_log_le_self 3 (by omega)
  omega
lemma B4_implies_toomM {B M : ℕ} (hB : 32 ≤ B) (hM : B ^ 4 + 1000 < M) :
    B * B + 100 * B + 200 < M := by
  have hB2 : B * B = B ^ 2 := (sq B).symm
  have h1 : B * B + 100 * B + 200 ≤ 5 * (B * B) := by nlinarith
  have h2 : 5 * (B * B) ≤ B ^ 4 := by
    have : B ^ 4 = (B * B) * (B * B) := by ring
    nlinarith
  omega
lemma ofLimbs_div_pow {B : ℕ} {mem : ℕ → ℕ} {base s len X : ℕ}
    (hB : 1 ≤ B) (hv : VL B mem base (s + len))
    (hval : oL B mem base (s + len) = X) :
    X / B ^ s = oL B mem (base + s) len := by
  rw [← hval, ofLimbs_add]
  have hlo : oL B mem base s < B ^ s := oLL hB (fun i hi => hv i (by omega))
  have hpos : 0 < B ^ s := Nat.pos_of_ne_zero (by positivity)
  rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo, Nat.zero_add]
def pow3CeilStmt (targetReg outReg : ℕ) : Stmt :=
  stmts [
    sConst outReg 1,
    .whileLT outReg targetReg (sMul outReg outReg RTH)
  ]
lemma eval_pow3CeilLoop {M targetReg outReg s : ℕ}
    (hne1 : outReg ≠ targetReg) (hne2 : outReg ≠ RTH)
    (hM : 3 ^ p3C s < M) :
    ∀ (d j : ℕ) (st : State),
      j + d = p3C s →
      st.reg targetReg = s → st.reg RTH = 3 → st.reg outReg = 3 ^ j →
      Runs M (.whileLT outReg targetReg (sMul outReg outReg RTH)) st (3 * d + 2) fun st' =>
        st'.mem = st.mem ∧
        st'.reg outReg = 3 ^ p3C s ∧
        (∀ r, r ≠ outReg → st'.reg r = st.reg r) := by
  intro d
  induction d with
  | zero =>
      intro j st hj ht h3 ho
      have hj' : j = p3C s := by omega
      subst hj'
      have hge : s ≤ 3 ^ p3C s := le_three_pow_ceilExp s
      exact runs_whileLT_done (by rw [ht, ho]; exact hge) ⟨rfl, ho, fun _ _ => rfl⟩
  | succ d ih =>
      intro j st hj ht h3 ho
      have hlt : 3 ^ j < s := three_pow_lt_of_lt_ceilExp (by omega)
      have hmul_le : 3 ^ j * 3 ≤ 3 ^ p3C s := by
        rw [← pow_succ]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have hstep : Runs M (sMul outReg outReg RTH) st 1 fun s1 =>
          s1.mem = st.mem ∧ s1.reg outReg = 3 ^ (j + 1) ∧ (∀ r, r ≠ outReg → s1.reg r = st.reg r) := by
        have h := Eval.binop (M := M) .mul outReg outReg RTH st
        have hmod : (3 ^ j * 3) % M = 3 ^ (j + 1) := by
          rw [← pow_succ, Nat.mod_eq_of_lt (by omega)]
        refine ⟨_, 1, h, le_refl _, rfl, ?_, fun r hr => by simp [update_of_ne hr]⟩
        simp [wordOp, ho, h3, hmod]
      refine Runs.weaken (runs_whileLT_step (by rw [ho, ht]; exact hlt) hstep fun s1 ⟨hm1, ho1, hr1⟩ =>
        Runs.weaken (ih (j + 1) s1 (by omega) (by rw [hr1 targetReg hne1.symm, ht])
          (by rw [hr1 RTH hne2.symm, h3]) ho1) (le_refl _) fun s2 ⟨hm2, ho2, hr2⟩ =>
          ⟨hm2.trans hm1, ho2, fun r hr => (hr2 r hr).trans (hr1 r hr)⟩) (by omega) (fun _ h => h)
lemma eval_pow3CeilStmt {M targetReg outReg s : ℕ} {st : State}
    (hne1 : outReg ≠ targetReg) (hne2 : outReg ≠ RTH)
    (h1M : 1 < M) (hM : 3 ^ p3C s < M)
    (ht : st.reg targetReg = s) (h3 : st.reg RTH = 3) :
    Runs M (pow3CeilStmt targetReg outReg) st (3 * p3C s + 3) fun st' =>
      st'.mem = st.mem ∧
      st'.reg outReg = 3 ^ p3C s ∧
      (∀ r, r ≠ outReg → st'.reg r = st.reg r) := by
  unfold pow3CeilStmt; dsimp only [stmts]
  refine Runs.weaken (T := 1 + (3 * p3C s + 2)) ?_ (by omega) (fun _ h => h)
  have he0 : Runs M (sConst outReg 1) st 1 fun s1 =>
      s1.mem = st.mem ∧ s1.reg outReg = 3 ^ 0 ∧ (∀ r, r ≠ outReg → s1.reg r = st.reg r) := by
    refine ⟨_, 1, Eval.const outReg 1 st, le_refl _, rfl, ?_, fun r hr => by simp [update_of_ne hr]⟩
    simp [Nat.mod_eq_of_lt h1M]
  refine Runs.seq he0 fun s1 ⟨hm1, ho1, hr1⟩ =>
    Runs.weaken (eval_pow3CeilLoop hne1 hne2 hM (p3C s) 0 s1 (by omega)
      (by rw [hr1 targetReg hne1.symm, ht]) (by rw [hr1 RTH hne2.symm, h3]) ho1) (le_refl _)
      fun s2 ⟨hm2, ho2, hr2⟩ => ⟨hm2.trans hm1, ho2, fun r hr => (hr2 r hr).trans (hr1 r hr)⟩
def bMTS : Stmt :=
  stmts [
    hSet R4_A (eA (eA (eR RTB) (eM (eC 8) (eR R3_L))) (eC 8)),
    hSet R4_B (eA (eR R4_A) (eR R3_L)),
    hSet R4O (eA (eR R4_B) (eR R3_L)),
    hSet R4W (eA (eR R4O) (eM (eC 2) (eR R3_L))),
    bZS R4_A R3_L,
    bCS R3_A R4_A R3_LA,
    bZS R4_B R3_L,
    bCS R3_B R4_B R3_LB,
    hStore (eR RTB) (eR R4_A),
    hStore (eA (eR RTB) (eC 1)) (eR R4_B),
    hStore (eA (eR RTB) (eC 2)) (eR R4O),
    hStore (eA (eR RTB) (eC 3)) (eR R3_L),
    hStore (eA (eR RTB) (eC 4)) (eR R4W),
    hStore (eA (eR RTB) (eC 5)) (eC 0),
    sConst R4_SP 1,
    tLS
  ]
lemma rbZS {M ptrReg lenReg ptr len : ℕ} {st : State}
    (hpr : ptrReg < 85) (hlr : lenReg < 85) (hz : st.reg RZ = 0) (hone : st.reg RO = 1)
    (hptr : st.reg ptrReg = ptr) (hlen : st.reg lenReg = len) (hM : ptr + len + 1 < M) :
    Runs M (bZS ptrReg lenReg) st (8 * len + 4) fun st' =>
      RE 85 st st' ∧ (∀ a, st'.mem a = if ptr ≤ a ∧ a < ptr + len then 0 else st.mem a) := by
  obtain ⟨s', t, he, ht, hr, hm⟩ := ebZS (M := M) hpr hlr hz hone hptr hlen hM
  exact ⟨s', t, he, ht, hr, hm⟩
lemma rbCS {M srcReg dstReg lenReg src dst len : ℕ} {st : State}
    (hsr : srcReg < 85) (hdr : dstReg < 85) (hlr : lenReg < 85)
    (hz : st.reg RZ = 0) (hone : st.reg RO = 1)
    (hsrc : st.reg srcReg = src) (hdst : st.reg dstReg = dst) (hlen : st.reg lenReg = len)
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src) (hM : max (src + len) (dst + len) + 1 < M) :
    Runs M (bCS srcReg dstReg lenReg) st (12 * len + 4) fun st' =>
      RE 85 st st' ∧ (∀ a, st'.mem a = if dst ≤ a ∧ a < dst + len then st.mem (src + (a - dst)) else st.mem a) := by
  obtain ⟨s', t, he, ht, hr, hm⟩ := ebCS (M := M) hsr hdr hlr hz hone hsrc hdst hlen hdisj hM
  exact ⟨s', t, he, ht, hr, hm⟩
lemma rbKS {M B aReg bReg lenReg outReg a b len : ℕ} {st : State}
    (hB : 1 ≤ B) (har : aReg < 85) (hbr : bReg < 85) (hlr : lenReg < 85) (hor : outReg < 85)
    (h1 : outReg ≠ RZ) (h2 : outReg ≠ RO) (h3 : outReg ≠ aReg) (h4 : outReg ≠ bReg) (h5 : outReg ≠ lenReg)
    (hz : st.reg RZ = 0) (hone : st.reg RO = 1) (ha : st.reg aReg = a) (hb : st.reg bReg = b) (hlen : st.reg lenReg = len)
    (hva : VL B st.mem a len) (hvb : VL B st.mem b len) (hM : B + 2 < M) (haddrM : max (a + len) (b + len) + 2 < M) :
    Runs M (bKS aReg bReg lenReg outReg) st (20 * len + 6) fun st' =>
      st'.mem = st.mem ∧ (∀ r < 85, r ≠ outReg → st'.reg r = st.reg r) ∧
      st'.reg outReg = if oL B st.mem a len < oL B st.mem b len then 1 else 0 := by
  obtain ⟨s', t, he, ht, hm, hr, ho⟩ := ebKS (M := M) (B := B) hB har hbr hlr hor h3 h4 h5 h1 h2 hz hone ha hb hlen hva hvb (by omega) haddrM
  exact ⟨s', t, he, ht, hm, hr, ho⟩
set_option maxHeartbeats 2400000 in
lemma ebMT {M B sb k aPtr aLen bPtr bLen : ℕ} {st : State}
    (hB : 32 ≤ B) (hstd : SR B st)
    (hsb : st.reg RTB = sb) (hL : st.reg R3_L = 3 ^ k)
    (ha : st.reg R3_A = aPtr) (hla : st.reg R3_LA = aLen)
    (hb : st.reg R3_B = bPtr) (hlb : st.reg R3_LB = bLen)
    (hla_le : aLen ≤ 3 ^ k) (hlb_le : bLen ≤ 3 ^ k)
    (hdisjA : sb + 39 * 3 ^ k + 8 ≤ aPtr ∨ aPtr + aLen ≤ sb)
    (hdisjB : sb + 39 * 3 ^ k + 8 ≤ bPtr ∨ bPtr + bLen ≤ sb)
    (hva : VL B st.mem aPtr aLen) (hvb : VL B st.mem bPtr bLen)
    (hM : B * B + 100 * B + 200 < M)
    (hM_sb : sb + 39 * 3 ^ k + 20 < M)
    (hM_a : aPtr + aLen + 2 < M) (hM_b : bPtr + bLen + 2 < M) :
    let L := 3 ^ k
    Runs M bMTS st (5000 * 5 ^ k) fun st' =>
      RE 65 st st' ∧
      ME sb (sb + 39 * L + 8) st st' ∧
      VL B st'.mem (sb + 10 * L + 8) (2 * L) ∧
      oL B st'.mem (sb + 10 * L + 8) (2 * L) =
        oL B st.mem aPtr aLen * oL B st.mem bPtr bLen := by
  set L := 3 ^ k
  set bufA := sb + 8 * L + 8
  set bufB := bufA + L
  set bufOut := bufB + L
  set bufWork := bufOut + 2 * L
  have hL_pos : 1 ≤ L := Nat.one_le_pow k 3 (by decide)
  have hk_le : k ≤ L := nat_le_three_pow k
  have htw_le : tW k ≤ 27 * L := toomWork_le k
  have hdisjA_bufA : aPtr + aLen ≤ bufA ∨ bufA + aLen ≤ aPtr :=
    hdisjA.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))
  have hdisjB_bufB : bPtr + bLen ≤ bufB ∨ bufB + bLen ≤ bPtr :=
    hdisjB.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))
  have hdisjB_pt : ∀ i < bLen, bPtr + i < sb ∨ sb + 39 * L + 8 ≤ bPtr + i :=
    fun i hi => hdisjB.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))
  have hdisjA_pt : ∀ i < aLen, aPtr + i < sb ∨ sb + 39 * L + 8 ≤ aPtr + i :=
    fun i hi => hdisjA.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))
  clear hdisjA hdisjB
  have htot : 8 + (4 + (4 + (6 + ((8 * L + 4) + ((12 * aLen + 4) + ((8 * L + 4) + ((12 * bLen + 4) +
      (3 + (5 + (5 + (5 + (5 + (5 + (1 + (tS k + 2))))))))))))))) ≤ 5000 * 5 ^ k := by
    unfold tS
    have := toomSteps_bound k
    omega
  unfold bMTS; dsimp only [stmts]
  refine Runs.weaken ?_ htot (fun _ h => h)
  clear htot
  refine Runs.seq (rhS (M := M) (dst := R4_A) (e := eA (eA (eR RTB) (eM (eC 8) (eR R3_L))) (eC 8)) (v := bufA) (by decide) (by simp) hstd.z
    (by simp [hsb, hL]; repeat' apply And.intro <;> omega) (by simp [hsb, hL, bufA, L]) (by omega)) ?_
  intro s1 ⟨hm1, ha1, hr1⟩
  have h01 : RE 66 st s1 := fun r h => hr1 r (by omega) (by dsimp only [R4_A]; omega)
  refine Runs.seq (rhS (M := M) (dst := R4_B) (e := eA (eR R4_A) (eR R3_L)) (v := bufB) (by decide) (by simp) (by rw [h01 RZ (by decide), hstd.z])
    (by simp [ha1, h01 R3_L (by decide), hL]; repeat' apply And.intro <;> omega) (by simp [ha1, h01 R3_L (by decide), hL, bufB, L]) (by omega)) ?_
  intro s2 ⟨hm2, hb2, hr2⟩
  have h02 : RE 66 st s2 := h01.trans (fun r h => hr2 r (by omega) (by dsimp only [R4_B]; omega))
  have ha2 : s2.reg R4_A = bufA := by rw [hr2 R4_A (by decide) (by decide), ha1]
  refine Runs.seq (rhS (M := M) (dst := R4O) (e := eA (eR R4_B) (eR R3_L)) (v := bufOut) (by decide) (by simp) (by rw [h02 RZ (by decide), hstd.z])
    (by simp [hb2, h02 R3_L (by decide), hL]; repeat' apply And.intro <;> omega) (by simp [hb2, h02 R3_L (by decide), hL, bufOut, L]) (by omega)) ?_
  intro s3 ⟨hm3, ho3, hr3⟩
  have h03 : RE 66 st s3 := h02.trans (fun r h => hr3 r (by omega) (by dsimp only [R4O]; omega))
  have ha3 : s3.reg R4_A = bufA := by rw [hr3 R4_A (by decide) (by decide), ha2]
  have hb3 : s3.reg R4_B = bufB := by rw [hr3 R4_B (by decide) (by decide), hb2]
  refine Runs.seq (rhS (M := M) (dst := R4W) (e := eA (eR R4O) (eM (eC 2) (eR R3_L))) (v := bufWork) (by decide) (by simp) (by rw [h03 RZ (by decide), hstd.z])
    (by simp [ho3, h03 R3_L (by decide), hL]; repeat' apply And.intro <;> omega) (by simp [ho3, h03 R3_L (by decide), hL, bufWork, L]) (by omega)) ?_
  intro s4 ⟨hm4, hw4, hr4⟩
  have h04 : RE 66 st s4 := h03.trans (fun r h => hr4 r (by omega) (by dsimp only [R4W]; omega))
  have ha4 : s4.reg R4_A = bufA := by rw [hr4 R4_A (by decide) (by decide), ha3]
  have hb4 : s4.reg R4_B = bufB := by rw [hr4 R4_B (by decide) (by decide), hb3]
  have ho4 : s4.reg R4O = bufOut := by rw [hr4 R4O (by decide) (by decide), ho3]
  have hm04 : s4.mem = st.mem := by rw [hm4, hm3, hm2, hm1]
  have hstd4 := h04.std (by decide) hstd
  refine Runs.seq (rbZS (M := M) (ptrReg := R4_A) (lenReg := R3_L) (by decide) (by decide) hstd4.z hstd4.one
    ha4 (by rw [h04 R3_L (by decide), hL]) (by omega)) ?_
  intro s5 ⟨hr5, hm5⟩
  have h05 : RE 66 st s5 := h04.trans (RE.mono (by decide) hr5)
  have hstd5 := h05.std (by decide) hstd
  refine Runs.seq (rbCS (M := M) (srcReg := R3_A) (dstReg := R4_A) (lenReg := R3_LA) (by decide) (by decide) (by decide)
    hstd5.z hstd5.one (by rw [h05 R3_A (by decide), ha]) (by rw [hr5 R4_A (by decide), ha4]) (by rw [h05 R3_LA (by decide), hla])
    hdisjA_bufA (by omega)) ?_
  intro s6 ⟨hr6, hm6⟩
  have h06 : RE 66 st s6 := h05.trans (RE.mono (by decide) hr6)
  have hstd6 := h06.std (by decide) hstd
  refine Runs.seq (rbZS (M := M) (ptrReg := R4_B) (lenReg := R3_L) (by decide) (by decide) hstd6.z hstd6.one
    (by rw [hr6 R4_B (by decide), hr5 R4_B (by decide), hb4]) (by rw [h06 R3_L (by decide), hL]) (by omega)) ?_
  intro s7 ⟨hr7, hm7⟩
  have h07 : RE 66 st s7 := h06.trans (RE.mono (by decide) hr7)
  have hstd7 := h07.std (by decide) hstd
  refine Runs.seq (rbCS (M := M) (srcReg := R3_B) (dstReg := R4_B) (lenReg := R3_LB) (by decide) (by decide) (by decide)
    hstd7.z hstd7.one (by rw [h07 R3_B (by decide), hb])
    (by rw [hr7 R4_B (by decide), hr6 R4_B (by decide), hr5 R4_B (by decide), hb4])
    (by rw [h07 R3_LB (by decide), hlb]) hdisjB_bufB (by omega)) ?_
  intro s8 ⟨hr8, hm8⟩
  clear hdisjA_bufA hdisjB_bufB
  have hr48 : RE 85 s4 s8 := ((hr5.trans hr6).trans hr7).trans hr8
  have h08 : RE 66 st s8 := h04.trans (RE.mono (by decide) hr48)
  have hstd8 := h08.std (by decide) hstd
  have hm8_out : ME bufA (bufB + L) st s8 := fun a ha' => by
    rw [hm8 a, if_neg (by omega), hm7 a, if_neg (by omega), hm6 a, if_neg (by omega), hm5 a, if_neg (by omega), hm04]
  have hm8_A : ∀ i < L, s8.mem (bufA + i) = if i < aLen then st.mem (aPtr + i) else 0 := fun i hi => by
    rw [hm8 _, if_neg (by omega), hm7 _, if_neg (by omega), hm6 _]
    by_cases hia : i < aLen
    · rw [if_pos (by omega), if_pos hia, Nat.add_sub_cancel_left, hm5 _]
      have hna : ¬ (bufA ≤ aPtr + i ∧ aPtr + i < bufA + L) := by rcases hdisjA_pt i hia with h | h <;> omega
      rw [if_neg hna, hm04]
    · rw [if_neg (by omega), if_neg hia, hm5 _, if_pos (by omega)]
  have hm8_B : ∀ i < L, s8.mem (bufB + i) = if i < bLen then st.mem (bPtr + i) else 0 := fun i hi => by
    rw [hm8 _]
    by_cases hib : i < bLen
    · rw [if_pos (by omega), if_pos hib, Nat.add_sub_cancel_left]
      have hpt := hdisjB_pt i hib
      rw [hm7 _, if_neg (by rcases hpt with h | h <;> omega), hm6 _, if_neg (by rcases hpt with h | h <;> omega),
        hm5 _, if_neg (by rcases hpt with h | h <;> omega), hm04]
    · rw [if_neg (by omega), if_neg hib, hm7 _, if_pos (by omega)]
  have hstSlot : ∀ {off v : ℕ} {s : State} {ev : Expr}, ev.usesLt 100 = true →
      s.reg RZ = 0 → s.reg RTB = sb → ev.safe M s → ev.eval s = v → off < 6 →
      Runs M (hStore (eA (eR RTB) (eC off)) ev) s (ev.cost + 4) fun s' =>
        s'.mem = update s.mem (sb + off) v ∧ RE 100 s s' := fun {off v s ev} huv hz hsb' hse hve hoff => by
    refine Runs.weaken (rhT (M := M) (av := sb + off) (vv := v) (by simp) huv hz
      (by simp [hsb']; repeat' apply And.intro <;> omega) hse (by simp [hsb']) hve) (by simp; omega) (fun _ h => h)
  refine Runs.seq (rhT (M := M) (av := sb) (vv := bufA) (by simp) (by simp) hstd8.z
    (by simp [h08 RTB (by decide), hsb]; omega)
    (by simp [hr48 R4_A (by decide), ha4]; omega)
    (by simp [h08 RTB (by decide), hsb]) (by simp [hr48 R4_A (by decide), ha4])) ?_
  intro s9 ⟨hm9, hr9⟩
  refine Runs.seq (hstSlot (off := 1) (v := bufB) (by simp) (by rw [hr9 RZ (by decide), hstd8.z])
    (by rw [hr9 RTB (by decide), h08 RTB (by decide), hsb])
    (by simp [hr9 R4_B (by decide), hr48 R4_B (by decide), hb4]; omega)
    (by simp [hr9 R4_B (by decide), hr48 R4_B (by decide), hb4]) (by decide)) ?_
  intro s10 ⟨hm10, hr10⟩
  have hr810 := hr9.trans hr10
  refine Runs.seq (hstSlot (off := 2) (v := bufOut) (by simp) (by rw [hr810 RZ (by decide), hstd8.z])
    (by rw [hr810 RTB (by decide), h08 RTB (by decide), hsb])
    (by simp [hr810 R4O (by decide), hr48 R4O (by decide), ho4]; omega)
    (by simp [hr810 R4O (by decide), hr48 R4O (by decide), ho4]) (by decide)) ?_
  intro s11 ⟨hm11, hr11⟩
  have hr811 := hr810.trans hr11
  refine Runs.seq (hstSlot (off := 3) (v := L) (by simp) (by rw [hr811 RZ (by decide), hstd8.z])
    (by rw [hr811 RTB (by decide), h08 RTB (by decide), hsb])
    (by simp [hr811 R3_L (by decide), h08 R3_L (by decide), hL]; omega)
    (by simp [hr811 R3_L (by decide), h08 R3_L (by decide), hL, L]) (by decide)) ?_
  intro s12 ⟨hm12, hr12⟩
  have hr812 := hr811.trans hr12
  refine Runs.seq (hstSlot (off := 4) (v := bufWork) (by simp) (by rw [hr812 RZ (by decide), hstd8.z])
    (by rw [hr812 RTB (by decide), h08 RTB (by decide), hsb])
    (by simp [hr812 R4W (by decide), hr48 R4W (by decide), hw4]; omega)
    (by simp [hr812 R4W (by decide), hr48 R4W (by decide), hw4]) (by decide)) ?_
  intro s13 ⟨hm13, hr13⟩
  have hr813 := hr812.trans hr13
  refine Runs.seq (hstSlot (off := 5) (v := 0) (by simp) (by rw [hr813 RZ (by decide), hstd8.z])
    (by rw [hr813 RTB (by decide), h08 RTB (by decide), hsb])
    (by simp; omega) (by simp) (by decide)) ?_
  intro s14 ⟨hm14, hr14⟩
  have hr814 := hr813.trans hr14
  have h014 : RE 66 st s14 := h08.trans (RE.mono (by decide) hr814)
  have hspSet : Runs M (sConst R4_SP 1) s14 1 fun s15 =>
      s15.mem = s14.mem ∧ RE 65 st s15 ∧ s15.reg R4_SP = 1 := by
    refine ⟨_, 1, Eval.const R4_SP 1 s14, le_refl _, rfl,
      fun r h => by simp [update_of_ne (show r ≠ R4_SP by dsimp only [R4_SP]; omega), h014 r (by omega)],
      by simp [Nat.mod_eq_of_lt (by omega : 1 < M)]⟩
  refine Runs.seq hspSet ?_
  intro s15 ⟨hm15, hr15, hsp15⟩
  have hm15_eq : ∀ a, a < sb ∨ sb + 6 ≤ a → s15.mem a = s8.mem a := fun a ha' => by
    rw [hm15, hm14, hm13, hm12, hm11, hm10, hm9]
    simp only [update_of_ne (show a ≠ sb + 5 by omega), update_of_ne (show a ≠ sb + 4 by omega),
      update_of_ne (show a ≠ sb + 3 by omega), update_of_ne (show a ≠ sb + 2 by omega),
      update_of_ne (show a ≠ sb + 1 by omega), update_of_ne (show a ≠ sb by omega)]
  have hfr15 : HTF s15.mem sb 1 bufA bufB bufOut (3 ^ k) bufWork 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm15, hm14, hm13, hm12, hm11, hm10, hm9]; simp [update_of_ne (by omega : sb ≠ sb + 5),
        update_of_ne (by omega : sb ≠ sb + 4), update_of_ne (by omega : sb ≠ sb + 3),
        update_of_ne (by omega : sb ≠ sb + 2), update_of_ne (by omega : sb ≠ sb + 1)]
    · rw [hm15, hm14, hm13, hm12, hm11, hm10]; simp [update_of_ne (by omega : sb + 1 ≠ sb + 5),
        update_of_ne (by omega : sb + 1 ≠ sb + 4), update_of_ne (by omega : sb + 1 ≠ sb + 3),
        update_of_ne (by omega : sb + 1 ≠ sb + 2)]
    · rw [hm15, hm14, hm13, hm12, hm11]; simp [update_of_ne (by omega : sb + 2 ≠ sb + 5),
        update_of_ne (by omega : sb + 2 ≠ sb + 4), update_of_ne (by omega : sb + 2 ≠ sb + 3)]
    · rw [hm15, hm14, hm13, hm12]; simp [update_of_ne (by omega : sb + 3 ≠ sb + 5),
        update_of_ne (by omega : sb + 3 ≠ sb + 4), L]
    · rw [hm15, hm14, hm13]; simp [update_of_ne (by omega : sb + 4 ≠ sb + 5)]
    · rw [hm15, hm14]; simp
  have hvA15 : VL B s15.mem bufA L := fun i hi => by
    rw [hm15_eq _ (Or.inr (by omega)), hm8_A i hi]
    split_ifs with hia
    · exact hva i hia
    · omega
  have hvB15 : VL B s15.mem bufB L := fun i hi => by
    rw [hm15_eq _ (Or.inr (by omega)), hm8_B i hi]
    split_ifs with hib
    · exact hvb i hib
    · omega
  have hvalA15 : oL B s15.mem bufA L = oL B st.mem aPtr aLen := by
    rw [oLZT hla_le (fun i h1 h2 => by rw [hm15_eq _ (Or.inr (by omega)), hm8_A i h2]; simp [show ¬ i < aLen by omega])]
    exact oLCS (fun i hi => by rw [hm15_eq _ (Or.inr (by omega)), hm8_A i (by omega)]; simp [hi])
  have hvalB15 : oL B s15.mem bufB L = oL B st.mem bPtr bLen := by
    rw [oLZT hlb_le (fun i h1 h2 => by rw [hm15_eq _ (Or.inr (by omega)), hm8_B i h2]; simp [show ¬ i < bLen by omega])]
    exact oLCS (fun i hi => by rw [hm15_eq _ (Or.inr (by omega)), hm8_B i (by omega)]; simp [hi])
  refine eval_toomLoop_cps k hB (by decide) (hr15.std (by decide) hstd)
    (by rw [hr15 RTB (by decide), hsb]) hsp15 hfr15
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
    hvA15 hvB15 hM (by omega) ?_
  intro s16 ⟨hr16, hsp16, hm16, hvd16, hval16⟩
  have h016 := hr15.trans hr16
  have hstd16 := h016.std (by decide) hstd
  refine runs_whileLT_done (by rw [hstd16.z, hsp16]) ?_
  refine ⟨h016, fun a ha' => ?_, ?_, ?_⟩
  · rw [hm16 a (by omega) (by omega) (by omega), hm15_eq a (by omega), hm8_out a (by omega)]
  · simpa [bufOut, bufB, bufA, show sb + 8 * L + 8 + L + L = sb + 10 * L + 8 by omega] using hvd16
  · rw [show sb + 10 * L + 8 = bufOut by omega, hval16, hvalA15, hvalB15]
def biMulTopStmt : Stmt :=
  stmts [
    hSet R3_T (eR R_IN_LA),
    .ifLT R3_T R_IN_LB (hSet R3_T (eR R_IN_LB)) .nop,
    pow3CeilStmt R3_T R3_L,
    hSet R3_A (eR R_IN_A),
    hSet R3_LA (eR R_IN_LA),
    hSet R3_B (eR R_IN_B),
    hSet R3_LB (eR R_IN_LB),
    bMTS,
    hSet R3_T (eA (eA (eR RTB) (eM (eC 10) (eR R3_L))) (eC 8)),
    hSet R3_LA (eA (eR R_IN_LA) (eR R_IN_LB)),
    bCS R3_T R_IN_O R3_LA
  ]
lemma eval_biMulTopStmt {M B sb a la b lb o : ℕ} {st : State}
    (hB : 32 ≤ B) (hM4 : B ^ 4 + 1000 < M) (hstd : SR B st)
    (hsb : st.reg RTB = sb)
    (ha : st.reg R_IN_A = a) (hla : st.reg R_IN_LA = la)
    (hb : st.reg R_IN_B = b) (hlb : st.reg R_IN_LB = lb) (ho : st.reg R_IN_O = o)
    (hva : VL B st.mem a la) (hvb : VL B st.mem b lb)
    (hdisjA : sb + (40 * 3 ^ p3C (max la lb) + 220) ≤ a ∨ a + la ≤ sb)
    (hdisjB : sb + (40 * 3 ^ p3C (max la lb) + 220) ≤ b ∨ b + lb ≤ sb)
    (hdisjO : sb + (40 * 3 ^ p3C (max la lb) + 220) ≤ o ∨ o + (la + lb) ≤ sb)
    (hM_a : a + la + 100 < M) (hM_b : b + lb + 100 < M)
    (hM_o : o + (la + lb) + 100 < M)
    (hM_sb : sb + (40 * 3 ^ p3C (max la lb) + 220) + 100 < M) :
    let k := p3C (max la lb)
    let sz := 40 * 3 ^ k + 220
    Runs M biMulTopStmt st (5300 * 5 ^ k) fun st' =>
      RE 52 st st' ∧
      (∀ x, (x < o ∨ o + (la + lb) ≤ x) → (x < sb ∨ sb + sz ≤ x) → st'.mem x = st.mem x) ∧
      VL B st'.mem o (la + lb) ∧
      oL B st'.mem o (la + lb) = oL B st.mem a la * oL B st.mem b lb := by
  set k := p3C (max la lb)
  set L := 3 ^ k
  set sz := 40 * L + 220
  have hmax_le : max la lb ≤ L := le_three_pow_ceilExp (max la lb)
  have hk_le : k ≤ L := nat_le_three_pow k
  have h3_5 : L ≤ 5 ^ k := three_pow_le_five_pow k
  have hL_pos : 1 ≤ L := Nat.one_le_pow k 3 (by decide)
  have hM2 : B * B + 100 * B + 200 < M := B4_implies_toomM hB hM4
  have hdisjA' : sb + 39 * L + 8 ≤ a ∨ a + la ≤ sb := hdisjA.imp (fun h => by omega) id
  have hdisjB' : sb + 39 * L + 8 ≤ b ∨ b + lb ≤ sb := hdisjB.imp (fun h => by omega) id
  have hdisjO_buf : sb + 10 * L + 8 + (la + lb) ≤ o ∨ o + (la + lb) ≤ sb + 10 * L + 8 :=
    hdisjO.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
  clear hdisjA hdisjB hdisjO
  have htot : 2 + (4 + ((3 * k + 3) + (2 + (2 + (2 + (2 + (5000 * 5 ^ k + (8 + (4 + (12 * (la + lb) + 4)))))))))) ≤
      5300 * 5 ^ k := by omega
  unfold biMulTopStmt; dsimp only [stmts]
  refine Runs.weaken ?_ htot (fun _ h => h)
  refine Runs.seq (rhS (M := M) (dst := R3_T) (v := la) (by decide) (by simp) hstd.z
    (by simp [hla]; omega) (by simp [hla]) (by omega)) ?_
  intro s1 ⟨hm1, ht1, hr1⟩
  have h01 : RE 52 st s1 := fun r h => hr1 r (by omega) (by dsimp only [R3_T]; omega)
  have hmax_step : Runs M (.ifLT R3_T R_IN_LB (hSet R3_T (eR R_IN_LB)) .nop) s1 4 fun s2 =>
      s2.mem = st.mem ∧ RE 52 st s2 ∧ s2.reg R3_T = max la lb := by
    by_cases hlt : la < lb
    · have hlt' : s1.reg R3_T < s1.reg R_IN_LB := by rw [ht1, h01 R_IN_LB (by decide), hlb]; exact hlt
      obtain ⟨s2, t2, he2, ht2, hm2, hd2, hr2⟩ := rhS (M := M) (dst := R3_T) (e := eR R_IN_LB) (v := lb) (st := s1)
        (by decide) (by simp) (by rw [h01 RZ (by decide), hstd.z])
        (by simp [h01 R_IN_LB (by decide), hlb]; omega) (by simp [h01 R_IN_LB (by decide), hlb]) (by omega)
      refine ⟨s2, 1 + t2, Eval.ifLT_true hlt' he2, by dsimp [Expr.cost, eR] at ht2; omega, hm2.trans hm1,
        h01.trans (fun r h => hr2 r (by omega) (by dsimp only [R3_T]; omega)), by rw [hd2]; omega⟩
    · have hge' : ¬ (s1.reg R3_T < s1.reg R_IN_LB) := by rw [ht1, h01 R_IN_LB (by decide), hlb]; omega
      exact ⟨s1, 2, Eval.ifLT_false hge' (Eval.nop s1), by omega, hm1, h01, by rw [ht1]; omega⟩
  refine Runs.seq hmax_step ?_
  intro s2 ⟨hm2, h02, ht2⟩
  refine Runs.seq (eval_pow3CeilStmt (M := M) (s := max la lb) (by decide) (by decide) (by omega) (by change L < M; omega)
    ht2 (by rw [h02 RTH (by decide), hstd.three])) ?_
  intro s3 ⟨hm3, hL3, hr3⟩
  have h03 : RE 52 st s3 := h02.trans (fun r h => hr3 r (by dsimp only [R3_L]; omega))
  have hm03 : s3.mem = st.mem := hm3.trans hm2
  refine Runs.seq (rhS (M := M) (dst := R3_A) (v := a) (by decide) (by simp)
    (by rw [h03 RZ (by decide), hstd.z]) (by simp [h03 R_IN_A (by decide), ha]; omega)
    (by simp [h03 R_IN_A (by decide), ha]) (by omega)) ?_
  intro s4 ⟨hm4, ha4, hr4⟩
  have h04 : RE 52 st s4 := h03.trans (fun r h => hr4 r (by omega) (by dsimp only [R3_A]; omega))
  refine Runs.seq (rhS (M := M) (dst := R3_LA) (v := la) (by decide) (by simp)
    (by rw [h04 RZ (by decide), hstd.z]) (by simp [h04 R_IN_LA (by decide), hla]; omega)
    (by simp [h04 R_IN_LA (by decide), hla]) (by omega)) ?_
  intro s5 ⟨hm5, hla5, hr5⟩
  have h05 : RE 52 st s5 := h04.trans (fun r h => hr5 r (by omega) (by dsimp only [R3_LA]; omega))
  refine Runs.seq (rhS (M := M) (dst := R3_B) (v := b) (by decide) (by simp)
    (by rw [h05 RZ (by decide), hstd.z]) (by simp [h05 R_IN_B (by decide), hb]; omega)
    (by simp [h05 R_IN_B (by decide), hb]) (by omega)) ?_
  intro s6 ⟨hm6, hb6, hr6⟩
  have h06 : RE 52 st s6 := h05.trans (fun r h => hr6 r (by omega) (by dsimp only [R3_B]; omega))
  refine Runs.seq (rhS (M := M) (dst := R3_LB) (v := lb) (by decide) (by simp)
    (by rw [h06 RZ (by decide), hstd.z]) (by simp [h06 R_IN_LB (by decide), hlb]; omega)
    (by simp [h06 R_IN_LB (by decide), hlb]) (by omega)) ?_
  intro s7 ⟨hm7, hlb7, hr7⟩
  have h07 : RE 52 st s7 := h06.trans (fun r h => hr7 r (by omega) (by dsimp only [R3_LB]; omega))
  have hm07 : s7.mem = st.mem := by rw [hm7, hm6, hm5, hm4, hm03]
  have hL7 : s7.reg R3_L = L := by
    rw [hr7 R3_L (by decide) (by decide), hr6 R3_L (by decide) (by decide),
      hr5 R3_L (by decide) (by decide), hr4 R3_L (by decide) (by decide), hL3]
  have ha7 : s7.reg R3_A = a := by
    rw [hr7 R3_A (by decide) (by decide), hr6 R3_A (by decide) (by decide), hr5 R3_A (by decide) (by decide), ha4]
  have hla7 : s7.reg R3_LA = la := by
    rw [hr7 R3_LA (by decide) (by decide), hr6 R3_LA (by decide) (by decide), hla5]
  have hb7 : s7.reg R3_B = b := by rw [hr7 R3_B (by decide) (by decide), hb6]
  refine Runs.seq (ebMT (M := M) hB (h07.std (by decide) hstd)
    (by rw [h07 RTB (by decide), hsb]) hL7 ha7 hla7 hb7 hlb7
    (by omega) (by omega) hdisjA' hdisjB' (by rw [hm07]; exact hva) (by rw [hm07]; exact hvb)
    hM2 (by omega) (by omega) (by omega)) ?_
  intro s8 ⟨hr8, hm8, hvd8, hval8⟩
  rw [hm07] at hval8
  have h08 : RE 52 st s8 := h07.trans (RE.mono (by decide) hr8)
  have hL8 : s8.reg R3_L = L := by rw [hr8 R3_L (by decide), hL7]
  refine Runs.seq (rhS (M := M) (dst := R3_T) (e := eA (eA (eR RTB) (eM (eC 10) (eR R3_L))) (eC 8)) (v := sb + 10 * L + 8) (by decide) (by simp)
    (by rw [h08 RZ (by decide), hstd.z])
    (by simp [h08 RTB (by decide), hsb, hL8]; repeat' apply And.intro <;> omega)
    (by simp [h08 RTB (by decide), hsb, hL8]) (by omega)) ?_
  intro s9 ⟨hm9, ht9, hr9⟩
  have h09 : RE 52 st s9 := h08.trans (fun r h => hr9 r (by omega) (by dsimp only [R3_T]; omega))
  refine Runs.seq (rhS (M := M) (dst := R3_LA) (e := eA (eR R_IN_LA) (eR R_IN_LB)) (v := la + lb) (by decide) (by simp)
    (by rw [h09 RZ (by decide), hstd.z])
    (by simp [h09 R_IN_LA (by decide), hla, h09 R_IN_LB (by decide), hlb]; repeat' apply And.intro <;> omega)
    (by simp [h09 R_IN_LA (by decide), hla, h09 R_IN_LB (by decide), hlb]) (by omega)) ?_
  intro s10 ⟨hm10, hla10, hr10⟩
  have h010 : RE 52 st s10 := h09.trans (fun r h => hr10 r (by omega) (by dsimp only [R3_LA]; omega))
  have hstd10 := h010.std (by decide) hstd
  have ht10 : s10.reg R3_T = sb + 10 * L + 8 := by rw [hr10 R3_T (by decide) (by decide), ht9]
  obtain ⟨s11, t11, he11, ht11, hr11, hm11⟩ := ebCS (M := M) (srcReg := R3_T) (dstReg := R_IN_O) (lenReg := R3_LA)
    (by decide) (by decide) (by decide) hstd10.z hstd10.one ht10 (by rw [h010 R_IN_O (by decide), ho]) hla10 hdisjO_buf (by omega)
  refine ⟨s11, t11, he11, ht11, h010.trans (RE.mono (by decide) hr11), ?_, ?_, ?_⟩
  · intro x hxo hxsb
    rw [hm11 x]
    simp only [show ¬ (o ≤ x ∧ x < o + (la + lb)) by omega, and_self, ↓reduceIte, hm10, hm9,
      hm8 x (by omega), hm07]
  · intro i hi
    rw [hm11 (o + i)]
    simp only [show o ≤ o + i ∧ o + i < o + (la + lb) by omega, and_self, ↓reduceIte, Nat.add_sub_cancel_left, hm10, hm9]
    exact hvd8 i (by omega)
  · have hprod_lt : oL B st.mem a la * oL B st.mem b lb < B ^ (la + lb) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt (oLL (by omega) hva) (oLL (by omega) hvb)
    have htrunc := oLTL (by omega : la + lb ≤ 2 * L) (hval8.symm ▸ hprod_lt)
    rw [← hval8, ← htrunc]
    apply oLCS
    intro i hi
    rw [hm11 (o + i), if_pos (by omega), Nat.add_sub_cancel_left, hm10, hm9]
def runZeroStmt (edst elen : Expr) : Stmt :=
  stmts [hSet R3_A edst, hSet R3_LA elen, bZS R3_A R3_LA]
def runCopyStmt (esrc edst elen : Expr) : Stmt :=
  stmts [hSet R3_A esrc, hSet R3_B edst, hSet R3_LA elen, bCS R3_A R3_B R3_LA]
def runSubInplaceStmt (edst esub elen : Expr) : Stmt :=
  stmts [hSet R3_A edst, hSet R3_B esub, hSet R3_LA elen, biSubStmt R3_A R3_B R3_A R3_LA]
def callMulStmt (ea ela eb elb : Expr) : Stmt :=
  stmts [hSet R3_A ea, hSet R3_LA ela, hSet R3_B eb, hSet R3_LB elb, bMTS]
lemma eval_runZeroStmt {M dst len : ℕ} {edst elen : Expr} {st : State}
    (hud : edst.usesLt 60 = true) (hul : elen.usesLt 60 = true)
    (hcd : edst.cost ≤ 12) (hcl : elen.cost ≤ 12)
    (hz : st.reg RZ = 0) (hone : st.reg RO = 1)
    (hsd : edst.safe M st) (hsl : elen.safe M st)
    (hvd : edst.eval st = dst) (hvl : elen.eval st = len)
    (hM : dst + len + 2 < M) :
    Runs M (runZeroStmt edst elen) st (8 * len + 30) fun st' =>
      RE 60 st st' ∧
      (∀ a, st'.mem a = if dst ≤ a ∧ a < dst + len then 0 else st.mem a) := by
  unfold runZeroStmt; dsimp only [stmts]
  refine Runs.weaken (T := (edst.cost + 1) + ((elen.cost + 1) + (8 * len + 4))) ?_ (by omega) (fun _ h => h)
  refine Runs.seq (rhS (M := M) (dst := R3_A) (e := edst) (v := dst) (by decide)
    (Expr.usesLt_mono (by decide) hud) hz hsd hvd (by omega)) ?_
  intro s1 ⟨hm1, hd1, hr1⟩
  have h01 : RE 60 st s1 := fun r h => hr1 r (by omega) (by dsimp only [R3_A]; omega)
  refine Runs.seq (rhS (M := M) (dst := R3_LA) (e := elen) (v := len) (by decide)
    (Expr.usesLt_mono (by decide) hul) (by rw [h01 RZ (by decide), hz])
    (Expr.safe_congr hul (fun r h => (h01 r h).symm) hm1.symm hsl) ((Expr.eval_congr hul h01 hm1).trans hvl) (by omega)) ?_
  intro s2 ⟨hm2, hl2, hr2⟩
  have h02 : RE 60 st s2 := h01.trans (fun r h => hr2 r (by omega) (by dsimp only [R3_LA]; omega))
  obtain ⟨s3, t3, he3, ht3, hr3, hm3⟩ := ebZS (M := M) (ptrReg := R3_A) (lenReg := R3_LA) (by decide) (by decide)
    (by rw [h02 RZ (by decide), hz]) (by rw [h02 RO (by decide), hone])
    (by rw [hr2 R3_A (by decide) (by decide), hd1]) hl2 (by omega)
  exact ⟨s3, t3, he3, ht3, h02.trans (RE.mono (by decide) hr3), fun a => by rw [hm3 a, hm2, hm1]⟩
lemma eval_runCopyStmt {M src dst len : ℕ} {esrc edst elen : Expr} {st : State}
    (hus : esrc.usesLt 60 = true) (hud : edst.usesLt 60 = true) (hul : elen.usesLt 60 = true)
    (hcs : esrc.cost ≤ 12) (hcd : edst.cost ≤ 12) (hcl : elen.cost ≤ 12)
    (hz : st.reg RZ = 0) (hone : st.reg RO = 1)
    (hss : esrc.safe M st) (hsd : edst.safe M st) (hsl : elen.safe M st)
    (hvs : esrc.eval st = src) (hvd : edst.eval st = dst) (hvl : elen.eval st = len)
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src)
    (hM : max (src + len) (dst + len) + 2 < M) :
    Runs M (runCopyStmt esrc edst elen) st (12 * len + 45) fun st' =>
      RE 60 st st' ∧
      (∀ a, st'.mem a = if dst ≤ a ∧ a < dst + len then st.mem (src + (a - dst)) else st.mem a) := by
  unfold runCopyStmt; dsimp only [stmts]
  refine Runs.weaken (T := (esrc.cost + 1) + ((edst.cost + 1) + ((elen.cost + 1) + (12 * len + 4)))) ?_ (by omega) (fun _ h => h)
  refine Runs.seq (rhS (M := M) (dst := R3_A) (e := esrc) (v := src) (by decide)
    (Expr.usesLt_mono (by decide) hus) hz hss hvs (by omega)) ?_
  intro s1 ⟨hm1, hs1, hr1⟩
  have h01 : RE 60 st s1 := fun r h => hr1 r (by omega) (by dsimp only [R3_A]; omega)
  refine Runs.seq (rhS (M := M) (dst := R3_B) (e := edst) (v := dst) (by decide)
    (Expr.usesLt_mono (by decide) hud) (by rw [h01 RZ (by decide), hz])
    (Expr.safe_congr hud (fun r h => (h01 r h).symm) hm1.symm hsd) ((Expr.eval_congr hud h01 hm1).trans hvd) (by omega)) ?_
  intro s2 ⟨hm2, hd2, hr2⟩
  have h02 : RE 60 st s2 := h01.trans (fun r h => hr2 r (by omega) (by dsimp only [R3_B]; omega))
  have hm02 : s2.mem = st.mem := hm2.trans hm1
  refine Runs.seq (rhS (M := M) (dst := R3_LA) (e := elen) (v := len) (by decide)
    (Expr.usesLt_mono (by decide) hul) (by rw [h02 RZ (by decide), hz])
    (Expr.safe_congr hul (fun r h => (h02 r h).symm) hm02.symm hsl) ((Expr.eval_congr hul h02 hm02).trans hvl) (by omega)) ?_
  intro s3 ⟨hm3, hl3, hr3⟩
  have h03 : RE 60 st s3 := h02.trans (fun r h => hr3 r (by omega) (by dsimp only [R3_LA]; omega))
  have hm03 : s3.mem = st.mem := hm3.trans hm02
  obtain ⟨s4, t4, he4, ht4, hr4, hm4⟩ := ebCS (M := M) (srcReg := R3_A) (dstReg := R3_B) (lenReg := R3_LA)
    (by decide) (by decide) (by decide)
    (by rw [h03 RZ (by decide), hz]) (by rw [h03 RO (by decide), hone])
    (by rw [hr3 R3_A (by decide) (by decide), hr2 R3_A (by decide) (by decide), hs1])
    (by rw [hr3 R3_B (by decide) (by decide), hd2]) hl3 hdisj (by omega)
  exact ⟨s4, t4, he4, ht4, h03.trans (RE.mono (by decide) hr4), fun a => by rw [hm4 a, hm03]⟩
lemma erSI {M B dst sub len : ℕ} {edst esub elen : Expr} {st : State}
    (hB : 2 ≤ B) (hud : edst.usesLt 60 = true) (hus : esub.usesLt 60 = true) (hul : elen.usesLt 60 = true)
    (hcd : edst.cost ≤ 12) (hcs : esub.cost ≤ 12) (hcl : elen.cost ≤ 12)
    (hstd : SR B st)
    (hsd : edst.safe M st) (hss : esub.safe M st) (hsl : elen.safe M st)
    (hvd : edst.eval st = dst) (hvs : esub.eval st = sub) (hvl : elen.eval st = len)
    (hdisj : sub = dst ∨ sub + len ≤ dst ∨ dst + len ≤ sub)
    (hv_dst : VL B st.mem dst len) (hv_sub : VL B st.mem sub len)
    (hle : oL B st.mem sub len ≤ oL B st.mem dst len)
    (hM : 2 * B + 2 < M) (haddrM : max (dst + len) (sub + len) + 2 < M) :
    Runs M (runSubInplaceStmt edst esub elen) st (32 * len + 45) fun st' =>
      RE 60 st st' ∧
      ME dst (dst + len) st st' ∧
      VL B st'.mem dst len ∧
      oL B st'.mem dst len = oL B st.mem dst len - oL B st.mem sub len := by
  unfold runSubInplaceStmt; dsimp only [stmts]
  refine Runs.weaken (T := (edst.cost + 1) + ((esub.cost + 1) + ((elen.cost + 1) + (32 * len + 6)))) ?_ (by omega) (fun _ h => h)
  refine Runs.seq (rhS (M := M) (dst := R3_A) (e := edst) (v := dst) (by decide)
    (Expr.usesLt_mono (by decide) hud) hstd.z hsd hvd (by omega)) ?_
  intro s1 ⟨hm1, hd1, hr1⟩
  have h01 : RE 60 st s1 := fun r h => hr1 r (by omega) (by dsimp only [R3_A]; omega)
  refine Runs.seq (rhS (M := M) (dst := R3_B) (e := esub) (v := sub) (by decide)
    (Expr.usesLt_mono (by decide) hus) (by rw [h01 RZ (by decide), hstd.z])
    (Expr.safe_congr hus (fun r h => (h01 r h).symm) hm1.symm hss) ((Expr.eval_congr hus h01 hm1).trans hvs) (by omega)) ?_
  intro s2 ⟨hm2, hs2, hr2⟩
  have h02 : RE 60 st s2 := h01.trans (fun r h => hr2 r (by omega) (by dsimp only [R3_B]; omega))
  have hm02 : s2.mem = st.mem := hm2.trans hm1
  refine Runs.seq (rhS (M := M) (dst := R3_LA) (e := elen) (v := len) (by decide)
    (Expr.usesLt_mono (by decide) hul) (by rw [h02 RZ (by decide), hstd.z])
    (Expr.safe_congr hul (fun r h => (h02 r h).symm) hm02.symm hsl) ((Expr.eval_congr hul h02 hm02).trans hvl) (by omega)) ?_
  intro s3 ⟨hm3, hl3, hr3⟩
  have h03 : RE 60 st s3 := h02.trans (fun r h => hr3 r (by omega) (by dsimp only [R3_LA]; omega))
  have hm03 : s3.mem = st.mem := hm3.trans hm02
  have hstd3 := h03.std (by decide) hstd
  obtain ⟨s4, t4, he4, ht4, hr4, hm4, hvd4, hval4⟩ := eval_biSubStmt (M := M) (B := B)
    (aReg := R3_A) (bReg := R3_B) (dstReg := R3_A) (lenReg := R3_LA) hB
    (by decide) (by decide) (by decide) (by decide) hstd3.z hstd3.one hstd3.base
    (by rw [hr3 R3_A (by decide) (by decide), hr2 R3_A (by decide) (by decide), hd1])
    (by rw [hr3 R3_B (by decide) (by decide), hs2])
    (by rw [hr3 R3_A (by decide) (by decide), hr2 R3_A (by decide) (by decide), hd1]) hl3
    (Or.inl rfl) hdisj (by rw [hm03]; exact hv_dst) (by rw [hm03]; exact hv_sub)
    (by rw [hm03]; exact hle) hM (by omega)
  exact ⟨s4, t4, he4, ht4, h03.trans (RE.mono (by decide) hr4),
    fun a ha => by rw [hm4 a ha, hm03], hvd4, by rw [hm03] at hval4; exact hval4⟩
lemma eval_callMulStmt {M B sb k aPtr aLen bPtr bLen : ℕ} {ea ela eb elb : Expr} {st : State}
    (hB : 32 ≤ B) (hstd : SR B st)
    (hua : ea.usesLt 60 = true) (hula : ela.usesLt 60 = true) (hub : eb.usesLt 60 = true) (hulb : elb.usesLt 60 = true)
    (hca : ea.cost ≤ 12) (hcla : ela.cost ≤ 12) (hcb : eb.cost ≤ 12) (hclb : elb.cost ≤ 12)
    (hsb : st.reg RTB = sb) (hL : st.reg R3_L = 3 ^ k)
    (hsa : ea.safe M st) (hsla : ela.safe M st) (hsb' : eb.safe M st) (hslb : elb.safe M st)
    (hva_e : ea.eval st = aPtr) (hvla_e : ela.eval st = aLen) (hvb_e : eb.eval st = bPtr) (hvlb_e : elb.eval st = bLen)
    (hla_le : aLen ≤ 3 ^ k) (hlb_le : bLen ≤ 3 ^ k)
    (hdisjA : sb + 39 * 3 ^ k + 8 ≤ aPtr ∨ aPtr + aLen ≤ sb)
    (hdisjB : sb + 39 * 3 ^ k + 8 ≤ bPtr ∨ bPtr + bLen ≤ sb)
    (hva : VL B st.mem aPtr aLen) (hvb : VL B st.mem bPtr bLen)
    (hM : B * B + 100 * B + 200 < M)
    (hM_sb : sb + 39 * 3 ^ k + 20 < M)
    (hM_a : aPtr + aLen + 2 < M) (hM_b : bPtr + bLen + 2 < M) :
    let L := 3 ^ k
    Runs M (callMulStmt ea ela eb elb) st (5000 * 5 ^ k + 60) fun st' =>
      RE 60 st st' ∧
      ME sb (sb + 39 * L + 8) st st' ∧
      VL B st'.mem (sb + 10 * L + 8) (2 * L) ∧
      oL B st'.mem (sb + 10 * L + 8) (2 * L) =
        oL B st.mem aPtr aLen * oL B st.mem bPtr bLen := by
  unfold callMulStmt; dsimp only [stmts]
  refine Runs.weaken (T := (ea.cost + 1) + ((ela.cost + 1) + ((eb.cost + 1) + ((elb.cost + 1) + 5000 * 5 ^ k))))
    ?_ (by omega) (fun _ h => h)
  refine Runs.seq (rhS (M := M) (dst := R3_A) (e := ea) (v := aPtr) (by decide)
    (Expr.usesLt_mono (by decide) hua) hstd.z hsa hva_e (by omega)) ?_
  intro s1 ⟨hm1, ha1, hr1⟩
  have h01 : RE 60 st s1 := fun r h => hr1 r (by omega) (by dsimp only [R3_A]; omega)
  refine Runs.seq (rhS (M := M) (dst := R3_LA) (e := ela) (v := aLen) (by decide)
    (Expr.usesLt_mono (by decide) hula) (by rw [h01 RZ (by decide), hstd.z])
    (Expr.safe_congr hula (fun r h => (h01 r h).symm) hm1.symm hsla) ((Expr.eval_congr hula h01 hm1).trans hvla_e) (by omega)) ?_
  intro s2 ⟨hm2, hla2, hr2⟩
  have h02 : RE 60 st s2 := h01.trans (fun r h => hr2 r (by omega) (by dsimp only [R3_LA]; omega))
  have hm02 : s2.mem = st.mem := hm2.trans hm1
  refine Runs.seq (rhS (M := M) (dst := R3_B) (e := eb) (v := bPtr) (by decide)
    (Expr.usesLt_mono (by decide) hub) (by rw [h02 RZ (by decide), hstd.z])
    (Expr.safe_congr hub (fun r h => (h02 r h).symm) hm02.symm hsb') ((Expr.eval_congr hub h02 hm02).trans hvb_e) (by omega)) ?_
  intro s3 ⟨hm3, hb3, hr3⟩
  have h03 : RE 60 st s3 := h02.trans (fun r h => hr3 r (by omega) (by dsimp only [R3_B]; omega))
  have hm03 : s3.mem = st.mem := hm3.trans hm02
  refine Runs.seq (rhS (M := M) (dst := R3_LB) (e := elb) (v := bLen) (by decide)
    (Expr.usesLt_mono (by decide) hulb) (by rw [h03 RZ (by decide), hstd.z])
    (Expr.safe_congr hulb (fun r h => (h03 r h).symm) hm03.symm hslb) ((Expr.eval_congr hulb h03 hm03).trans hvlb_e) (by omega)) ?_
  intro s4 ⟨hm4, hlb4, hr4⟩
  have h04 : RE 60 st s4 := h03.trans (fun r h => hr4 r (by omega) (by dsimp only [R3_LB]; omega))
  have hm04 : s4.mem = st.mem := hm4.trans hm03
  refine Runs.weaken (ebMT (M := M) (k := k) hB (h04.std (by decide) hstd)
    (by rw [h04 RTB (by decide), hsb]) (by rw [h04 R3_L (by decide), hL])
    (by rw [hr4 R3_A (by decide) (by decide), hr3 R3_A (by decide) (by decide), hr2 R3_A (by decide) (by decide), ha1])
    (by rw [hr4 R3_LA (by decide) (by decide), hr3 R3_LA (by decide) (by decide), hla2])
    (by rw [hr4 R3_B (by decide) (by decide), hb3]) hlb4
    hla_le hlb_le hdisjA hdisjB (by rw [hm04]; exact hva) (by rw [hm04]; exact hvb)
    hM hM_sb hM_a hM_b) (le_refl _) ?_
  intro s5 ⟨hr5, hm5, hvd5, hval5⟩
  exact ⟨h04.trans (RE.mono (by decide) hr5), fun a ha => by rw [hm5 a ha, hm04], hvd5, by rw [hm04] at hval5; exact hval5⟩
def biAdjustStmt (incR : Bool) (rBufExpr rLenExpr : Expr) : Stmt :=
  stmts [
    if incR then stmts [hSet R3_T rBufExpr, hSet R3_LB rLenExpr] else .nop,
    hSet R3_A (eA (eR R3B) (eM (eC 6) (eR R3L))),
    hSet R3_B (eR R3B),
    hSet R3_LA (eA (eR R3D) (eC 1)),
    bKS R3_A R3_B R3_LA R3C,
    .ifLT R3C RO
      (stmts [
        biSubStmt R3_A R3_B R3_A R3_LA,
        if incR then biAddWordStmt R3_T RZ R3_LB RO else .nop
      ])
      .nop
  ]
lemma ebAS {M B base Ld dlen rBuf rLen : ℕ} {incR : Bool} {rBufExpr rLenExpr : Expr} {st : State}
    (hB : 32 ≤ B) (hstd : SR B st)
    (hbase : st.reg R3B = base) (hLd : st.reg R3L = Ld) (hdlen : st.reg R3D = dlen)
    (hdlen_le : dlen ≤ Ld) (hLd_pos : 3 ≤ Ld)
    (hu_rb : rBufExpr.usesLt 59 = true) (hu_rl : rLenExpr.usesLt 59 = true)
    (hc_rb : rBufExpr.cost ≤ 12) (hc_rl : rLenExpr.cost ≤ 12)
    (hs_rb : incR = true → rBufExpr.safe M st) (hs_rl : incR = true → rLenExpr.safe M st)
    (hv_rb : incR = true → rBufExpr.eval st = rBuf) (hv_rl : incR = true → rLenExpr.eval st = rLen)
    (hdisjR : incR = true → rBuf + rLen ≤ base + 6 * Ld ∨ base + 6 * Ld + (dlen + 1) ≤ rBuf)
    (hvTmp : VL B st.mem (base + 6 * Ld) (dlen + 1))
    (hvD : VL B st.mem base (dlen + 1))
    (hD0 : st.mem (base + dlen) = 0)
    (hE_lt : oL B st.mem (base + 6 * Ld) (dlen + 1) < 2 * oL B st.mem base dlen)
    (hvR : incR = true → VL B st.mem rBuf rLen)
    (hR_noovf : incR = true → oL B st.mem rBuf rLen + 1 < B ^ rLen)
    (hM : 2 * B + 20 < M)
    (haddrM : max (base + 13 * Ld) (if incR then rBuf + rLen else 0) + 10 < M) :
    let E0 := oL B st.mem (base + 6 * Ld) (dlen + 1)
    let D := oL B st.mem base dlen
    Runs M (biAdjustStmt incR rBufExpr rLenExpr) st (60 * Ld + (if incR then 26 * rLen else 0) + 120) fun st' =>
      RE 59 st st' ∧
      (∀ a, (a < base + 6 * Ld ∨ base + 6 * Ld + (dlen + 1) ≤ a) →
        (incR = true → a < rBuf ∨ rBuf + rLen ≤ a) → st'.mem a = st.mem a) ∧
      VL B st'.mem (base + 6 * Ld) dlen ∧
      oL B st'.mem (base + 6 * Ld) dlen = (if E0 < D then E0 else E0 - D) ∧
      (incR = true → VL B st'.mem rBuf rLen ∧
        oL B st'.mem rBuf rLen = if E0 < D then oL B st.mem rBuf rLen else oL B st.mem rBuf rLen + 1) := by
  set bufTmp := base + 6 * Ld
  set D := oL B st.mem base dlen
  set E0 := oL B st.mem bufTmp (dlen + 1)
  have hD_eq : oL B st.mem base (dlen + 1) = D := by
    rw [oLS, hD0, zero_mul, Nat.add_zero]
  have hD_lt : D < B ^ dlen := oLL (by omega) (fun i hi => hvD i (by omega))
  unfold biAdjustStmt; dsimp only [stmts]
  refine Runs.weaken (T := (if incR then (rBufExpr.cost + 1) + (rLenExpr.cost + 1) else 0) +
      (6 + (2 + (4 + ((20 * (dlen + 1) + 6) + (1 + ((32 * (dlen + 1) + 6) +
      (if incR then 26 * rLen + 10 else 2))))))))
    ?_ (by split_ifs <;> omega) (fun _ h => h)
  have hpre : Runs M (if incR then stmts [hSet R3_T rBufExpr, hSet R3_LB rLenExpr] else .nop) st
      (if incR then (rBufExpr.cost + 1) + (rLenExpr.cost + 1) else 0) fun s0 =>
        s0.mem = st.mem ∧ RE 59 st s0 ∧ (incR = true → s0.reg R3_T = rBuf ∧ s0.reg R3_LB = rLen) := by
    cases incR with
    | false => exact ⟨st, 0, Eval.nop st, le_refl _, rfl, fun _ _ => rfl, fun h => by cases h⟩
    | true =>
        simp only [and_self, ↓reduceIte, stmts]
        simp only [and_self, ↓reduceIte] at haddrM
        refine Runs.seq (rhS (M := M) (dst := R3_T) (e := rBufExpr) (v := rBuf) (by decide)
          (Expr.usesLt_mono (by decide) hu_rb) hstd.z (hs_rb rfl) (hv_rb rfl) (by omega)) ?_
        intro sa ⟨hma, hta, hra⟩
        have h0a : RE 59 st sa := fun r h => hra r (by omega) (by dsimp only [R3_T]; omega)
        refine Runs.weaken (rhS (M := M) (dst := R3_LB) (e := rLenExpr) (v := rLen) (by decide)
          (Expr.usesLt_mono (by decide) hu_rl) (by rw [h0a RZ (by decide), hstd.z])
          (Expr.safe_congr hu_rl (fun r h => (h0a r h).symm) hma.symm (hs_rl rfl))
          ((Expr.eval_congr hu_rl h0a hma).trans (hv_rl rfl)) (by omega)) (le_refl _) ?_
        intro sb' ⟨hmb, hlb, hrb⟩
        exact ⟨hmb.trans hma, h0a.trans (fun r h => hrb r (by omega) (by dsimp only [R3_LB]; omega)),
          fun _ => ⟨by rw [hrb R3_T (by decide) (by decide), hta], hlb⟩⟩
  refine Runs.seq hpre ?_
  intro s0 ⟨hm0, h00, hrR0⟩
  have hstd0 := h00.std (by decide) hstd
  refine Runs.seq (rhS (M := M) (dst := R3_A) (e := eA (eR R3B) (eM (eC 6) (eR R3L))) (v := bufTmp)
    (by decide) (by simp) hstd0.z
    (by simp [h00 R3B (by decide), hbase, h00 R3L (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp [h00 R3B (by decide), hbase, h00 R3L (by decide), hLd, bufTmp]) (by omega)) ?_
  intro s1 ⟨hm1, ha1, hr1⟩
  have h01 : RE 59 st s1 := h00.trans (fun r h => hr1 r (by omega) (by dsimp only [R3_A]; omega))
  refine Runs.seq (rhS (M := M) (dst := R3_B) (e := eR R3B) (v := base) (by decide) (by simp)
    (by rw [h01 RZ (by decide), hstd.z]) (by simp [h01 R3B (by decide), hbase]; omega)
    (by simp [h01 R3B (by decide), hbase]) (by omega)) ?_
  intro s2 ⟨hm2, hb2, hr2⟩
  have h02 : RE 59 st s2 := h01.trans (fun r h => hr2 r (by omega) (by dsimp only [R3_B]; omega))
  refine Runs.seq (rhS (M := M) (dst := R3_LA) (e := eA (eR R3D) (eC 1)) (v := dlen + 1) (by decide) (by simp)
    (by rw [h02 RZ (by decide), hstd.z]) (by simp [h02 R3D (by decide), hdlen]; repeat' apply And.intro <;> omega)
    (by simp [h02 R3D (by decide), hdlen]) (by omega)) ?_
  intro s3 ⟨hm3, hla3, hr3⟩
  have h03 : RE 59 st s3 := h02.trans (fun r h => hr3 r (by omega) (by dsimp only [R3_LA]; omega))
  have hm03 : s3.mem = st.mem := by rw [hm3, hm2, hm1, hm0]
  have ha3 : s3.reg R3_A = bufTmp := by rw [hr3 R3_A (by decide) (by decide), hr2 R3_A (by decide) (by decide), ha1]
  have hb3 : s3.reg R3_B = base := by rw [hr3 R3_B (by decide) (by decide), hb2]
  have hstd3 := h03.std (by decide) hstd
  have hT3 : incR = true → s3.reg R3_T = rBuf ∧ s3.reg R3_LB = rLen := fun h =>
    ⟨by rw [hr3 R3_T (by decide) (by decide), hr2 R3_T (by decide) (by decide), hr1 R3_T (by decide) (by decide), (hrR0 h).1],
     by rw [hr3 R3_LB (by decide) (by decide), hr2 R3_LB (by decide) (by decide), hr1 R3_LB (by decide) (by decide), (hrR0 h).2]⟩
  refine Runs.seq (rbKS (M := M) (B := B)
    (aReg := R3_A) (bReg := R3_B) (lenReg := R3_LA) (outReg := R3C) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hstd3.z hstd3.one ha3 hb3 hla3 (by rw [hm03]; exact hvTmp) (by rw [hm03]; exact hvD) (by omega) (by omega)) ?_
  intro s4 ⟨hm4, hr4, hc4⟩
  have hm04 : s4.mem = st.mem := hm4.trans hm03
  rw [hm03, hD_eq] at hc4
  have h04 : RE 59 st s4 := h03.trans (fun r h => hr4 r (by omega) (by dsimp only [R3C]; omega))
  have ha4 : s4.reg R3_A = bufTmp := by rw [hr4 R3_A (by decide) (by decide), ha3]
  have hb4 : s4.reg R3_B = base := by rw [hr4 R3_B (by decide) (by decide), hb3]
  have hla4 : s4.reg R3_LA = dlen + 1 := by rw [hr4 R3_LA (by decide) (by decide), hla3]
  have hstd4 := h04.std (by decide) hstd
  by_cases hlt : E0 < D
  · have hcmp1 : s4.reg R3C = 1 := by simpa [E0, hlt] using hc4
    have hge : ¬ (s4.reg R3C < s4.reg RO) := by rw [hcmp1, hstd4.one]; omega
    refine ⟨s4, 2, Eval.ifLT_false hge (Eval.nop s4), by split_ifs <;> omega, h04,
      fun a _ _ => by rw [hm04], fun i hi => by rw [hm04]; exact hvTmp i (by omega), ?_, ?_⟩
    · simp only [hlt, and_self, ↓reduceIte, hm04]
      exact oLTL (by omega : dlen ≤ dlen + 1) (lt_trans hlt hD_lt)
    · intro hinc; simp only [hlt, and_self, ↓reduceIte, hm04]; exact ⟨hvR hinc, trivial⟩
  · have hcmp0 : s4.reg R3C = 0 := by simpa [E0, hlt] using hc4
    have hlt_br : s4.reg R3C < s4.reg RO := by rw [hcmp0, hstd4.one]; omega
    obtain ⟨s5, t5, he5, ht5, hr5, hm5, hv5, hval5⟩ := eval_biSubStmt (M := M) (B := B) (by omega)
      (by decide) (by decide) (by decide) (by decide) hstd4.z hstd4.one hstd4.base
      ha4 hb4 ha4 hla4 (Or.inl rfl) (Or.inr (Or.inl (by omega)))
      (by rw [hm04]; exact hvTmp) (by rw [hm04]; exact hvD) (by rw [hm04, hD_eq]; omega) (by omega) (by omega)
    rw [hm04, hD_eq] at hval5
    have h05 : RE 59 st s5 := h04.trans (RE.mono (by decide) hr5)
    have hE1_lt : E0 - D < B ^ dlen := by omega
    have hE1_trunc : oL B s5.mem bufTmp dlen = E0 - D := by
      have := oLTL (by omega : dlen ≤ dlen + 1) (by rw [hval5]; exact hE1_lt)
      rw [this, hval5]
    cases incR with
    | false =>
        refine ⟨s5, 1 + (t5 + 0), Eval.ifLT_true hlt_br (Eval.seq he5 (Eval.nop s5)), by omega,
          h05, fun a h1 _ => by rw [hm5 a h1, hm04], fun i hi => hv5 i (by omega),
          by simp only [hlt, and_self, ↓reduceIte]; exact hE1_trunc, fun h => by cases h⟩
    | true =>
        simp only [and_self, ↓reduceIte] at haddrM ⊢
        have hdisjR' := hdisjR rfl
        have hstd5 := h05.std (by decide) hstd
        have hT5 : s5.reg R3_T = rBuf := by rw [hr5 R3_T (by decide), hr4 R3_T (by decide) (by decide), (hT3 rfl).1]
        have hLB5 : s5.reg R3_LB = rLen := by rw [hr5 R3_LB (by decide), hr4 R3_LB (by decide) (by decide), (hT3 rfl).2]
        have hm5_R : ∀ i < rLen, s5.mem (rBuf + i) = st.mem (rBuf + i) := fun i hi => by
          rw [hm5 _ (by rcases hdisjR' with h | h <;> omega), hm04]
        obtain ⟨s6, t6, he6, ht6, hr6, hm6, hvR6, hvalR6⟩ := eval_biAddWordStmt (M := M) (B := B) (by omega)
          (by decide) (by decide) (by decide) (by decide) hstd5.z hstd5.one hstd5.base
          hT5 hstd5.z hLB5 hstd5.one (Nat.zero_le _)
          (fun i hi => by rw [hm5_R i hi]; exact hvR rfl i hi)
          (by rw [oLCS hm5_R, pow_zero, mul_one]; exact hR_noovf rfl) (by omega) (by omega)
        rw [oLCS hm5_R, pow_zero, mul_one] at hvalR6
        have hm6_Tmp : ∀ i < dlen, s6.mem (bufTmp + i) = s5.mem (bufTmp + i) := fun i hi =>
          hm6 _ (by rcases hdisjR' with h | h <;> omega)
        refine ⟨s6, 1 + (t5 + t6), Eval.ifLT_true hlt_br (Eval.seq he5 he6), by omega,
          h05.trans (RE.mono (by decide) hr6),
          fun a h1 h2 => by rw [hm6 a (by simpa using h2 trivial), hm5 a h1, hm04],
          fun i hi => by rw [hm6_Tmp i hi]; exact hv5 i (by omega),
          by simp only [hlt, and_self, ↓reduceIte, oLCS hm6_Tmp, hE1_trunc],
          fun _ => ⟨hvR6, by simp only [hlt, and_self, ↓reduceIte, hvalR6]⟩⟩
def biRemSmallStmt : Stmt :=
  stmts [
    hIfLT (eR R3D) (eC 2)
      (hSet R3C (eX (eR R_IN_B)))
      (hSet R3C (eA (eX (eR R_IN_B)) (eM (eX (eA (eR R_IN_B) (eC 1))) (eR R_B)))),
    hSet R3_POS (eR R_IN_LA),
    sConst R3_S 0,
    .whileLT RZ R3_POS (stmts [
      hSet R3_POS (eS (eR R3_POS) (eC 1)),
      hSet R3_S (eQ (eA (eM (eR R3_S) (eR R_B)) (eX (eA (eR R_IN_A) (eR R3_POS)))) (eR R3C))
    ]),
    bZS R_IN_O R_IN_LB,
    hStore (eR R_IN_O) (eQ (eR R3_S) (eR R_B)),
    hIfLT (eC 1) (eR R_IN_LB)
      (hStore (eA (eR R_IN_O) (eC 1)) (eD (eR R3_S) (eR R_B)))
      .nop
  ]
lemma eval_biRemSmallLoop {M B a la D : ℕ}
    (hB : 32 ≤ B) (hD_pos : 0 < D) (hD_lt : D < B ^ 2) (hM4 : B ^ 4 + 1000 < M) (hM_a : a + la + 10 < M) :
    ∀ (p : ℕ) (st : State),
      p ≤ la → SR B st →
      st.reg R_IN_A = a → st.reg R3C = D → st.reg R3_POS = p →
      VL B st.mem a la →
      st.reg R3_S = oL B st.mem (a + p) (la - p) % D →
      Runs M (.whileLT RZ R3_POS (stmts [
          hSet R3_POS (eS (eR R3_POS) (eC 1)),
          hSet R3_S (eQ (eA (eM (eR R3_S) (eR R_B)) (eX (eA (eR R_IN_A) (eR R3_POS)))) (eR R3C))
        ])) st (20 * p + 2) fun st' =>
        st'.mem = st.mem ∧ RE 52 st st' ∧ st'.reg R3_S = oL B st.mem a la % D := by
  intro p
  induction p with
  | zero =>
      intro st _ hstd _ _ hpos _ hrem
      refine runs_whileLT_done (by rw [hstd.z, hpos]) ⟨rfl, fun _ _ => rfl, ?_⟩
      simpa using hrem
  | succ p ih =>
      intro st hp hstd ha hD hpos hva hrem
      have hrem_lt : st.reg R3_S < D := by rw [hrem]; exact Nat.mod_lt _ hD_pos
      have hB2_le : B * B ≤ B ^ 2 := by rw [sq]
      have hD_M : D < M := by
        have : B ^ 2 ≤ B ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
        omega
      have hSB_lt : st.reg R3_S * B + st.mem (a + p) < M := by
        have h1 : st.mem (a + p) < B := hva p (by omega)
        have h2 : st.reg R3_S * B < B ^ 3 := by
          calc st.reg R3_S * B < B ^ 2 * B := Nat.mul_lt_mul_of_pos_right (lt_trans hrem_lt hD_lt) (by omega)
            _ = B ^ 3 := by ring
        have h3 : B ^ 3 + B ≤ B ^ 4 := by
          have h3a : 2 * B ^ 3 ≤ B ^ 4 := by
            calc 2 * B ^ 3 ≤ B * B ^ 3 := Nat.mul_le_mul_right _ (by omega)
              _ = B ^ 4 := by ring
          have h3b : B ≤ B ^ 3 := Nat.le_self_pow (by decide) B
          omega
        omega
      have hB_M : B < M := lt_of_le_of_lt (Nat.le_self_pow (by decide : 4 ≠ 0) B) (by omega)
      have hstep : Runs M (stmts [
          hSet R3_POS (eS (eR R3_POS) (eC 1)),
          hSet R3_S (eQ (eA (eM (eR R3_S) (eR R_B)) (eX (eA (eR R_IN_A) (eR R3_POS)))) (eR R3C))
        ]) st 18 fun s2 =>
          s2.mem = st.mem ∧ RE 52 st s2 ∧ s2.reg R3C = D ∧ s2.reg R3_POS = p ∧
          s2.reg R3_S = oL B st.mem (a + p) (la - p) % D := by
        dsimp only [stmts]
        refine Runs.weaken (T := 4 + 11) ?_ (by omega) (fun _ h => h)
        refine Runs.seq (rhS (M := M) (dst := R3_POS) (e := eS (eR R3_POS) (eC 1)) (v := p)
          (by decide) (by simp) hstd.z (by simp [hpos]; repeat' apply And.intro <;> omega) (by simp [hpos]) (by omega)) ?_
        intro s1 ⟨hm1, hp1, hr1⟩
        have h1_lt : ∀ r < 55, r ≠ R3_POS → s1.reg r = st.reg r := fun r h hne => hr1 r (by omega) hne
        have hz1 : s1.reg RZ = 0 := by rw [h1_lt RZ (by decide) (by decide), hstd.z]
        have hB1 : s1.reg R_B = B := by rw [h1_lt R_B (by decide) (by decide), hstd.base]
        have ha1 : s1.reg R_IN_A = a := by rw [h1_lt R_IN_A (by decide) (by decide), ha]
        have hS1 : s1.reg R3_S = st.reg R3_S := by rw [h1_lt R3_S (by decide) (by decide)]
        have hD1 : s1.reg R3C = D := by rw [hr1 R3C (by decide) (by decide), hD]
        set nv := (st.reg R3_S * B + st.mem (a + p)) % D
        have hnv_lt : nv < M := lt_trans (Nat.mod_lt _ hD_pos) hD_M
        refine Runs.weaken (rhS (M := M) (dst := R3_S)
          (e := eQ (eA (eM (eR R3_S) (eR R_B)) (eX (eA (eR R_IN_A) (eR R3_POS)))) (eR R3C))
          (v := nv) (by decide) (by simp) hz1
          (by simp [hS1, hB1, ha1, hp1, hD1, hm1]; repeat' apply And.intro <;> omega)
          (by simp [hS1, hB1, ha1, hp1, hD1, hm1, nv]) hnv_lt) (by simp) ?_
        intro s2 ⟨hm2, hS2, hr2⟩
        refine ⟨hm2.trans hm1, fun r hr => by rw [hr2 r (by omega) (by dsimp only [R3_S]; omega), h1_lt r (by omega) (by dsimp only [R3_POS]; omega)],
          by rw [hr2 R3C (by decide) (by decide), hD1], by rw [hr2 R3_POS (by decide) (by decide), hp1], ?_⟩
        rw [hS2]; dsimp only [nv]
        have hsplit : oL B st.mem (a + p) (la - p) =
            st.mem (a + p) + oL B st.mem (a + (p + 1)) (la - (p + 1)) * B := by
          have hlen : la - p = 1 + (la - (p + 1)) := by omega
          rw [hlen, ofLimbs_add, ofLimbs_one, pow_one, Nat.add_assoc]
        rw [hsplit, hrem, add_comm (st.mem (a + p))]
        calc (oL B st.mem (a + (p + 1)) (la - (p + 1)) % D * B + st.mem (a + p)) % D
            = ((oL B st.mem (a + (p + 1)) (la - (p + 1)) % D * B) % D + st.mem (a + p) % D) % D := Nat.add_mod _ _ _
          _ = ((oL B st.mem (a + (p + 1)) (la - (p + 1)) * B) % D + st.mem (a + p) % D) % D := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = (oL B st.mem (a + (p + 1)) (la - (p + 1)) * B + st.mem (a + p)) % D := (Nat.add_mod _ _ _).symm
      refine Runs.weaken (runs_whileLT_step (by rw [hstd.z, hpos]; omega) hstep fun s2 ⟨hm2, h02, hD2, hp2, hS2⟩ =>
        Runs.weaken (ih s2 (by omega) (h02.std (by decide) hstd) (by rw [h02 R_IN_A (by decide), ha]) hD2 hp2
          (by rw [hm2]; exact hva) (by rw [hm2]; exact hS2)) (le_refl _) fun s3 ⟨hm3, h23, hS3⟩ =>
          ⟨hm3.trans hm2, h02.trans h23, by rw [hm2] at hS3; exact hS3⟩) (by omega) (fun _ h => h)
lemma eval_biRemSmallStmt {M B a la b lb o dlen : ℕ} {st : State}
    (hB : 32 ≤ B) (hM4 : B ^ 4 + 1000 < M) (hstd : SR B st)
    (ha : st.reg R_IN_A = a) (hla : st.reg R_IN_LA = la)
    (hb : st.reg R_IN_B = b) (hlb : st.reg R_IN_LB = lb) (ho : st.reg R_IN_O = o)
    (hdlen : st.reg R3D = dlen)
    (hdlen_pos : 1 ≤ dlen) (hdlen_le2 : dlen ≤ 2) (hdlen_lb : dlen ≤ lb)
    (hva : VL B st.mem a la) (hvb : VL B st.mem b lb)
    (hD_eq : oL B st.mem b dlen = oL B st.mem b lb)
    (hD_pos : 0 < oL B st.mem b lb)
    (hM_a : a + la + 100 < M) (hM_b : b + lb + 100 < M) (hM_o : o + lb + 100 < M) :
    Runs M biRemSmallStmt st (20 * la + 8 * lb + 60) fun st' =>
      RE 52 st st' ∧
      ME o (o + lb) st st' ∧
      VL B st'.mem o lb ∧
      oL B st'.mem o lb = oL B st.mem a la % oL B st.mem b lb := by
  set D := oL B st.mem b lb
  have hD_lt : D < B ^ dlen := by rw [← hD_eq]; exact oLL (by omega) (fun i hi => hvb i (by omega))
  have hD_lt2 : D < B ^ 2 := lt_of_lt_of_le hD_lt (Nat.pow_le_pow_right (by omega) hdlen_le2)
  have hB2_M : B ^ 2 < M := lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)) (by omega)
  have hB_M : B < M := lt_of_le_of_lt (Nat.le_self_pow (by decide : 4 ≠ 0) B) (by omega)
  have hD_M : D < M := lt_trans hD_lt2 hB2_M
  unfold biRemSmallStmt; dsimp only [stmts]
  refine Runs.weaken (T := 14 + (2 + (1 + ((20 * la + 2) + ((8 * lb + 4) + (5 + 11)))))) ?_ (by omega) (fun _ h => h)
  have hloadD : Runs M (hIfLT (eR R3D) (eC 2)
      (hSet R3C (eX (eR R_IN_B)))
      (hSet R3C (eA (eX (eR R_IN_B)) (eM (eX (eA (eR R_IN_B) (eC 1))) (eR R_B))))) st 14 fun s1 =>
        s1.mem = st.mem ∧ RE 52 st s1 ∧ s1.reg R3C = D := by
    by_cases h1 : dlen = 1
    · refine Runs.weaken (rhIT (M := M) (T := 10) (l := eR R3D) (r := eC 2)
        (by simp) (by simp) hstd.z (by simp [hdlen]; omega) (by simp; omega) (by simp [hdlen, h1]) ?_)
        (by simp) (fun _ h => h)
      intro s0 hm0 hr0
      have hD1 : st.mem b = D := by rw [← hD_eq, h1, ofLimbs_one]
      refine Runs.weaken (rhS (M := M) (dst := R3C) (e := eX (eR R_IN_B)) (v := D) (by decide) (by simp)
        (by rw [hr0 RZ (by decide), hstd.z]) (by simp [hr0 R_IN_B (by decide), hb]; omega)
        (by simp [hr0 R_IN_B (by decide), hb, hm0, hD1]) hD_M) (by simp) ?_
      intro s1 ⟨hm1, hc1, hr1⟩
      exact ⟨hm1.trans hm0, fun r hr => by rw [hr1 r (by omega) (by dsimp only [R3C]; omega), hr0 r (by omega)], hc1⟩
    · have h2 : dlen = 2 := by omega
      have hD2 : st.mem b + st.mem (b + 1) * B = D := by
        rw [← hD_eq, h2, oLS, ofLimbs_one, pow_one]
      refine Runs.weaken (rhIF (M := M) (T := 10) (l := eR R3D) (r := eC 2)
        (by simp) (by simp) hstd.z (by simp [hdlen]; omega) (by simp; omega) (by simp [hdlen, h2]) ?_)
        (by simp) (fun _ h => h)
      intro s0 hm0 hr0
      have hb0 := hvb 0 (by omega); have hb1 := hvb 1 (by omega)
      have hmul_M : st.mem (b + 1) * B < M := by
        have : st.mem (b + 1) * B < B * B := Nat.mul_lt_mul_of_pos_right hb1 (by omega)
        rw [← sq] at this; omega
      refine Runs.weaken (rhS (M := M) (dst := R3C)
        (e := eA (eX (eR R_IN_B)) (eM (eX (eA (eR R_IN_B) (eC 1))) (eR R_B))) (v := D)
        (by decide) (by simp) (by rw [hr0 RZ (by decide), hstd.z])
        (by simp [hr0 R_IN_B (by decide), hb, hr0 R_B (by decide), hstd.base, hm0, hD2]; repeat' apply And.intro <;> omega)
        (by simp [hr0 R_IN_B (by decide), hb, hr0 R_B (by decide), hstd.base, hm0, hD2]) hD_M) (by simp) ?_
      intro s1 ⟨hm1, hc1, hr1⟩
      exact ⟨hm1.trans hm0, fun r hr => by rw [hr1 r (by omega) (by dsimp only [R3C]; omega), hr0 r (by omega)], hc1⟩
  refine Runs.seq hloadD ?_
  intro s1 ⟨hm1, h01, hD1⟩
  refine Runs.seq (rhS (M := M) (dst := R3_POS) (e := eR R_IN_LA) (v := la) (by decide) (by simp)
    (by rw [h01 RZ (by decide), hstd.z]) (by simp [h01 R_IN_LA (by decide), hla]; omega)
    (by simp [h01 R_IN_LA (by decide), hla]) (by omega)) ?_
  intro s2 ⟨hm2, hp2, hr2⟩
  have h02 : RE 52 st s2 := h01.trans (fun r h => hr2 r (by omega) (by dsimp only [R3_POS]; omega))
  have hD2 : s2.reg R3C = D := by rw [hr2 R3C (by decide) (by decide), hD1]
  have hs0_set : Runs M (sConst R3_S 0) s2 1 fun s3 =>
      s3.mem = st.mem ∧ RE 52 st s3 ∧ s3.reg R3C = D ∧ s3.reg R3_POS = la ∧ s3.reg R3_S = 0 := by
    refine ⟨_, 1, Eval.const R3_S 0 s2, le_refl _, by rw [hm2, hm1],
      h02.trans (fun r h => by simp [update_of_ne (show r ≠ R3_S by dsimp only [R3_S]; omega)]),
      by simp [hD2], by simp [hp2], by simp [Nat.mod_eq_of_lt (by omega : 0 < M)]⟩
  refine Runs.seq hs0_set ?_
  intro s3 ⟨hm3, h03, hD3, hp3, hS3⟩
  refine Runs.seq (eval_biRemSmallLoop (M := M) (B := B) (a := a) (la := la) (D := D) hB hD_pos hD_lt2 hM4 (by omega) la s3 (le_refl _) (h03.std (by decide) hstd)
    (by rw [h03 R_IN_A (by decide), ha]) hD3 hp3 (by rw [hm3]; exact hva) (by simp [hS3, ofLimbs_zero])) ?_
  intro s4 ⟨hm4, h34, hS4⟩
  rw [hm3] at hS4
  have h04 := h03.trans h34
  have hm04 : s4.mem = st.mem := hm4.trans hm3
  have hstd4 := h04.std (by decide) hstd
  set rem := oL B st.mem a la % D
  have hrem_lt : rem < D := Nat.mod_lt _ hD_pos
  have hrem_M : rem < M := lt_trans hrem_lt hD_M
  refine Runs.seq (rbZS (M := M) (ptrReg := R_IN_O) (lenReg := R_IN_LB) (by decide) (by decide)
    hstd4.z hstd4.one (by rw [h04 R_IN_O (by decide), ho]) (by rw [h04 R_IN_LB (by decide), hlb]) (by omega)) ?_
  intro s5 ⟨hr5, hm5⟩
  have h05 := h04.trans (RE.mono (by decide) hr5)
  have hS5 : s5.reg R3_S = rem := by rw [hr5 R3_S (by decide), hS4]
  have hstd5 := h05.std (by decide) hstd
  refine Runs.seq (rhT (M := M) (addr := eR R_IN_O) (val := eQ (eR R3_S) (eR R_B))
    (av := o) (vv := rem % B) (by simp) (by simp) hstd5.z
    (by simp [h05 R_IN_O (by decide), ho]; omega)
    (by simp [hS5, hstd5.base]; repeat' apply And.intro <;> omega)
    (by simp [h05 R_IN_O (by decide), ho]) (by simp [hS5, hstd5.base])) ?_
  intro s6 ⟨hm6, hr6⟩
  have h06 := h05.trans (RE.mono (by decide) hr6)
  have hS6 : s6.reg R3_S = rem := by rw [hr6 R3_S (by decide), hS5]
  have hstd6 := h06.std (by decide) hstd
  by_cases hlb1 : 1 < lb
  · refine Runs.weaken (rhIT (M := M) (T := 7) (l := eC 1) (r := eR R_IN_LB) (by simp) (by simp)
      hstd6.z (by simp; omega) (by simp [h06 R_IN_LB (by decide), hlb]; omega)
      (by simp [h06 R_IN_LB (by decide), hlb, hlb1]) ?_) (by simp) (fun _ h => h)
    intro s7 hm7 hr7
    have h07 := h06.trans (RE.mono (by decide) hr7)
    have hS7 : s7.reg R3_S = rem := by rw [hr7 R3_S (by decide), hS6]
    have hstd7 := h07.std (by decide) hstd
    refine Runs.weaken (rhT (M := M) (addr := eA (eR R_IN_O) (eC 1)) (val := eD (eR R3_S) (eR R_B))
      (av := o + 1) (vv := rem / B) (by simp) (by simp) hstd7.z
      (by simp [h07 R_IN_O (by decide), ho]; repeat' apply And.intro <;> omega)
      (by simp [hS7, hstd7.base]; repeat' apply And.intro <;> omega)
      (by simp [h07 R_IN_O (by decide), ho]) (by simp [hS7, hstd7.base])) (by simp) ?_
    intro s8 ⟨hm8, hr8⟩
    have hrem_div_lt : rem / B < B := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [← sq]; exact lt_trans hrem_lt hD_lt2
    refine ⟨h07.trans (RE.mono (by decide) hr8),
      fun a ha' => by
        rw [hm8, update_of_ne (by omega), hm7, hm6, update_of_ne (by omega), hm5 a]
        simp [show ¬ (o ≤ a ∧ a < o + lb) by omega, hm04],
      fun i hi => by
        rw [hm8]
        by_cases hi1 : i = 1
        · subst hi1; simp [hrem_div_lt]
        · rw [update_of_ne (by omega), hm7, hm6]
          by_cases hi0 : i = 0
          · subst hi0; simp [Nat.mod_lt _ (by omega : 0 < B)]
          · rw [update_of_ne (by omega), hm5]
            simp [show o ≤ o + i ∧ o + i < o + lb by omega]; omega, ?_⟩
    rw [oLZT (l1 := 2) (by omega) (fun i h1 h2 => by
      rw [hm8, update_of_ne (by omega), hm7, hm6, update_of_ne (by omega), hm5]
      simp [show o ≤ o + i ∧ o + i < o + lb by omega])]
    rw [oLS, ofLimbs_one, pow_one, hm8, update_self,
      update_of_ne (by omega), hm7, hm6, update_self]
    have := Nat.div_add_mod rem B
    linarith
  · have hlb_eq1 : lb = 1 := by omega
    have hdlen_eq1 : dlen = 1 := by omega
    have hrem_ltB : rem < B := lt_trans hrem_lt (by simpa [hdlen_eq1] using hD_lt)
    refine Runs.weaken (rhIF (M := M) (T := 0) (l := eC 1) (r := eR R_IN_LB) (by simp) (by simp)
      hstd6.z (by simp; omega) (by simp [h06 R_IN_LB (by decide), hlb]; omega)
      (by simp [h06 R_IN_LB (by decide), hlb, hlb_eq1]) ?_) (by simp) (fun _ h => h)
    intro s7 hm7 hr7
    refine ⟨s7, 0, Eval.nop s7, le_refl _, h06.trans (RE.mono (by decide) hr7),
      fun a ha' => by
        rw [hm7, hm6, update_of_ne (by omega), hm5 a]
        simp [show ¬ (o ≤ a ∧ a < o + lb) by omega, hm04],
      fun i hi => by
        have hi0 : i = 0 := by omega
        subst hi0; rw [hm7, hm6]; simp [Nat.mod_lt _ (by omega : 0 < B)], ?_⟩
    rw [hlb_eq1, ofLimbs_one, hm7, hm6, update_self, Nat.mod_eq_of_lt hrem_ltB]
def eBufD : Expr := eR R3B
def eBufR : Expr := eA (eR R3B) (eM (eC 2) (eR R3L))
def eBufE : Expr := eA (eR R3B) (eM (eC 5) (eR R3L))
def eBufTmp : Expr := eA (eR R3B) (eM (eC 6) (eR R3L))
def eBufCur : Expr := eA (eR R3B) (eM (eC 9) (eR R3L))
def eBufR2 : Expr := eA (eR R3B) (eM (eC 10) (eR R3L))
def eBufOut : Expr := eA (eA (eR RTB) (eM (eC 30) (eR R3L))) (eC 8)
def biRemNewtonInitStmt : Stmt :=
  stmts [
    hSet R3C (eX (eA eBufD (eS (eR R3D) (eC 1)))),
    hSet R3C (eA (eM (eR R3C) (eR R_B)) (eX (eA eBufD (eS (eR R3D) (eC 2))))),
    hSet R3C (eA (eM (eR R3C) (eR R_B)) (eX (eA eBufD (eS (eR R3D) (eC 3))))),
    hSet R3_T (eM (eR R_B) (eR R_B)),
    hSet R3_T (eM (eR R3_T) (eR R3_T)),
    hSet R3C (eD (eR R3_T) (eA (eR R3C) (eC 1))),
    hStore eBufR (eQ (eR R3C) (eR R_B)),
    hStore (eA eBufR (eC 1)) (eD (eR R3C) (eR R_B)),
    hStore (eA eBufR (eC 2)) (eC 0),
    callMulStmt eBufR (eC 3) eBufD (eR R3D),
    runZeroStmt eBufTmp (eA (eR R3D) (eC 2)),
    hStore (eA eBufTmp (eA (eR R3D) (eC 1))) (eC 1),
    runSubInplaceStmt eBufTmp eBufOut (eA (eR R3D) (eC 2)),
    biAdjustStmt true eBufR (eC 3),
    runCopyStmt eBufTmp eBufE (eR R3D),
    sConst R3_S 1
  ]
set_option maxHeartbeats 2400000 in
lemma eval_biRemNewtonInitStmt {M B sb kd dlen : ℕ} {st : State}
    (hB : 32 ≤ B) (hM4 : B ^ 4 + 1000 < M) (hstd : SR B st)
    (hsb : st.reg RTB = sb)
    (hLd : st.reg R3L = 3 ^ kd) (hL : st.reg R3_L = 3 ^ (kd + 1))
    (hbase : st.reg R3B = sb + 120 * 3 ^ kd + 20)
    (hdlen : st.reg R3D = dlen)
    (hdlen_ge : 3 ≤ dlen) (hdlen_le : dlen ≤ 3 ^ kd)
    (hvD : VL B st.mem (sb + 120 * 3 ^ kd + 20) (dlen + 1))
    (hD_top : 1 ≤ st.mem (sb + 120 * 3 ^ kd + 20 + (dlen - 1)))
    (hD0 : st.mem (sb + 120 * 3 ^ kd + 20 + dlen) = 0)
    (hM_sb : sb + 140 * 3 ^ kd + 50 < M) :
    let Ld := 3 ^ kd
    let base := sb + 120 * Ld + 20
    let D := oL B st.mem base dlen
    Runs M biRemNewtonInitStmt st (26000 * 5 ^ kd) fun st' =>
      (∀ r < 59, r ≠ R3_S → st'.reg r = st.reg r) ∧
      st'.reg R3_S = 1 ∧
      ME sb (base + 13 * Ld) st st' ∧
      (∀ i < dlen + 1, st'.mem (base + i) = st.mem (base + i)) ∧
      VL B st'.mem (base + 2 * Ld) 3 ∧
      VL B st'.mem (base + 5 * Ld) dlen ∧
      oL B st'.mem (base + 2 * Ld) 3 * D + oL B st'.mem (base + 5 * Ld) dlen = B ^ (dlen + 1) ∧
      oL B st'.mem (base + 5 * Ld) dlen < D := by
  set Ld := 3 ^ kd
  set base := sb + 120 * Ld + 20
  set bufR := base + 2 * Ld
  set bufE := base + 5 * Ld
  set bufTmp := base + 6 * Ld
  set bufOut := sb + 30 * Ld + 8
  set D := oL B st.mem base dlen
  have hLd_ge : 3 ≤ Ld := by omega
  have h3_5 : Ld ≤ 5 ^ kd := three_pow_le_five_pow kd
  have hL_eq : 3 ^ (kd + 1) = 3 * Ld := pow_succ' 3 kd
  have htot : 7 + (11 + (11 + (4 + (4 + (6 + (9 + (11 + (9 + ((5000 * 5 ^ (kd + 1) + 60) +
      ((8 * (dlen + 2) + 30) + (11 + ((32 * (dlen + 2) + 45) + ((60 * Ld + 26 * 3 + 120) +
      ((12 * dlen + 45) + 1)))))))))))))) ≤ 26000 * 5 ^ kd := by
    have h5 : 5 ^ (kd + 1) = 5 * 5 ^ kd := pow_succ' 5 kd
    omega
  have hM2 : B * B + 100 * B + 200 < M := B4_implies_toomM hB hM4
  have hB_M : B < M := lt_of_le_of_lt (Nat.le_self_pow (by decide : 4 ≠ 0) B) (by omega)
  have hB2_M : B * B < M := by rw [← sq]; exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)) (by omega)
  have hB3_M : B ^ 3 < M := lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4)) (by omega)
  have hB4_eq : B * B * (B * B) = B ^ 4 := by ring
  set d1 := st.mem (base + (dlen - 1))
  set d2 := st.mem (base + (dlen - 2))
  set d3 := st.mem (base + (dlen - 3))
  have hd1_lt : d1 < B := hvD (dlen - 1) (by omega)
  have hd2_lt : d2 < B := hvD (dlen - 2) (by omega)
  have hd3_lt : d3 < B := hvD (dlen - 3) (by omega)
  set dtop := (d1 * B + d2) * B + d3
  have hdtop_lt : dtop < B ^ 3 := by
    have h1 : d1 * B + d2 < B * B := by
      have ha : d1 * B + d2 < d1 * B + B := Nat.add_lt_add_left hd2_lt _
      have hb : (d1 + 1) * B ≤ B * B := Nat.mul_le_mul_right B hd1_lt
      rw [add_mul, one_mul] at hb; omega
    have h2 : (d1 * B + d2) * B + d3 < B * B * B := by
      have ha : (d1 * B + d2) * B + d3 < (d1 * B + d2) * B + B := Nat.add_lt_add_left hd3_lt _
      have hb : (d1 * B + d2 + 1) * B ≤ B * B * B := Nat.mul_le_mul_right B h1
      rw [add_mul, one_mul] at hb; omega
    rw [show B ^ 3 = B * B * B by ring]; exact h2
  have hdtop_ge : B ^ 2 ≤ dtop := by
    calc B ^ 2 = 1 * B * B := by ring
      _ ≤ d1 * B * B := Nat.mul_le_mul_right B (Nat.mul_le_mul_right B hD_top)
      _ ≤ (d1 * B + d2) * B := Nat.mul_le_mul_right B (Nat.le_add_right _ _)
      _ ≤ (d1 * B + d2) * B + d3 := Nat.le_add_right _ _
  have hdtop_lo : dtop * B ^ (dlen - 3) ≤ D ∧ D < (dtop + 1) * B ^ (dlen - 3) := by
    have hsplit : D = oL B st.mem base (dlen - 3) +
        oL B st.mem (base + (dlen - 3)) 3 * B ^ (dlen - 3) := by
      have : dlen = (dlen - 3) + 3 := by omega
      conv_lhs => dsimp only [D]; rw [this, ofLimbs_add]
    have h3 : oL B st.mem (base + (dlen - 3)) 3 = dtop := by
      rw [oLS, oLS, ofLimbs_one]
      have ha1 : base + (dlen - 3) + 1 = base + (dlen - 2) := by omega
      have ha2 : base + (dlen - 3) + 2 = base + (dlen - 1) := by omega
      rw [ha1, ha2]; dsimp only [dtop, d1, d2, d3]; ring
    have hlo := oLL (by omega : 1 ≤ B) (fun i hi => hvD i (by omega) : VL B st.mem base (dlen - 3))
    rw [hsplit, h3]
    exact ⟨by omega, by rw [Nat.succ_mul]; omega⟩
  obtain ⟨hq0_le, hq0_gt⟩ := newton_base_k3 hdlen_ge (by omega : 2 ≤ B) hdtop_lo.1 hdtop_lo.2 hdtop_ge
  set q0 := B ^ 4 / (dtop + 1)
  have hq0_lt : q0 < B ^ 2 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    calc B ^ 4 = B ^ 2 * B ^ 2 := by ring
      _ < B ^ 2 * (dtop + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  have hq0_M : q0 < M := lt_trans hq0_lt (by rw [sq] at *; omega)
  unfold biRemNewtonInitStmt; dsimp only [stmts]
  refine Runs.weaken ?_ htot (fun _ h => h)
  clear htot
  refine Runs.seq (rhS (M := M) (dst := R3C) (e := eX (eA eBufD (eS (eR R3D) (eC 1)))) (v := d1)
    (by decide) (by simp [eBufD]) hstd.z (by simp [eBufD, hbase, hdlen]; repeat' apply And.intro <;> omega)
    (by simp [eBufD, hbase, hdlen, d1, base]) (by omega)) ?_
  intro s1 ⟨hm1, hc1, hr1⟩
  have h01 : RE 59 st s1 := fun r h => hr1 r (by omega) (by dsimp only [R3C]; omega)
  have hd12_M : d1 * B + d2 < M := by
    have ha : d1 * B + d2 < d1 * B + B := Nat.add_lt_add_left hd2_lt _
    have hb : (d1 + 1) * B ≤ B * B := Nat.mul_le_mul_right B hd1_lt
    rw [add_mul, one_mul] at hb; omega
  refine Runs.seq (rhS (M := M) (dst := R3C)
    (e := eA (eM (eR R3C) (eR R_B)) (eX (eA eBufD (eS (eR R3D) (eC 2))))) (v := d1 * B + d2)
    (by decide) (by simp [eBufD]) (by rw [h01 RZ (by decide), hstd.z])
    (by simp [eBufD, hc1, h01 R_B (by decide), hstd.base, h01 R3B (by decide), hbase, h01 R3D (by decide), hdlen, hm1]; repeat' apply And.intro <;> omega)
    (by simp [eBufD, hc1, h01 R_B (by decide), hstd.base, h01 R3B (by decide), hbase, h01 R3D (by decide), hdlen, hm1, d2, base]) hd12_M) ?_
  intro s2 ⟨hm2, hc2, hr2⟩
  have h02 : RE 59 st s2 := h01.trans (fun r h => hr2 r (by omega) (by dsimp only [R3C]; omega))
  have hm02 : s2.mem = st.mem := hm2.trans hm1
  refine Runs.seq (rhS (M := M) (dst := R3C)
    (e := eA (eM (eR R3C) (eR R_B)) (eX (eA eBufD (eS (eR R3D) (eC 3))))) (v := dtop)
    (by decide) (by simp [eBufD]) (by rw [h02 RZ (by decide), hstd.z])
    (by simp [eBufD, hc2, h02 R_B (by decide), hstd.base, h02 R3B (by decide), hbase, h02 R3D (by decide), hdlen, hm02]; repeat' apply And.intro <;> omega)
    (by simp [eBufD, hc2, h02 R_B (by decide), hstd.base, h02 R3B (by decide), hbase, h02 R3D (by decide), hdlen, hm02, dtop, d3, base]) (by omega)) ?_
  intro s3 ⟨hm3, hc3, hr3⟩
  have h03 : RE 59 st s3 := h02.trans (fun r h => hr3 r (by omega) (by dsimp only [R3C]; omega))
  have hm03 : s3.mem = st.mem := hm3.trans hm02
  refine Runs.seq (rhS (M := M) (dst := R3_T) (e := eM (eR R_B) (eR R_B)) (v := B * B)
    (by decide) (by simp) (by rw [h03 RZ (by decide), hstd.z])
    (by simp [h03 R_B (by decide), hstd.base]; repeat' apply And.intro <;> omega)
    (by simp [h03 R_B (by decide), hstd.base]) hB2_M) ?_
  intro s4 ⟨hm4, ht4, hr4⟩
  have h04 : RE 59 st s4 := h03.trans (fun r h => hr4 r (by omega) (by dsimp only [R3_T]; omega))
  refine Runs.seq (rhS (M := M) (dst := R3_T) (e := eM (eR R3_T) (eR R3_T)) (v := B ^ 4)
    (by decide) (by simp) (by rw [h04 RZ (by decide), hstd.z])
    (by simp [ht4, hB4_eq]; repeat' apply And.intro <;> omega)
    (by simp [ht4, hB4_eq]) (by omega)) ?_
  intro s5 ⟨hm5, ht5, hr5⟩
  have h05 : RE 59 st s5 := h04.trans (fun r h => hr5 r (by omega) (by dsimp only [R3_T]; omega))
  have hc5 : s5.reg R3C = dtop := by rw [hr5 R3C (by decide) (by decide), hr4 R3C (by decide) (by decide), hc3]
  refine Runs.seq (rhS (M := M) (dst := R3C) (e := eD (eR R3_T) (eA (eR R3C) (eC 1))) (v := q0)
    (by decide) (by simp) (by rw [h05 RZ (by decide), hstd.z])
    (by simp [ht5, hc5]; repeat' apply And.intro <;> omega)
    (by simp [ht5, hc5, q0]) hq0_M) ?_
  intro s6 ⟨hm6, hq6, hr6⟩
  have h06 : RE 59 st s6 := h05.trans (fun r h => hr6 r (by omega) (by dsimp only [R3C]; omega))
  have hm06 : s6.mem = st.mem := by rw [hm6, hm5, hm4, hm03]
  refine Runs.seq (rhT (M := M) (addr := eBufR) (val := eQ (eR R3C) (eR R_B))
    (av := bufR) (vv := q0 % B) (by simp [eBufR]) (by simp) (by rw [h06 RZ (by decide), hstd.z])
    (by simp [eBufR, h06 R3B (by decide), hbase, h06 R3L (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp [hq6, h06 R_B (by decide), hstd.base]; repeat' apply And.intro <;> omega)
    (by simp [eBufR, h06 R3B (by decide), hbase, h06 R3L (by decide), hLd, bufR, base, Ld])
    (by simp [hq6, h06 R_B (by decide), hstd.base])) ?_
  intro s7 ⟨hm7, hr7⟩
  have h07 : RE 59 st s7 := h06.trans (RE.mono (by decide) hr7)
  refine Runs.seq (rhT (M := M) (addr := eA eBufR (eC 1)) (val := eD (eR R3C) (eR R_B))
    (av := bufR + 1) (vv := q0 / B) (by simp [eBufR]) (by simp) (by rw [h07 RZ (by decide), hstd.z])
    (by simp [eBufR, h07 R3B (by decide), hbase, h07 R3L (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp [hr7 R3C (by decide), hq6, h07 R_B (by decide), hstd.base]; repeat' apply And.intro <;> omega)
    (by simp [eBufR, h07 R3B (by decide), hbase, h07 R3L (by decide), hLd, bufR, base, Ld])
    (by simp [hr7 R3C (by decide), hq6, h07 R_B (by decide), hstd.base])) ?_
  intro s8 ⟨hm8, hr8⟩
  have h08 : RE 59 st s8 := h07.trans (RE.mono (by decide) hr8)
  refine Runs.seq (rhT (M := M) (addr := eA eBufR (eC 2)) (val := eC 0)
    (av := bufR + 2) (vv := 0) (by simp [eBufR]) (by simp) (by rw [h08 RZ (by decide), hstd.z])
    (by simp [eBufR, h08 R3B (by decide), hbase, h08 R3L (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp; omega)
    (by simp [eBufR, h08 R3B (by decide), hbase, h08 R3L (by decide), hLd, bufR, base, Ld]) (by simp)) ?_
  intro s9 ⟨hm9, hr9⟩
  have h09 : RE 59 st s9 := h08.trans (RE.mono (by decide) hr9)
  have hm9_out : ME bufR (bufR + 3) st s9 := fun a ha' => by
    rw [hm9, update_of_ne (by omega), hm8, update_of_ne (by omega), hm7, update_of_ne (by omega), hm06]
  have hvR9 : VL B s9.mem bufR 3 := fun i hi => by
    rw [hm9]
    by_cases h2 : i = 2
    · subst h2; simp; omega
    · rw [update_of_ne (by omega), hm8]
      by_cases h1 : i = 1
      · subst h1; simp; rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [sq] at hq0_lt; exact hq0_lt
      · have h0 : i = 0 := by omega
        subst h0; rw [update_of_ne (by omega), hm7]; simp [Nat.mod_lt _ (by omega : 0 < B)]
  have hvalR9 : oL B s9.mem bufR 3 = q0 := by
    rw [oLS, oLS, ofLimbs_one, pow_one, hm9, update_self, zero_mul, Nat.add_zero,
      update_of_ne (by omega), update_of_ne (by omega), hm8, update_self,
      update_of_ne (by omega), hm7, update_self]
    have := Nat.div_add_mod q0 B; linarith
  refine Runs.seq (eval_callMulStmt (M := M) (B := B) (sb := sb) (k := kd + 1) (aPtr := bufR) (aLen := 3)
    (bPtr := base) (bLen := dlen) hB (h09.std (by decide) hstd)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [h09 RTB (by decide), hsb]) (by rw [h09 R3_L (by decide), hL])
    (by simp [eBufR, h09 R3B (by decide), hbase, h09 R3L (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp; omega) (by simp [eBufD, h09 R3B (by decide), hbase]; omega)
    (by simp [h09 R3D (by decide), hdlen]; omega)
    (by simp [eBufR, h09 R3B (by decide), hbase, h09 R3L (by decide), hLd, bufR, base, Ld])
    (by simp) (by simp [eBufD, h09 R3B (by decide), hbase, base]) (by simp [h09 R3D (by decide), hdlen])
    (by rw [hL_eq]; omega) (by rw [hL_eq]; omega)
    (Or.inl (by rw [hL_eq]; omega)) (Or.inl (by rw [hL_eq]; omega))
    hvR9 (hm9_out.valid (fun i hi => hvD i (by omega)) (Or.inl (by omega)))
    hM2 (by rw [hL_eq]; omega) (by omega) (by omega)) ?_
  intro s10 ⟨hr10, hm10, hvOut10, hvalOut10⟩
  have h010 : RE 59 st s10 := h09.trans (RE.mono (by decide) hr10)
  have hm10_out : ME sb (sb + 117 * Ld + 8) s9 s10 := by simpa [hL_eq, show 39 * (3 * Ld) = 117 * Ld by omega] using hm10
  have hvOut10' : VL B s10.mem bufOut (6 * Ld) := by
    simpa [hL_eq, bufOut, show 10 * (3 * Ld) = 30 * Ld by omega, show 2 * (3 * Ld) = 6 * Ld by omega] using hvOut10
  have hvalOut10' : oL B s10.mem bufOut (dlen + 2) = q0 * D := by
    have hfull : oL B s10.mem bufOut (6 * Ld) = q0 * D := by
      have := hvalOut10
      simp only [hL_eq, show 10 * (3 * Ld) = 30 * Ld by omega, show 2 * (3 * Ld) = 6 * Ld by omega] at this
      rw [this, hvalR9, hm9_out.val (Or.inl (by omega))]
    have hlt : q0 * D < B ^ (dlen + 2) := lt_of_le_of_lt hq0_le (Nat.pow_lt_pow_right (by omega) (by omega))
    exact (oLTL (by omega : dlen + 2 ≤ 6 * Ld) (hfull.symm ▸ hlt)).trans hfull
  refine Runs.seq (eval_runZeroStmt (M := M) (dst := bufTmp) (len := dlen + 2)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [h010 RZ (by decide), hstd.z]) (by rw [h010 RO (by decide), hstd.one])
    (by simp [eBufTmp, h010 R3B (by decide), hbase, h010 R3L (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp [h010 R3D (by decide), hdlen]; repeat' apply And.intro <;> omega)
    (by simp [eBufTmp, h010 R3B (by decide), hbase, h010 R3L (by decide), hLd, bufTmp, base, Ld])
    (by simp [h010 R3D (by decide), hdlen]) (by omega)) ?_
  intro s11 ⟨hr11, hm11⟩
  have h011 : RE 59 st s11 := h010.trans (RE.mono (by decide) hr11)
  refine Runs.seq (rhT (M := M) (addr := eA eBufTmp (eA (eR R3D) (eC 1))) (val := eC 1)
    (av := bufTmp + (dlen + 1)) (vv := 1) (by decide) (by decide)
    (by rw [h011 RZ (by decide), hstd.z])
    (by simp [eBufTmp, h011 R3B (by decide), hbase, h011 R3L (by decide), hLd, h011 R3D (by decide), hdlen]; repeat' apply And.intro <;> omega)
    (by simp; omega)
    (by simp [eBufTmp, h011 R3B (by decide), hbase, h011 R3L (by decide), hLd, h011 R3D (by decide), hdlen, bufTmp, base, Ld])
    (by simp)) ?_
  intro s12 ⟨hm12, hr12⟩
  have h012 : RE 59 st s12 := h011.trans (RE.mono (by decide) hr12)
  have hm12_out : ME bufTmp (bufTmp + (dlen + 2)) s10 s12 := fun a ha' => by
    rw [hm12, update_of_ne (by omega), hm11 a, if_neg (by omega)]
  have hvTmp12 : VL B s12.mem bufTmp (dlen + 2) := fun i hi => by
    rw [hm12]
    by_cases htop : i = dlen + 1
    · subst htop; rw [update_self]; omega
    · rw [update_of_ne (by omega), hm11, if_pos (by omega)]; omega
  have hvalTmp12 : oL B s12.mem bufTmp (dlen + 2) = B ^ (dlen + 1) := by
    have hz_lo : oL B s12.mem bufTmp (dlen + 1) = 0 := by
      unfold oL; apply Finset.sum_eq_zero; intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [hm12, update_of_ne (by omega), hm11, if_pos (by omega), zero_mul]
    rw [oLS, hz_lo, Nat.zero_add, hm12, update_self, one_mul]
  refine Runs.seq (erSI (M := M) (B := B) (dst := bufTmp) (sub := bufOut) (len := dlen + 2)
    (by omega) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (h012.std (by decide) hstd)
    (by simp [eBufTmp, h012 R3B (by decide), hbase, h012 R3L (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp [eBufOut, h012 RTB (by decide), hsb, h012 R3L (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp [h012 R3D (by decide), hdlen]; repeat' apply And.intro <;> omega)
    (by simp [eBufTmp, h012 R3B (by decide), hbase, h012 R3L (by decide), hLd, bufTmp, base, Ld])
    (by simp [eBufOut, h012 RTB (by decide), hsb, h012 R3L (by decide), hLd, bufOut, Ld])
    (by simp [h012 R3D (by decide), hdlen])
    (Or.inr (Or.inl (by omega))) hvTmp12
    (hm12_out.valid (fun i hi => hvOut10' i (by omega)) (Or.inl (by omega)))
    (by rw [hm12_out.val (Or.inl (by omega)), hvalOut10', hvalTmp12]; exact hq0_le)
    (by omega) (by omega)) ?_
  intro s13 ⟨hr13, hm13, hvTmp13, hvalTmp13⟩
  have h013 : RE 59 st s13 := h012.trans (RE.mono (by decide) hr13)
  rw [hvalTmp12, hm12_out.val (Or.inl (by omega)), hvalOut10'] at hvalTmp13
  have hm13_base : ∀ a, base ≤ a → a < base + 6 * Ld → s13.mem a = s9.mem a := fun a h1 h2 => by
    rw [hm13 a (Or.inl (by omega)), hm12_out a (Or.inl (by omega)), hm10_out a (Or.inr (by omega))]
  have hE0_lt2D : B ^ (dlen + 1) - q0 * D < 2 * D := by
    have : (q0 + 2) * D = q0 * D + 2 * D := by ring
    omega
  have hD_lt_Bd : D < B ^ dlen := oLL (by omega) (fun i hi => hvD i (by omega))
  have hE0_lt_Bd1 : B ^ (dlen + 1) - q0 * D < B ^ (dlen + 1) := by
    have : 2 * D < B ^ (dlen + 1) := by rw [pow_succ']; nlinarith
    omega
  have hvalTmp13_d1 : oL B s13.mem bufTmp (dlen + 1) = B ^ (dlen + 1) - q0 * D := by
    have := oLTL (by omega : dlen + 1 ≤ dlen + 2) (by rw [hvalTmp13]; exact hE0_lt_Bd1)
    rw [this, hvalTmp13]
  have hm13_D : ∀ i < dlen + 1, s13.mem (base + i) = st.mem (base + i) := fun i hi => by
    rw [hm13_base _ (by omega) (by omega), hm9_out _ (Or.inl (by omega))]
  have hm13_R : ∀ i < 3, s13.mem (bufR + i) = s9.mem (bufR + i) := fun i hi =>
    hm13_base _ (by omega) (by omega)
  have hR13_val : oL B s13.mem bufR 3 = q0 := (oLCS hm13_R).trans hvalR9
  have hR13_noovf : oL B s13.mem bufR 3 + 1 < B ^ 3 := by
    rw [hR13_val]; have : B ^ 2 + 1 ≤ B ^ 3 := by
      have : B ^ 3 = B * B ^ 2 := by ring
      have : 1 ≤ B ^ 2 := Nat.one_le_pow 2 B (by omega); nlinarith
    omega
  refine Runs.seq (ebAS (M := M) (B := B) (base := base) (Ld := Ld) (dlen := dlen)
    (rBuf := bufR) (rLen := 3) (incR := true) (rBufExpr := eBufR) (rLenExpr := eC 3) hB (h013.std (by decide) hstd)
    (by rw [h013 R3B (by decide), hbase]) (by rw [h013 R3L (by decide), hLd]) (by rw [h013 R3D (by decide), hdlen])
    hdlen_le hLd_ge (by decide) (by decide) (by decide) (by decide)
    (fun _ => by simp [eBufR, h013 R3B (by decide), hbase, h013 R3L (by decide), hLd]; repeat' apply And.intro <;> omega)
    (fun _ => by simp; omega)
    (fun _ => by simp [eBufR, h013 R3B (by decide), hbase, h013 R3L (by decide), hLd, bufR, base, Ld])
    (fun _ => by simp) (fun _ => Or.inl (by omega))
    (fun i hi => hvTmp13 i (by omega)) (fun i hi => by rw [hm13_D i hi]; exact hvD i hi)
    (by rw [hm13_D dlen (by omega)]; exact hD0)
    (by rw [hvalTmp13_d1, oLCS (fun i hi => hm13_D i (by omega))]; exact hE0_lt2D)
    (fun _ i hi => by rw [hm13_R i hi]; exact hvR9 i hi) (fun _ => hR13_noovf)
    (by omega) (by simp; omega)) ?_
  intro s14 ⟨hr14, hm14, hvTmp14, hvalTmp14, hR14⟩
  have h014 := h013.trans hr14
  obtain ⟨hvR14, hvalR14⟩ := hR14 rfl
  rw [hvalTmp13_d1, oLCS (fun i hi => hm13_D i (by omega))] at hvalTmp14 hvalR14
  rw [hR13_val] at hvalR14
  refine Runs.seq (eval_runCopyStmt (M := M) (src := bufTmp) (dst := bufE) (len := dlen)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [h014 RZ (by decide), hstd.z]) (by rw [h014 RO (by decide), hstd.one])
    (by simp [eBufTmp, h014 R3B (by decide), hbase, h014 R3L (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp [eBufE, h014 R3B (by decide), hbase, h014 R3L (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp [h014 R3D (by decide), hdlen]; omega)
    (by simp [eBufTmp, h014 R3B (by decide), hbase, h014 R3L (by decide), hLd, bufTmp, base, Ld])
    (by simp [eBufE, h014 R3B (by decide), hbase, h014 R3L (by decide), hLd, bufE, base, Ld])
    (by simp [h014 R3D (by decide), hdlen]) (Or.inr (by omega)) (by omega)) ?_
  intro s15 ⟨hr15, hm15⟩
  have h015 := h014.trans (RE.mono (by decide) hr15)
  refine ⟨{ s15 with reg := update s15.reg R3_S (1 % M) }, 1, Eval.const R3_S 1 s15, le_refl _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr hne; simp [update_of_ne hne, h015 r hr]
  · simp [Nat.mod_eq_of_lt (by omega : 1 < M)]
  · intro a ha'
    change s15.mem a = st.mem a
    rw [hm15 a]; simp only [show ¬ (bufE ≤ a ∧ a < bufE + dlen) by omega, and_self, ↓reduceIte]
    rw [hm14 a (by omega) (fun _ => by omega), hm13 a (by omega), hm12_out a (by omega), hm10_out a (by omega), hm9_out a (by omega)]
  · intro i hi
    change s15.mem (base + i) = st.mem (base + i)
    rw [hm15 _]; simp only [show ¬ (bufE ≤ base + i ∧ base + i < bufE + dlen) by omega, and_self, ↓reduceIte]
    rw [hm14 _ (Or.inl (by omega)) (fun _ => Or.inl (by omega)), hm13_D i hi]
  · intro i hi
    change s15.mem (bufR + i) < B
    rw [hm15 _]; simp only [show ¬ (bufE ≤ bufR + i ∧ bufR + i < bufE + dlen) by omega, and_self, ↓reduceIte]; exact hvR14 i hi
  · intro i hi
    change s15.mem (bufE + i) < B
    rw [hm15 _]; simp only [show bufE ≤ bufE + i ∧ bufE + i < bufE + dlen by omega, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
    exact hvTmp14 i hi
  · change oL B s15.mem bufR 3 * D + oL B s15.mem bufE dlen = B ^ (dlen + 1)
    have hR15 : oL B s15.mem bufR 3 = oL B s14.mem bufR 3 :=
      oLCS (fun i hi => by rw [hm15 _]; simp [show ¬ (bufE ≤ bufR + i ∧ bufR + i < bufE + dlen) by omega])
    have hE15 : oL B s15.mem bufE dlen = oL B s14.mem bufTmp dlen :=
      oLCS (fun i hi => by rw [hm15 _]; simp [show bufE ≤ bufE + i ∧ bufE + i < bufE + dlen by omega])
    rw [hR15, hE15, hvalR14, hvalTmp14]
    split_ifs with hlt <;> [omega; (rw [add_mul, one_mul]; omega)]
  · change oL B s15.mem bufE dlen < D
    have hE15 : oL B s15.mem bufE dlen = oL B s14.mem bufTmp dlen :=
      oLCS (fun i hi => by rw [hm15 _]; simp [show bufE ≤ bufE + i ∧ bufE + i < bufE + dlen by omega])
    rw [hE15, hvalTmp14]; split_ifs <;> omega
def biRemNewtonStepStmt : Stmt :=
  stmts [
    callMulStmt eBufE (eR R3D) eBufR (eA (eR R3_S) (eC 2)),
    runCopyStmt (eA eBufOut (eR R3D)) eBufCur (eR R3_S),
    runCopyStmt eBufCur eBufR2 (eR R3_S),
    runCopyStmt eBufR (eA eBufR2 (eR R3_S)) (eA (eR R3_S) (eC 2)),
    callMulStmt eBufCur (eR R3_S) eBufD (eR R3D),
    runZeroStmt eBufTmp (eR R3_S),
    runCopyStmt eBufE (eA eBufTmp (eR R3_S)) (eR R3D),
    runSubInplaceStmt eBufTmp eBufOut (eA (eR R3D) (eR R3_S)),
    biAdjustStmt true eBufR2 (eA (eM (eC 2) (eR R3_S)) (eC 2)),
    runCopyStmt eBufTmp eBufE (eR R3D),
    runCopyStmt eBufR2 eBufR (eA (eM (eC 2) (eR R3_S)) (eC 2)),
    hSet R3_S (eM (eC 2) (eR R3_S))
  ]
set_option maxHeartbeats 1200000 in
lemma eval_biRemNewtonStepStmt {M B sb kd dlen s : ℕ} {st : State}
    (hB : 32 ≤ B) (hM4 : B ^ 4 + 1000 < M) (hstd : SR B st)
    (hsb : st.reg RTB = sb)
    (hLd : st.reg R3L = 3 ^ kd) (hL : st.reg R3_L = 3 ^ (kd + 1))
    (hbase : st.reg R3B = sb + 120 * 3 ^ kd + 20)
    (hdlen : st.reg R3D = dlen) (hS : st.reg R3_S = s)
    (hdlen_ge : 3 ≤ dlen) (hdlen_le : dlen ≤ 3 ^ kd)
    (hs_pos : 1 ≤ s) (hs_lt : s < dlen)
    (hvD : VL B st.mem (sb + 120 * 3 ^ kd + 20) (dlen + 1))
    (hD_top : 1 ≤ st.mem (sb + 120 * 3 ^ kd + 20 + (dlen - 1)))
    (hD0 : st.mem (sb + 120 * 3 ^ kd + 20 + dlen) = 0)
    (hvR : VL B st.mem (sb + 120 * 3 ^ kd + 20 + 2 * 3 ^ kd) (s + 2))
    (hvE : VL B st.mem (sb + 120 * 3 ^ kd + 20 + 5 * 3 ^ kd) dlen)
    (hinv : oL B st.mem (sb + 120 * 3 ^ kd + 20 + 2 * 3 ^ kd) (s + 2) *
        oL B st.mem (sb + 120 * 3 ^ kd + 20) dlen +
        oL B st.mem (sb + 120 * 3 ^ kd + 20 + 5 * 3 ^ kd) dlen = B ^ (dlen + s))
    (hE_lt : oL B st.mem (sb + 120 * 3 ^ kd + 20 + 5 * 3 ^ kd) dlen <
        oL B st.mem (sb + 120 * 3 ^ kd + 20) dlen)
    (hM_sb : sb + 140 * 3 ^ kd + 50 < M) :
    let Ld := 3 ^ kd
    let base := sb + 120 * Ld + 20
    let D := oL B st.mem base dlen
    Runs M biRemNewtonStepStmt st (52000 * 5 ^ kd) fun st' =>
      (∀ r < 59, r ≠ R3_S → st'.reg r = st.reg r) ∧
      st'.reg R3_S = 2 * s ∧
      ME sb (base + 13 * Ld) st st' ∧
      (∀ i < dlen + 1, st'.mem (base + i) = st.mem (base + i)) ∧
      VL B st'.mem (base + 2 * Ld) (2 * s + 2) ∧
      VL B st'.mem (base + 5 * Ld) dlen ∧
      oL B st'.mem (base + 2 * Ld) (2 * s + 2) * D + oL B st'.mem (base + 5 * Ld) dlen = B ^ (dlen + 2 * s) ∧
      oL B st'.mem (base + 5 * Ld) dlen < D := by
  set Ld := 3 ^ kd
  set base := sb + 120 * Ld + 20
  set bufR := base + 2 * Ld
  set bufE := base + 5 * Ld
  set bufTmp := base + 6 * Ld
  set bufCur := base + 9 * Ld
  set bufR2 := base + 10 * Ld
  set bufOut := sb + 30 * Ld + 8
  set D := oL B st.mem base dlen
  set R := oL B st.mem bufR (s + 2)
  set E := oL B st.mem bufE dlen
  have hLd_ge : 3 ≤ Ld := by omega
  have h3_5 : Ld ≤ 5 ^ kd := three_pow_le_five_pow kd
  have hL_eq : 3 ^ (kd + 1) = 3 * Ld := pow_succ' 3 kd
  have hM2 : B * B + 100 * B + 200 < M := B4_implies_toomM hB hM4
  have hD_lt : D < B ^ dlen := oLL (by omega) (fun i hi => hvD i (by omega))
  have hD_ge : B ^ (dlen - 1) ≤ D := ofLimbs_ge_of_top_pos (by omega) hD_top
  obtain ⟨hδ_le, hcand_eq, hcand_lt⟩ := newton_step_exact (B := B) (k := dlen) (s := s) (D := D) (R := R) (E := E)
    (by omega) hD_lt hinv hE_lt
  set δ := E * R / B ^ dlen
  have hER_lt : E * R < B ^ (dlen + s) := by
    have hRD_le : R * D ≤ B ^ (dlen + s) := by omega
    have hR_pos : 0 < R := by
      by_contra h0; have hR0 : R = 0 := by omega
      rw [hR0, zero_mul, zero_add] at hinv
      have : B ^ dlen ≤ B ^ (dlen + s) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    calc E * R < D * R := Nat.mul_lt_mul_of_pos_right hE_lt hR_pos
      _ = R * D := mul_comm _ _
      _ ≤ B ^ (dlen + s) := hRD_le
  have htot : (5000 * 5 ^ (kd + 1) + 60) + ((12 * s + 45) + ((12 * s + 45) + ((12 * (s + 2) + 45) +
      ((5000 * 5 ^ (kd + 1) + 60) + ((8 * s + 30) + ((12 * dlen + 45) + ((32 * (dlen + s) + 45) +
      ((60 * Ld + 26 * (2 * s + 2) + 120) + ((12 * dlen + 45) + ((12 * (2 * s + 2) + 45) + 4)))))))))) ≤
      52000 * 5 ^ kd := by rw [pow_succ]; omega
  unfold biRemNewtonStepStmt; dsimp only [stmts]
  refine Runs.weaken ?_ htot (fun _ h => h)
  refine Runs.seq (eval_callMulStmt (M := M) (B := B) (sb := sb) (k := kd + 1) (aPtr := bufE) (aLen := dlen)
    (bPtr := bufR) (bLen := s + 2) hB hstd
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    hsb hL
    (by simp [eBufE, hbase, hLd]; repeat' apply And.intro <;> omega) (by simp [hdlen]; omega)
    (by simp [eBufR, hbase, hLd]; repeat' apply And.intro <;> omega) (by simp [hS]; repeat' apply And.intro <;> omega)
    (by simp [eBufE, hbase, hLd, bufE, base, Ld]) (by simp [hdlen])
    (by simp [eBufR, hbase, hLd, bufR, base, Ld]) (by simp [hS])
    (by rw [hL_eq]; omega) (by rw [hL_eq]; omega)
    (Or.inl (by rw [hL_eq]; omega)) (Or.inl (by rw [hL_eq]; omega))
    hvE hvR hM2 (by rw [hL_eq]; omega) (by omega) (by omega)) ?_
  intro s1 ⟨hr1, hm1, hvOut1, hvalOut1⟩
  have h01 : RE 59 st s1 := RE.mono (by decide) hr1
  have hm1_out : ME sb (sb + 117 * Ld + 8) st s1 := by simpa [hL_eq, show 39 * (3 * Ld) = 117 * Ld by omega] using hm1
  have hvOut1' : VL B s1.mem bufOut (6 * Ld) := by
    simpa [hL_eq, bufOut, show 10 * (3 * Ld) = 30 * Ld by omega, show 2 * (3 * Ld) = 6 * Ld by omega] using hvOut1
  have hδ_eq : oL B s1.mem (bufOut + dlen) s = δ := by
    have hfull : oL B s1.mem bufOut (6 * Ld) = E * R := by
      simpa [hL_eq, bufOut, show 10 * (3 * Ld) = 30 * Ld by omega, show 2 * (3 * Ld) = 6 * Ld by omega] using hvalOut1
    have htr := oLTL (by omega : dlen + s ≤ 6 * Ld) (hfull.symm ▸ hER_lt)
    exact (ofLimbs_div_pow (by omega) (fun i hi => hvOut1' i (by omega)) (htr.trans hfull)).symm
  refine Runs.seq (eval_runCopyStmt (M := M) (src := bufOut + dlen) (dst := bufCur) (len := s)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [h01 RZ (by decide), hstd.z]) (by rw [h01 RO (by decide), hstd.one])
    (by simp [eBufOut, h01 RTB (by decide), hsb, h01 R3L (by decide), hLd, h01 R3D (by decide), hdlen]; repeat' apply And.intro <;> omega)
    (by simp [eBufCur, h01 R3B (by decide), hbase, h01 R3L (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp [h01 R3_S (by decide), hS]; omega)
    (by simp [eBufOut, h01 RTB (by decide), hsb, h01 R3L (by decide), hLd, h01 R3D (by decide), hdlen, bufOut, Ld])
    (by simp [eBufCur, h01 R3B (by decide), hbase, h01 R3L (by decide), hLd, bufCur, base, Ld])
    (by simp [h01 R3_S (by decide), hS]) (Or.inl (by omega)) (by omega)) ?_
  intro s2 ⟨hr2, hm2⟩
  have h02 : RE 59 st s2 := h01.trans (RE.mono (by decide) hr2)
  refine Runs.seq (eval_runCopyStmt (M := M) (src := bufCur) (dst := bufR2) (len := s)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [h02 RZ (by decide), hstd.z]) (by rw [h02 RO (by decide), hstd.one])
    (by simp [eBufCur, h02 R3B (by decide), hbase, h02 R3L (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp [eBufR2, h02 R3B (by decide), hbase, h02 R3L (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp [h02 R3_S (by decide), hS]; omega)
    (by simp [eBufCur, h02 R3B (by decide), hbase, h02 R3L (by decide), hLd, bufCur, base, Ld])
    (by simp [eBufR2, h02 R3B (by decide), hbase, h02 R3L (by decide), hLd, bufR2, base, Ld])
    (by simp [h02 R3_S (by decide), hS]) (Or.inl (by omega)) (by omega)) ?_
  intro s3 ⟨hr3, hm3⟩
  have h03 : RE 59 st s3 := h02.trans (RE.mono (by decide) hr3)
  refine Runs.seq (eval_runCopyStmt (M := M) (src := bufR) (dst := bufR2 + s) (len := s + 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [h03 RZ (by decide), hstd.z]) (by rw [h03 RO (by decide), hstd.one])
    (by simp [eBufR, h03 R3B (by decide), hbase, h03 R3L (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp [eBufR2, h03 R3B (by decide), hbase, h03 R3L (by decide), hLd, h03 R3_S (by decide), hS]; repeat' apply And.intro <;> omega)
    (by simp [h03 R3_S (by decide), hS]; repeat' apply And.intro <;> omega)
    (by simp [eBufR, h03 R3B (by decide), hbase, h03 R3L (by decide), hLd, bufR, base, Ld])
    (by simp [eBufR2, h03 R3B (by decide), hbase, h03 R3L (by decide), hLd, h03 R3_S (by decide), hS, bufR2, base, Ld])
    (by simp [h03 R3_S (by decide), hS]) (Or.inl (by omega)) (by omega)) ?_
  intro s4 ⟨hr4, hm4⟩
  have h04 : RE 59 st s4 := h03.trans (RE.mono (by decide) hr4)
  have hm4_base6 : ∀ a, base ≤ a → a < base + 9 * Ld → s4.mem a = st.mem a := fun a h1 h2 => by
    rw [hm4 a]; simp only [show ¬ (bufR2 + s ≤ a ∧ a < bufR2 + s + (s + 2)) by omega, and_self, ↓reduceIte]
    rw [hm3 a]; simp only [show ¬ (bufR2 ≤ a ∧ a < bufR2 + s) by omega, and_self, ↓reduceIte]
    rw [hm2 a]; simp only [show ¬ (bufCur ≤ a ∧ a < bufCur + s) by omega, and_self, ↓reduceIte]
    exact hm1_out a (Or.inr (by omega))
  have hm4_cur : ∀ i < s, s4.mem (bufCur + i) = s1.mem (bufOut + dlen + i) := fun i hi => by
    rw [hm4 _]; simp only [show ¬ (bufR2 + s ≤ bufCur + i ∧ bufCur + i < bufR2 + s + (s + 2)) by omega, and_self, ↓reduceIte]
    rw [hm3 _]; simp only [show ¬ (bufR2 ≤ bufCur + i ∧ bufCur + i < bufR2 + s) by omega, and_self, ↓reduceIte]
    rw [hm2 _]; simp [show bufCur ≤ bufCur + i ∧ bufCur + i < bufCur + s by omega]
  have hvCur4 : VL B s4.mem bufCur s := fun i hi => by rw [hm4_cur i hi, Nat.add_assoc]; exact hvOut1' (dlen + i) (by omega)
  have hvalCur4 : oL B s4.mem bufCur s = δ := (oLCS hm4_cur).trans hδ_eq
  have hvR2_4 : VL B s4.mem bufR2 (2 * s + 2) := fun i hi => by
    by_cases his : i < s
    · rw [hm4 _]; simp only [show ¬ (bufR2 + s ≤ bufR2 + i ∧ bufR2 + i < bufR2 + s + (s + 2)) by omega, and_self, ↓reduceIte]
      rw [hm3 _]; simp only [show bufR2 ≤ bufR2 + i ∧ bufR2 + i < bufR2 + s by omega, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [hm2 _]; simp only [show bufCur ≤ bufCur + i ∧ bufCur + i < bufCur + s by omega, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [Nat.add_assoc]; exact hvOut1' (dlen + i) (by omega)
    · rw [hm4 _]; simp only [show bufR2 + s ≤ bufR2 + i ∧ bufR2 + i < bufR2 + s + (s + 2) by omega, and_self, ↓reduceIte]
      rw [show bufR + (bufR2 + i - (bufR2 + s)) = bufR + (i - s) by omega]
      rw [hm3 _]; simp only [show ¬ (bufR2 ≤ bufR + (i - s) ∧ bufR + (i - s) < bufR2 + s) by omega, and_self, ↓reduceIte]
      rw [hm2 _]; simp only [show ¬ (bufCur ≤ bufR + (i - s) ∧ bufR + (i - s) < bufCur + s) by omega, and_self, ↓reduceIte]
      rw [hm1_out _ (Or.inr (by omega))]
      exact hvR (i - s) (by omega)
  have hvalR2_4 : oL B s4.mem bufR2 (2 * s + 2) = R * B ^ s + δ := by
    rw [show 2 * s + 2 = s + (s + 2) by omega, ofLimbs_add, add_comm]
    congr 1
    · congr 1
      apply oLCS; intro i hi
      rw [hm4 _]; simp only [show bufR2 + s ≤ bufR2 + s + i ∧ bufR2 + s + i < bufR2 + s + (s + 2) by omega, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [hm3 _]; simp only [show ¬ (bufR2 ≤ bufR + i ∧ bufR + i < bufR2 + s) by omega, and_self, ↓reduceIte]
      rw [hm2 _]; simp only [show ¬ (bufCur ≤ bufR + i ∧ bufR + i < bufCur + s) by omega, and_self, ↓reduceIte]
      exact hm1_out _ (Or.inr (by omega))
    · rw [← hvalCur4]; apply oLCS; intro i hi
      rw [hm4 _]; simp only [show ¬ (bufR2 + s ≤ bufR2 + i ∧ bufR2 + i < bufR2 + s + (s + 2)) by omega, and_self, ↓reduceIte]
      rw [hm3 _]; simp only [show bufR2 ≤ bufR2 + i ∧ bufR2 + i < bufR2 + s by omega, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [hm4_cur i hi, hm2 _]; simp only [show bufCur ≤ bufCur + i ∧ bufCur + i < bufCur + s by omega, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
  refine Runs.seq (eval_callMulStmt (M := M) (B := B) (sb := sb) (k := kd + 1) (aPtr := bufCur) (aLen := s)
    (bPtr := base) (bLen := dlen) hB (h04.std (by decide) hstd)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [h04 RTB (by decide), hsb]) (by rw [h04 R3_L (by decide), hL])
    (by simp [eBufCur, h04 R3B (by decide), hbase, h04 R3L (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp [h04 R3_S (by decide), hS]; omega)
    (by simp [eBufD, h04 R3B (by decide), hbase]; omega)
    (by simp [h04 R3D (by decide), hdlen]; omega)
    (by simp [eBufCur, h04 R3B (by decide), hbase, h04 R3L (by decide), hLd, bufCur, base, Ld])
    (by simp [h04 R3_S (by decide), hS]) (by simp [eBufD, h04 R3B (by decide), hbase, base])
    (by simp [h04 R3D (by decide), hdlen])
    (by rw [hL_eq]; omega) (by rw [hL_eq]; omega)
    (Or.inl (by rw [hL_eq]; omega)) (Or.inl (by rw [hL_eq]; omega))
    hvCur4 (fun i hi => by rw [hm4_base6 _ (by omega) (by omega)]; exact hvD i (by omega))
    hM2 (by rw [hL_eq]; omega) (by omega) (by omega)) ?_
  intro s5 ⟨hr5, hm5, hvOut5, hvalOut5⟩
  have h05 : RE 59 st s5 := h04.trans (RE.mono (by decide) hr5)
  have hm5_out : ME sb (sb + 117 * Ld + 8) s4 s5 := by simpa [hL_eq, show 39 * (3 * Ld) = 117 * Ld by omega] using hm5
  have hvOut5' : VL B s5.mem bufOut (6 * Ld) := by
    simpa [hL_eq, bufOut, show 10 * (3 * Ld) = 30 * Ld by omega, show 2 * (3 * Ld) = 6 * Ld by omega] using hvOut5
  have hvalOut5' : oL B s5.mem bufOut (dlen + s) = δ * D := by
    have hfull : oL B s5.mem bufOut (6 * Ld) = δ * D := by
      have := hvalOut5
      simp only [hL_eq, show 10 * (3 * Ld) = 30 * Ld by omega, show 2 * (3 * Ld) = 6 * Ld by omega] at this
      rw [this, hvalCur4, oLCS (fun i hi => hm4_base6 _ (by omega) (by omega))]
    have hlt : δ * D < B ^ (dlen + s) := lt_of_le_of_lt hδ_le (by
      rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right (lt_trans hE_lt hD_lt) (by positivity))
    exact (oLTL (by omega : dlen + s ≤ 6 * Ld) (hfull.symm ▸ hlt)).trans hfull
  refine Runs.seq (eval_runZeroStmt (M := M) (dst := bufTmp) (len := s)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [h05 RZ (by decide), hstd.z]) (by rw [h05 RO (by decide), hstd.one])
    (by simp [eBufTmp, h05 R3B (by decide), hbase, h05 R3L (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp [h05 R3_S (by decide), hS]; omega)
    (by simp [eBufTmp, h05 R3B (by decide), hbase, h05 R3L (by decide), hLd, bufTmp, base, Ld])
    (by simp [h05 R3_S (by decide), hS]) (by omega)) ?_
  intro s6 ⟨hr6, hm6⟩
  have h06 : RE 59 st s6 := h05.trans (RE.mono (by decide) hr6)
  refine Runs.seq (eval_runCopyStmt (M := M) (src := bufE) (dst := bufTmp + s) (len := dlen)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [h06 RZ (by decide), hstd.z]) (by rw [h06 RO (by decide), hstd.one])
    (by simp [eBufE, h06 R3B (by decide), hbase, h06 R3L (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp [eBufTmp, h06 R3B (by decide), hbase, h06 R3L (by decide), hLd, h06 R3_S (by decide), hS]; repeat' apply And.intro <;> omega)
    (by simp [h06 R3D (by decide), hdlen]; omega)
    (by simp [eBufE, h06 R3B (by decide), hbase, h06 R3L (by decide), hLd, bufE, base, Ld])
    (by simp [eBufTmp, h06 R3B (by decide), hbase, h06 R3L (by decide), hLd, h06 R3_S (by decide), hS, bufTmp, base, Ld])
    (by simp [h06 R3D (by decide), hdlen]) (Or.inl (by omega)) (by omega)) ?_
  intro s7 ⟨hr7, hm7⟩
  have h07 : RE 59 st s7 := h06.trans (RE.mono (by decide) hr7)
  have hm7_out : ME bufTmp (bufTmp + (dlen + s)) s5 s7 := fun a ha' => by
    rw [hm7 a]; simp only [show ¬ (bufTmp + s ≤ a ∧ a < bufTmp + s + dlen) by omega, and_self, ↓reduceIte]
    rw [hm6 a]; simp [show ¬ (bufTmp ≤ a ∧ a < bufTmp + s) by omega]
  have hvTmp7 : VL B s7.mem bufTmp (dlen + s) := fun i hi => by
    by_cases his : i < s
    · rw [hm7 _]; simp only [show ¬ (bufTmp + s ≤ bufTmp + i ∧ bufTmp + i < bufTmp + s + dlen) by omega, and_self, ↓reduceIte]
      rw [hm6 _]; simp only [show bufTmp ≤ bufTmp + i ∧ bufTmp + i < bufTmp + s by omega, and_self, ↓reduceIte]; omega
    · rw [hm7 _]; simp only [show bufTmp + s ≤ bufTmp + i ∧ bufTmp + i < bufTmp + s + dlen by omega, and_self, ↓reduceIte]
      rw [show bufE + (bufTmp + i - (bufTmp + s)) = bufE + (i - s) by omega]
      rw [hm6 _]; simp only [show ¬ (bufTmp ≤ bufE + (i - s) ∧ bufE + (i - s) < bufTmp + s) by omega, and_self, ↓reduceIte]
      rw [hm5_out _ (Or.inr (by omega)), hm4_base6 _ (by omega) (by omega)]
      exact hvE (i - s) (by omega)
  have hvalTmp7 : oL B s7.mem bufTmp (dlen + s) = E * B ^ s := by
    rw [add_comm dlen s, ofLimbs_add]
    have hlo : oL B s7.mem bufTmp s = 0 := by
      unfold oL; apply Finset.sum_eq_zero; intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [hm7 _]; simp only [show ¬ (bufTmp + s ≤ bufTmp + i ∧ bufTmp + i < bufTmp + s + dlen) by omega, and_self, ↓reduceIte]
      rw [hm6 _]; simp only [show bufTmp ≤ bufTmp + i ∧ bufTmp + i < bufTmp + s by omega, and_self, ↓reduceIte, zero_mul]
    rw [hlo, Nat.zero_add]; congr 1
    apply oLCS; intro i hi
    rw [hm7 _]; simp only [show bufTmp + s ≤ bufTmp + s + i ∧ bufTmp + s + i < bufTmp + s + dlen by omega, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [hm6 _]; simp only [show ¬ (bufTmp ≤ bufE + i ∧ bufE + i < bufTmp + s) by omega, and_self, ↓reduceIte]
    rw [hm5_out _ (Or.inr (by omega)), hm4_base6 _ (by omega) (by omega)]
  refine Runs.seq (erSI (M := M) (B := B) (dst := bufTmp) (sub := bufOut) (len := dlen + s)
    (by omega) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (h07.std (by decide) hstd)
    (by simp [eBufTmp, h07 R3B (by decide), hbase, h07 R3L (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp [eBufOut, h07 RTB (by decide), hsb, h07 R3L (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp [h07 R3D (by decide), hdlen, h07 R3_S (by decide), hS]; repeat' apply And.intro <;> omega)
    (by simp [eBufTmp, h07 R3B (by decide), hbase, h07 R3L (by decide), hLd, bufTmp, base, Ld])
    (by simp [eBufOut, h07 RTB (by decide), hsb, h07 R3L (by decide), hLd, bufOut, Ld])
    (by simp [h07 R3D (by decide), hdlen, h07 R3_S (by decide), hS])
    (Or.inr (Or.inl (by omega))) hvTmp7
    (hm7_out.valid (fun i hi => hvOut5' i (by omega)) (Or.inl (by omega)))
    (by rw [hm7_out.val (Or.inl (by omega)), hvalOut5', hvalTmp7]; exact hδ_le)
    (by omega) (by omega)) ?_
  intro s8 ⟨hr8, hm8, hvTmp8, hvalTmp8⟩
  have h08 : RE 59 st s8 := h07.trans (RE.mono (by decide) hr8)
  rw [hvalTmp7, hm7_out.val (Or.inl (by omega)), hvalOut5'] at hvalTmp8
  have hEc_lt_Bd1 : E * B ^ s - δ * D < B ^ (dlen + 1) := by
    have : 2 * D < B * B ^ dlen := by nlinarith
    rw [pow_succ']; omega
  have hvalTmp8_d1 : oL B s8.mem bufTmp (dlen + 1) = E * B ^ s - δ * D := by
    have := oLTL (by omega : dlen + 1 ≤ dlen + s) (by rw [hvalTmp8]; exact hEc_lt_Bd1)
    rw [this, hvalTmp8]
  have hm8_D : ∀ i < dlen + 1, s8.mem (base + i) = st.mem (base + i) := fun i hi => by
    rw [hm8 _ (Or.inl (by omega)), hm7_out _ (Or.inl (by omega)), hm5_out _ (Or.inr (by omega)), hm4_base6 _ (by omega) (by omega)]
  have hm8_R2 : ∀ i < 2 * s + 2, s8.mem (bufR2 + i) = s4.mem (bufR2 + i) := fun i hi => by
    rw [hm8 _ (Or.inr (by omega)), hm7_out _ (Or.inr (by omega)), hm5_out _ (Or.inr (by omega))]
  have hR2_8_val : oL B s8.mem bufR2 (2 * s + 2) = R * B ^ s + δ := (oLCS hm8_R2).trans hvalR2_4
  have hR2_noovf : oL B s8.mem bufR2 (2 * s + 2) + 1 < B ^ (2 * s + 2) := by
    rw [hR2_8_val]
    have hmul : (R * B ^ s + δ) * D ≤ B ^ (dlen + 2 * s) := by omega
    have hle1 : (R * B ^ s + δ) * B ^ (dlen - 1) ≤ B ^ (2 * s + 1) * B ^ (dlen - 1) := by
      calc (R * B ^ s + δ) * B ^ (dlen - 1) ≤ (R * B ^ s + δ) * D := Nat.mul_le_mul_left _ hD_ge
        _ ≤ B ^ (dlen + 2 * s) := hmul
        _ = B ^ (2 * s + 1) * B ^ (dlen - 1) := by rw [← pow_add, show 2 * s + 1 + (dlen - 1) = dlen + 2 * s by omega]
    have hle2 : R * B ^ s + δ ≤ B ^ (2 * s + 1) := Nat.le_of_mul_le_mul_right hle1 (by positivity)
    have hpow : B ^ (2 * s + 1) + 1 < B ^ (2 * s + 2) := by
      have hpow_eq : B ^ (2 * s + 2) = B ^ (2 * s + 1) * B := by
        rw [show 2 * s + 2 = (2 * s + 1) + 1 by omega, pow_succ]
      have h1 : 1 ≤ B ^ (2 * s + 1) := Nat.one_le_pow _ _ (by omega)
      have h2 : 3 * B ^ (2 * s + 1) ≤ B ^ (2 * s + 1) * B := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    omega
  refine Runs.seq (ebAS (M := M) (B := B) (base := base) (Ld := Ld) (dlen := dlen)
    (rBuf := bufR2) (rLen := 2 * s + 2) (incR := true) (rBufExpr := eBufR2)
    (rLenExpr := eA (eM (eC 2) (eR R3_S)) (eC 2)) hB (h08.std (by decide) hstd)
    (by rw [h08 R3B (by decide), hbase]) (by rw [h08 R3L (by decide), hLd]) (by rw [h08 R3D (by decide), hdlen])
    hdlen_le hLd_ge (by decide) (by decide) (by decide) (by decide)
    (fun _ => by simp [eBufR2, h08 R3B (by decide), hbase, h08 R3L (by decide), hLd]; repeat' apply And.intro <;> omega)
    (fun _ => by simp [h08 R3_S (by decide), hS]; repeat' apply And.intro <;> omega)
    (fun _ => by simp [eBufR2, h08 R3B (by decide), hbase, h08 R3L (by decide), hLd, bufR2, base, Ld])
    (fun _ => by simp [h08 R3_S (by decide), hS]) (fun _ => Or.inr (by omega))
    (fun i hi => hvTmp8 i (by omega)) (fun i hi => by rw [hm8_D i hi]; exact hvD i hi)
    (by rw [hm8_D dlen (by omega)]; exact hD0)
    (by rw [hvalTmp8_d1, oLCS (fun i hi => hm8_D i (by omega))]; exact hcand_lt)
    (fun _ i hi => by rw [hm8_R2 i hi]; exact hvR2_4 i hi) (fun _ => hR2_noovf)
    (by omega) (by simp; omega)) ?_
  intro s9 ⟨hr9, hm9, hvTmp9, hvalTmp9, hR9⟩
  have h09 := h08.trans hr9
  obtain ⟨hvR9, hvalR9⟩ := hR9 rfl
  rw [hvalTmp8_d1, oLCS (fun i hi => hm8_D i (by omega))] at hvalTmp9 hvalR9
  rw [hR2_8_val] at hvalR9
  refine Runs.seq (eval_runCopyStmt (M := M) (src := bufTmp) (dst := bufE) (len := dlen)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [h09 RZ (by decide), hstd.z]) (by rw [h09 RO (by decide), hstd.one])
    (by simp [eBufTmp, h09 R3B (by decide), hbase, h09 R3L (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp [eBufE, h09 R3B (by decide), hbase, h09 R3L (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp [h09 R3D (by decide), hdlen]; omega)
    (by simp [eBufTmp, h09 R3B (by decide), hbase, h09 R3L (by decide), hLd, bufTmp, base, Ld])
    (by simp [eBufE, h09 R3B (by decide), hbase, h09 R3L (by decide), hLd, bufE, base, Ld])
    (by simp [h09 R3D (by decide), hdlen]) (Or.inr (by omega)) (by omega)) ?_
  intro s10 ⟨hr10, hm10⟩
  have h010 := h09.trans (RE.mono (by decide) hr10)
  refine Runs.seq (eval_runCopyStmt (M := M) (src := bufR2) (dst := bufR) (len := 2 * s + 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [h010 RZ (by decide), hstd.z]) (by rw [h010 RO (by decide), hstd.one])
    (by simp [eBufR2, h010 R3B (by decide), hbase, h010 R3L (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp [eBufR, h010 R3B (by decide), hbase, h010 R3L (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp [h010 R3_S (by decide), hS]; repeat' apply And.intro <;> omega)
    (by simp [eBufR2, h010 R3B (by decide), hbase, h010 R3L (by decide), hLd, bufR2, base, Ld])
    (by simp [eBufR, h010 R3B (by decide), hbase, h010 R3L (by decide), hLd, bufR, base, Ld])
    (by simp [h010 R3_S (by decide), hS]) (Or.inr (by omega)) (by omega)) ?_
  intro s11 ⟨hr11, hm11⟩
  have h011 := h010.trans (RE.mono (by decide) hr11)
  refine Runs.weaken (rhS (M := M) (dst := R3_S) (e := eM (eC 2) (eR R3_S)) (v := 2 * s)
    (by decide) (by simp) (by rw [h011 RZ (by decide), hstd.z])
    (by simp [h011 R3_S (by decide), hS]; repeat' apply And.intro <;> omega)
    (by simp [h011 R3_S (by decide), hS]) (by omega)) (le_refl _) ?_
  intro s12 ⟨hm12, hS12, hr12⟩
  refine ⟨fun r hr hne => by rw [hr12 r (by omega) hne, h011 r hr], hS12, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha'
    rw [hm12, hm11 a]; simp only [show ¬ (bufR ≤ a ∧ a < bufR + (2 * s + 2)) by omega, and_self, ↓reduceIte]
    rw [hm10 a]; simp only [show ¬ (bufE ≤ a ∧ a < bufE + dlen) by omega, and_self, ↓reduceIte]
    rw [hm9 a (by omega) (fun _ => by omega), hm8 a (by omega), hm7_out a (by omega), hm5_out a (by omega), hm4 a]
    simp only [show ¬ (bufR2 + s ≤ a ∧ a < bufR2 + s + (s + 2)) by omega, and_self, ↓reduceIte]
    rw [hm3 a]; simp only [show ¬ (bufR2 ≤ a ∧ a < bufR2 + s) by omega, and_self, ↓reduceIte]
    rw [hm2 a]; simp only [show ¬ (bufCur ≤ a ∧ a < bufCur + s) by omega, and_self, ↓reduceIte]
    exact hm1_out a (by omega)
  · intro i hi
    rw [hm12, hm11 _, if_neg (by omega), hm10 _, if_neg (by omega), hm9 _ (Or.inl (by omega)) (fun _ => Or.inl (by omega)), hm8_D i hi]
  · intro i hi
    rw [hm12, hm11 _, if_pos (by omega), Nat.add_sub_cancel_left, hm10 _, if_neg (by omega)]
    exact hvR9 i hi
  · intro i hi
    rw [hm12, hm11 _, if_neg (by omega), hm10 _, if_pos (by omega), Nat.add_sub_cancel_left]
    exact hvTmp9 i hi
  · have hR12 : oL B s12.mem bufR (2 * s + 2) = oL B s9.mem bufR2 (2 * s + 2) :=
      oLCS (fun i hi => by
        rw [hm12, hm11 _]; simp only [show bufR ≤ bufR + i ∧ bufR + i < bufR + (2 * s + 2) by omega, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
        rw [hm10 _]; simp only [show ¬ (bufE ≤ bufR2 + i ∧ bufR2 + i < bufE + dlen) by omega, and_self, ↓reduceIte])
    have hE12 : oL B s12.mem bufE dlen = oL B s9.mem bufTmp dlen :=
      oLCS (fun i hi => by
        rw [hm12, hm11 _]; simp only [show ¬ (bufR ≤ bufE + i ∧ bufE + i < bufR + (2 * s + 2)) by omega, and_self, ↓reduceIte]
        rw [hm10 _]; simp only [show bufE ≤ bufE + i ∧ bufE + i < bufE + dlen by omega, and_self, ↓reduceIte, Nat.add_sub_cancel_left])
    rw [hR12, hE12, hvalR9, hvalTmp9]
    change (if E * B ^ s - δ * D < D then R * B ^ s + δ else R * B ^ s + δ + 1) * D +
      (if E * B ^ s - δ * D < D then E * B ^ s - δ * D else E * B ^ s - δ * D - D) = B ^ (dlen + 2 * s)
    split_ifs with hlt <;> [omega; (rw [add_mul, one_mul]; omega)]
  · have hE12 : oL B s12.mem bufE dlen = oL B s9.mem bufTmp dlen :=
      oLCS (fun i hi => by
        rw [hm12, hm11 _, if_neg (by omega), hm10 _, if_pos (by omega), Nat.add_sub_cancel_left])
    rw [hE12, hvalTmp9]
    change (if E * B ^ s - δ * D < D then E * B ^ s - δ * D else E * B ^ s - δ * D - D) < D
    split_ifs <;> omega
lemma eval_biRemNewtonLoop {M B sb kd dlen : ℕ}
    (hB : 32 ≤ B) (hM4 : B ^ 4 + 1000 < M)
    (hdlen_ge : 3 ≤ dlen) (hdlen_le : dlen ≤ 3 ^ kd) (hM_sb : sb + 140 * 3 ^ kd + 50 < M) :
    ∀ (remIters s : ℕ) (st : State),
      1 ≤ s → dlen ≤ s * 2 ^ remIters → s < 2 * dlen →
      SR B st → st.reg RTB = sb →
      st.reg R3L = 3 ^ kd → st.reg R3_L = 3 ^ (kd + 1) →
      st.reg R3B = sb + 120 * 3 ^ kd + 20 →
      st.reg R3D = dlen → st.reg R3_S = s →
      VL B st.mem (sb + 120 * 3 ^ kd + 20) (dlen + 1) →
      1 ≤ st.mem (sb + 120 * 3 ^ kd + 20 + (dlen - 1)) →
      st.mem (sb + 120 * 3 ^ kd + 20 + dlen) = 0 →
      VL B st.mem (sb + 120 * 3 ^ kd + 20 + 2 * 3 ^ kd) (s + 2) →
      VL B st.mem (sb + 120 * 3 ^ kd + 20 + 5 * 3 ^ kd) dlen →
      oL B st.mem (sb + 120 * 3 ^ kd + 20 + 2 * 3 ^ kd) (s + 2) *
        oL B st.mem (sb + 120 * 3 ^ kd + 20) dlen +
        oL B st.mem (sb + 120 * 3 ^ kd + 20 + 5 * 3 ^ kd) dlen = B ^ (dlen + s) →
      oL B st.mem (sb + 120 * 3 ^ kd + 20 + 5 * 3 ^ kd) dlen <
        oL B st.mem (sb + 120 * 3 ^ kd + 20) dlen →
      Runs M (.whileLT R3_S R3D biRemNewtonStepStmt) st (remIters * (52000 * 5 ^ kd + 2) + 2) fun st' =>
        (∀ r < 59, r ≠ R3_S → st'.reg r = st.reg r) ∧
        dlen ≤ st'.reg R3_S ∧ st'.reg R3_S < 2 * dlen ∧
        ME sb (sb + 120 * 3 ^ kd + 20 + 13 * 3 ^ kd) st st' ∧
        (∀ i < dlen + 1, st'.mem (sb + 120 * 3 ^ kd + 20 + i) = st.mem (sb + 120 * 3 ^ kd + 20 + i)) ∧
        VL B st'.mem (sb + 120 * 3 ^ kd + 20 + 2 * 3 ^ kd) (st'.reg R3_S + 2) ∧
        oL B st'.mem (sb + 120 * 3 ^ kd + 20 + 2 * 3 ^ kd) (st'.reg R3_S + 2) *
          oL B st.mem (sb + 120 * 3 ^ kd + 20) dlen ≤ B ^ (dlen + st'.reg R3_S) ∧
        B ^ (dlen + st'.reg R3_S) <
          (oL B st'.mem (sb + 120 * 3 ^ kd + 20 + 2 * 3 ^ kd) (st'.reg R3_S + 2) + 1) *
            oL B st.mem (sb + 120 * 3 ^ kd + 20) dlen := by
  intro remIters
  induction remIters with
  | zero =>
      intro s st _ hge hlt2 _ _ _ _ _ hdlen hS _ _ _ hvR _ hinv hE_lt
      simp only [pow_zero, mul_one] at hge
      refine Runs.weaken (runs_whileLT_done (by rw [hdlen, hS]; exact hge)
        ⟨fun _ _ _ => rfl, by rw [hS]; exact hge, by rw [hS]; exact hlt2, fun _ _ => rfl,
          fun _ _ => rfl, by rw [hS]; exact hvR, by rw [hS]; omega, by rw [hS, add_mul, one_mul]; omega⟩)
        (by omega) (fun _ h => h)
  | succ m ih =>
      intro s st hs_pos hle_pow hlt2 hstd hsb hLd hL hbase hdlen hS hvD hD_top hD0 hvR hvE hinv hE_lt
      by_cases hdone : dlen ≤ s
      · refine Runs.weaken (runs_whileLT_done (by rw [hdlen, hS]; exact hdone)
          ⟨fun _ _ _ => rfl, by rw [hS]; exact hdone, by rw [hS]; exact hlt2, fun _ _ => rfl,
            fun _ _ => rfl, by rw [hS]; exact hvR, by rw [hS]; omega, by rw [hS, add_mul, one_mul]; omega⟩)
          (by omega) (fun _ h => h)
      · have hs_lt : s < dlen := by omega
        refine Runs.weaken (runs_whileLT_step (T2 := m * (52000 * 5 ^ kd + 2) + 2) (by rw [hS, hdlen]; exact hs_lt)
          (eval_biRemNewtonStepStmt hB hM4 hstd hsb hLd hL hbase hdlen hS hdlen_ge hdlen_le hs_pos hs_lt
            hvD hD_top hD0 hvR hvE hinv hE_lt hM_sb) ?_) (by rw [add_mul, one_mul]; omega) (fun _ h => h)
        intro s1 ⟨hr1, hS1, hm1, hD1, hvR1, hvE1, hinv1, hE1_lt⟩
        have hD1_val : oL B s1.mem (sb + 120 * 3 ^ kd + 20) dlen = oL B st.mem (sb + 120 * 3 ^ kd + 20) dlen :=
          oLCS (fun i hi => hD1 i (by omega))
        refine Runs.weaken (ih (2 * s) s1 (by omega)
          (by calc dlen ≤ s * 2 ^ (m + 1) := hle_pow
              _ = 2 * s * 2 ^ m := by rw [pow_succ']; ring)
          (by omega)
          (hstd.of_eq (fun r h => hr1 r (by omega) (by dsimp only [R3_S]; omega)))
          (by rw [hr1 RTB (by decide) (by decide), hsb])
          (by rw [hr1 R3L (by decide) (by decide), hLd])
          (by rw [hr1 R3_L (by decide) (by decide), hL])
          (by rw [hr1 R3B (by decide) (by decide), hbase])
          (by rw [hr1 R3D (by decide) (by decide), hdlen]) hS1
          (fun i hi => by rw [hD1 i hi]; exact hvD i hi)
          (by rw [hD1 (dlen - 1) (by omega)]; exact hD_top)
          (by rw [hD1 dlen (by omega)]; exact hD0)
          hvR1 hvE1 (by rw [hD1_val]; exact hinv1) (by rw [hD1_val]; exact hE1_lt)) (le_refl _) ?_
        intro s2 ⟨hr2, hS2_ge, hS2_lt, hm2, hD2, hvR2, hle2, hgt2⟩
        rw [hD1_val] at hle2 hgt2
        exact ⟨fun r h hne => (hr2 r h hne).trans (hr1 r h hne), hS2_ge, hS2_lt, hm1.trans hm2,
          fun i hi => (hD2 i hi).trans (hD1 i hi), hvR2, hle2, hgt2⟩
def biRemBarrettStepStmt : Stmt :=
  stmts [
    hSet R3_CHUNK (eR R3D),
    .ifLT R3_POS R3D (hSet R3_CHUNK (eR R3_POS)) .nop,
    hSet R3_POS (eS (eR R3_POS) (eR R3_CHUNK)),
    runCopyStmt (eA (eR R_IN_A) (eR R3_POS)) eBufTmp (eR R3_CHUNK),
    runCopyStmt eBufCur (eA eBufTmp (eR R3_CHUNK)) (eR R3D),
    callMulStmt eBufTmp (eA (eR R3_CHUNK) (eR R3D)) eBufR (eA (eR R3_S) (eC 2)),
    runCopyStmt (eA eBufOut (eA (eR R3D) (eR R3_S))) eBufR2 (eA (eR R3D) (eC 1)),
    callMulStmt eBufR2 (eA (eR R3D) (eC 1)) eBufD (eR R3D),
    runSubInplaceStmt eBufTmp eBufOut (eA (eR R3_CHUNK) (eR R3D)),
    biAdjustStmt false (eC 0) (eC 0),
    runCopyStmt eBufTmp eBufCur (eR R3D)
  ]
set_option maxHeartbeats 1200000 in
lemma eval_biRemBarrettStepStmt {M B sb a la kd dlen s pos : ℕ} {st : State}
    (hB : 32 ≤ B) (hM4 : B ^ 4 + 1000 < M) (hstd : SR B st)
    (hsb : st.reg RTB = sb) (ha : st.reg R_IN_A = a)
    (hLd : st.reg R3L = 3 ^ kd) (hL : st.reg R3_L = 3 ^ (kd + 1))
    (hbase : st.reg R3B = sb + 120 * 3 ^ kd + 20)
    (hdlen : st.reg R3D = dlen) (hS : st.reg R3_S = s) (hpos : st.reg R3_POS = pos)
    (hdlen_ge : 3 ≤ dlen) (hdlen_le : dlen ≤ 3 ^ kd)
    (hs_ge : dlen ≤ s) (hs_lt : s < 2 * dlen)
    (hpos_pos : 0 < pos) (hpos_le : pos ≤ la)
    (hdisjA : sb + 140 * 3 ^ kd + 50 ≤ a ∨ a + la ≤ sb)
    (hva : VL B st.mem a la)
    (hvD : VL B st.mem (sb + 120 * 3 ^ kd + 20) (dlen + 1))
    (hD_top : 1 ≤ st.mem (sb + 120 * 3 ^ kd + 20 + (dlen - 1)))
    (hD0 : st.mem (sb + 120 * 3 ^ kd + 20 + dlen) = 0)
    (hvR : VL B st.mem (sb + 120 * 3 ^ kd + 20 + 2 * 3 ^ kd) (s + 2))
    (hR_le : oL B st.mem (sb + 120 * 3 ^ kd + 20 + 2 * 3 ^ kd) (s + 2) *
        oL B st.mem (sb + 120 * 3 ^ kd + 20) dlen ≤ B ^ (dlen + s))
    (hR_gt : B ^ (dlen + s) <
        (oL B st.mem (sb + 120 * 3 ^ kd + 20 + 2 * 3 ^ kd) (s + 2) + 1) *
          oL B st.mem (sb + 120 * 3 ^ kd + 20) dlen)
    (hvCur : VL B st.mem (sb + 120 * 3 ^ kd + 20 + 9 * 3 ^ kd) dlen)
    (hcur_eq : oL B st.mem (sb + 120 * 3 ^ kd + 20 + 9 * 3 ^ kd) dlen =
        oL B st.mem (a + pos) (la - pos) % oL B st.mem (sb + 120 * 3 ^ kd + 20) dlen)
    (hM_a : a + la + 100 < M) (hM_sb : sb + 140 * 3 ^ kd + 50 < M) :
    let Ld := 3 ^ kd
    let base := sb + 120 * Ld + 20
    let chunk := min pos dlen
    Runs M biRemBarrettStepStmt st (52000 * 5 ^ kd) fun st' =>
      (∀ r < 59, r ≠ R3_POS → r ≠ R3_CHUNK → st'.reg r = st.reg r) ∧
      st'.reg R3_POS = pos - chunk ∧
      ME sb (base + 13 * Ld) st st' ∧
      (∀ i < dlen + 1, st'.mem (base + i) = st.mem (base + i)) ∧
      (∀ i < s + 2, st'.mem (base + 2 * Ld + i) = st.mem (base + 2 * Ld + i)) ∧
      VL B st'.mem (base + 9 * Ld) dlen ∧
      oL B st'.mem (base + 9 * Ld) dlen =
        oL B st.mem (a + (pos - chunk)) (la - (pos - chunk)) % oL B st.mem base dlen := by
  set Ld := 3 ^ kd
  set base := sb + 120 * Ld + 20
  set bufR := base + 2 * Ld
  set bufTmp := base + 6 * Ld
  set bufCur := base + 9 * Ld
  set bufR2 := base + 10 * Ld
  set bufOut := sb + 30 * Ld + 8
  set D := oL B st.mem base dlen
  set R := oL B st.mem bufR (s + 2)
  set chunk := min pos dlen
  set pos' := pos - chunk
  have hLd_ge : 3 ≤ Ld := by omega
  have h3_5 : Ld ≤ 5 ^ kd := three_pow_le_five_pow kd
  have hL_eq : 3 ^ (kd + 1) = 3 * Ld := pow_succ' 3 kd
  have hM2 : B * B + 100 * B + 200 < M := B4_implies_toomM hB hM4
  have hchunk_pos : 1 ≤ chunk := by omega
  have hchunk_le : chunk ≤ dlen := Nat.min_le_right _ _
  have hchunk_pos_le : chunk ≤ pos := Nat.min_le_left _ _
  have hD_ge : B ^ (dlen - 1) ≤ D := ofLimbs_ge_of_top_pos (by omega) hD_top
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_ge
  have hD_lt : D < B ^ dlen := oLL (by omega) (fun i hi => hvD i (by omega))
  have hcur_lt : oL B st.mem bufCur dlen < D := by rw [hcur_eq]; exact Nat.mod_lt _ hD_pos
  have hdisjA_tmp : a + pos' + chunk ≤ bufTmp ∨ bufTmp + chunk ≤ a + pos' :=
    hdisjA.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))
  clear hdisjA
  have htot : 2 + (4 + (4 + ((12 * chunk + 45) + ((12 * dlen + 45) + ((5000 * 5 ^ (kd + 1) + 60) +
      ((12 * (dlen + 1) + 45) + ((5000 * 5 ^ (kd + 1) + 60) + ((32 * (chunk + dlen) + 45) +
      ((60 * Ld + 0 + 120) + (12 * dlen + 45)))))))))) ≤ 52000 * 5 ^ kd := by
    rw [pow_succ]; omega
  unfold biRemBarrettStepStmt; dsimp only [stmts]
  refine Runs.weaken ?_ htot (fun _ h => h)
  refine Runs.seq (rhS (M := M) (dst := R3_CHUNK) (e := eR R3D) (v := dlen)
    (by decide) (by simp) hstd.z (by simp [hdlen]; omega) (by simp [hdlen]) (by omega)) ?_
  intro s1 ⟨hm1, hc1, hr1⟩
  have h01 : ∀ r < 59, r ≠ R3_CHUNK → s1.reg r = st.reg r := fun r h hne => hr1 r (by omega) hne
  have hmin_step : Runs M (.ifLT R3_POS R3D (hSet R3_CHUNK (eR R3_POS)) .nop) s1 4 fun s2 =>
      s2.mem = st.mem ∧ (∀ r < 59, r ≠ R3_CHUNK → s2.reg r = st.reg r) ∧ s2.reg R3_CHUNK = chunk := by
    by_cases hlt : pos < dlen
    · have hlt' : s1.reg R3_POS < s1.reg R3D := by rw [h01 R3_POS (by decide) (by decide), hpos, h01 R3D (by decide) (by decide), hdlen]; exact hlt
      obtain ⟨s2, t2, he2, ht2, hm2, hd2, hr2⟩ := rhS (M := M) (dst := R3_CHUNK) (e := eR R3_POS) (v := pos) (st := s1)
        (by decide) (by simp) (by rw [h01 RZ (by decide) (by decide), hstd.z])
        (by simp [h01 R3_POS (by decide) (by decide), hpos]; omega) (by simp [h01 R3_POS (by decide) (by decide), hpos]) (by omega)
      refine ⟨s2, 1 + t2, Eval.ifLT_true hlt' he2, by dsimp [Expr.cost, eR] at ht2; omega, hm2.trans hm1,
        fun r h hne => by rw [hr2 r (by omega) hne, h01 r h hne], by rw [hd2]; omega⟩
    · have hge' : ¬ (s1.reg R3_POS < s1.reg R3D) := by rw [h01 R3_POS (by decide) (by decide), hpos, h01 R3D (by decide) (by decide), hdlen]; omega
      exact ⟨s1, 2, Eval.ifLT_false hge' (Eval.nop s1), by omega, hm1, h01, by rw [hc1]; omega⟩
  refine Runs.seq hmin_step ?_
  intro s2 ⟨hm2, h02, hc2⟩
  refine Runs.seq (rhS (M := M) (dst := R3_POS) (e := eS (eR R3_POS) (eR R3_CHUNK)) (v := pos')
    (by decide) (by simp) (by rw [h02 RZ (by decide) (by decide), hstd.z])
    (by simp [h02 R3_POS (by decide) (by decide), hpos, hc2]; repeat' apply And.intro <;> omega)
    (by simp [h02 R3_POS (by decide) (by decide), hpos, hc2, pos']) (by omega)) ?_
  intro s3 ⟨hm3, hp3, hr3⟩
  have h03 : ∀ r < 59, r ≠ R3_POS → r ≠ R3_CHUNK → s3.reg r = st.reg r := fun r h h1 h2 => by
    rw [hr3 r (by omega) h1, h02 r h h2]
  have hc3 : s3.reg R3_CHUNK = chunk := by rw [hr3 R3_CHUNK (by decide) (by decide), hc2]
  have hm03 : s3.mem = st.mem := hm3.trans hm2
  refine Runs.seq (eval_runCopyStmt (M := M) (src := a + pos') (dst := bufTmp) (len := chunk)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [h03 RZ (by decide) (by decide) (by decide), hstd.z])
    (by rw [h03 RO (by decide) (by decide) (by decide), hstd.one])
    (by simp [h03 R_IN_A (by decide) (by decide) (by decide), ha, hp3]; repeat' apply And.intro <;> omega)
    (by simp [eBufTmp, h03 R3B (by decide) (by decide) (by decide), hbase, h03 R3L (by decide) (by decide) (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp [hc3]; omega)
    (by simp [h03 R_IN_A (by decide) (by decide) (by decide), ha, hp3])
    (by simp [eBufTmp, h03 R3B (by decide) (by decide) (by decide), hbase, h03 R3L (by decide) (by decide) (by decide), hLd, bufTmp, base, Ld])
    (by simp [hc3]) hdisjA_tmp (by omega)) ?_
  intro s4 ⟨hr4, hm4⟩
  have h34 : RE 59 s3 s4 := RE.mono (by decide) hr4
  refine Runs.seq (eval_runCopyStmt (M := M) (src := bufCur) (dst := bufTmp + chunk) (len := dlen)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [h34 RZ (by decide), h03 RZ (by decide) (by decide) (by decide), hstd.z])
    (by rw [h34 RO (by decide), h03 RO (by decide) (by decide) (by decide), hstd.one])
    (by simp [eBufCur, h34 R3B (by decide), h03 R3B (by decide) (by decide) (by decide), hbase, h34 R3L (by decide), h03 R3L (by decide) (by decide) (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp [eBufTmp, h34 R3B (by decide), h03 R3B (by decide) (by decide) (by decide), hbase, h34 R3L (by decide), h03 R3L (by decide) (by decide) (by decide), hLd, h34 R3_CHUNK (by decide), hc3]; repeat' apply And.intro <;> omega)
    (by simp [h34 R3D (by decide), h03 R3D (by decide) (by decide) (by decide), hdlen]; omega)
    (by simp [eBufCur, h34 R3B (by decide), h03 R3B (by decide) (by decide) (by decide), hbase, h34 R3L (by decide), h03 R3L (by decide) (by decide) (by decide), hLd, bufCur, base, Ld])
    (by simp [eBufTmp, h34 R3B (by decide), h03 R3B (by decide) (by decide) (by decide), hbase, h34 R3L (by decide), h03 R3L (by decide) (by decide) (by decide), hLd, h34 R3_CHUNK (by decide), hc3, bufTmp, base, Ld])
    (by simp [h34 R3D (by decide), h03 R3D (by decide) (by decide) (by decide), hdlen])
    (Or.inr (by omega)) (by omega)) ?_
  intro s5 ⟨hr5, hm5⟩
  have h35 : RE 59 s3 s5 := h34.trans (RE.mono (by decide) hr5)
  have hm5_out : ME bufTmp (bufTmp + (chunk + dlen)) st s5 := fun x hx => by
    simp only [hm5 x, show ¬ (bufTmp + chunk ≤ x ∧ x < bufTmp + chunk + dlen) by omega, and_self, ↓reduceIte,
      hm4 x, show ¬ (bufTmp ≤ x ∧ x < bufTmp + chunk) by omega, and_self, ↓reduceIte, hm03]
  set X := oL B st.mem (a + pos') chunk + oL B st.mem bufCur dlen * B ^ chunk
  have hvTmp5 : VL B s5.mem bufTmp (chunk + dlen) := fun i hi => by
    by_cases hic : i < chunk
    · rw [hm5 _]; simp only [show ¬ (bufTmp + chunk ≤ bufTmp + i ∧ bufTmp + i < bufTmp + chunk + dlen) by omega, and_self, ↓reduceIte]
      rw [hm4 _]; simp only [show bufTmp ≤ bufTmp + i ∧ bufTmp + i < bufTmp + chunk by omega, and_self, ↓reduceIte, Nat.add_sub_cancel_left, hm03, Nat.add_assoc]
      exact hva (pos' + i) (by omega)
    · rw [hm5 _]; simp only [show bufTmp + chunk ≤ bufTmp + i ∧ bufTmp + i < bufTmp + chunk + dlen by omega, and_self, ↓reduceIte]
      rw [show bufCur + (bufTmp + i - (bufTmp + chunk)) = bufCur + (i - chunk) by omega]
      rw [hm4 _]; simp only [show ¬ (bufTmp ≤ bufCur + (i - chunk) ∧ bufCur + (i - chunk) < bufTmp + chunk) by omega, and_self, ↓reduceIte, hm03]
      exact hvCur (i - chunk) (by omega)
  have hvalTmp5 : oL B s5.mem bufTmp (chunk + dlen) = X := by
    rw [ofLimbs_add]; congr 1
    · apply oLCS; intro i hi
      rw [hm5 _]; simp only [show ¬ (bufTmp + chunk ≤ bufTmp + i ∧ bufTmp + i < bufTmp + chunk + dlen) by omega, and_self, ↓reduceIte]
      rw [hm4 _]; simp only [show bufTmp ≤ bufTmp + i ∧ bufTmp + i < bufTmp + chunk by omega, and_self, ↓reduceIte, Nat.add_sub_cancel_left, hm03]
    · congr 1; apply oLCS; intro i hi
      rw [hm5 _]; simp only [show bufTmp + chunk ≤ bufTmp + chunk + i ∧ bufTmp + chunk + i < bufTmp + chunk + dlen by omega, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [hm4 _]; simp only [show ¬ (bufTmp ≤ bufCur + i ∧ bufCur + i < bufTmp + chunk) by omega, and_self, ↓reduceIte, hm03]
  have hX_lt : X < B ^ (dlen + s) := by
    have hch_lt := oLL (by omega : 1 ≤ B) (fun i hi => by rw [Nat.add_assoc]; exact hva (pos' + i) (by omega) : VL B st.mem (a + pos') chunk)
    have hX1 : X < B ^ (chunk + dlen) := by
      have : X < B ^ chunk + (B ^ dlen - 1) * B ^ chunk := by
        have h1 : oL B st.mem bufCur dlen ≤ B ^ dlen - 1 := by omega
        have h2 : oL B st.mem bufCur dlen * B ^ chunk ≤ (B ^ dlen - 1) * B ^ chunk := Nat.mul_le_mul_right _ h1
        omega
      have h3 : B ^ chunk + (B ^ dlen - 1) * B ^ chunk = B ^ (chunk + dlen) := by
        rw [add_comm chunk dlen, pow_add]; have : 1 ≤ B ^ dlen := Nat.one_le_pow _ _ (by omega); zify [this]; ring
      omega
    exact lt_of_lt_of_le hX1 (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨hq_le, hq_lt2⟩ := barrett_step_exact (B := B) (S := dlen + s) (D := D) (R := R) (X := X)
    (by omega) hD_pos hR_le hR_gt hX_lt
  set q := X * R / B ^ (dlen + s)
  have hXR_lt : X * R < B ^ ((dlen + s) + (dlen + 1)) := by
    have hR_le_Bs1 : R ≤ B ^ (s + 1) := by
      have h1 : R * B ^ (dlen - 1) ≤ B ^ (s + 1) * B ^ (dlen - 1) := by
        calc R * B ^ (dlen - 1) ≤ R * D := Nat.mul_le_mul_left _ hD_ge
          _ ≤ B ^ (dlen + s) := hR_le
          _ = B ^ (s + 1) * B ^ (dlen - 1) := by rw [← pow_add, show s + 1 + (dlen - 1) = dlen + s by omega]
      exact Nat.le_of_mul_le_mul_right h1 (by positivity)
    have hX_lt2d : X < B ^ (2 * dlen) := by
      have hch_lt := oLL (by omega : 1 ≤ B) (fun i hi => by rw [Nat.add_assoc]; exact hva (pos' + i) (by omega) : VL B st.mem (a + pos') chunk)
      have h1 : oL B st.mem bufCur dlen + 1 ≤ B ^ dlen := by omega
      calc X < B ^ chunk + oL B st.mem bufCur dlen * B ^ chunk := by omega
        _ = (oL B st.mem bufCur dlen + 1) * B ^ chunk := by ring
        _ ≤ B ^ dlen * B ^ dlen := Nat.mul_le_mul h1 (Nat.pow_le_pow_right (by omega) hchunk_le)
        _ = B ^ (2 * dlen) := by rw [← pow_add, two_mul]
    have hR_pos : 0 < R := by
      by_contra h0; have hR0 : R = 0 := by omega
      rw [hR0, zero_add, one_mul] at hR_gt
      have : B ^ dlen ≤ B ^ (dlen + s) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    calc X * R < B ^ (2 * dlen) * B ^ (s + 1) :=
          lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hX_lt2d hR_pos) (Nat.mul_le_mul_left _ hR_le_Bs1)
      _ = B ^ ((dlen + s) + (dlen + 1)) := by rw [← pow_add, show 2 * dlen + (s + 1) = (dlen + s) + (dlen + 1) by omega]
  refine Runs.seq (eval_callMulStmt (M := M) (B := B) (sb := sb) (k := kd + 1) (aPtr := bufTmp) (aLen := chunk + dlen)
    (bPtr := bufR) (bLen := s + 2) hB (hstd.of_eq (fun r hr => by rw [h35 r (by omega), h03 r (by omega) (by dsimp only [R3_POS]; omega) (by dsimp only [R3_CHUNK]; omega)]))
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [h35 RTB (by decide), h03 RTB (by decide) (by decide) (by decide), hsb])
    (by rw [h35 R3_L (by decide), h03 R3_L (by decide) (by decide) (by decide), hL])
    (by simp [eBufTmp, h35 R3B (by decide), h03 R3B (by decide) (by decide) (by decide), hbase, h35 R3L (by decide), h03 R3L (by decide) (by decide) (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp [h35 R3_CHUNK (by decide), hc3, h35 R3D (by decide), h03 R3D (by decide) (by decide) (by decide), hdlen]; repeat' apply And.intro <;> omega)
    (by simp [eBufR, h35 R3B (by decide), h03 R3B (by decide) (by decide) (by decide), hbase, h35 R3L (by decide), h03 R3L (by decide) (by decide) (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp [h35 R3_S (by decide), h03 R3_S (by decide) (by decide) (by decide), hS]; repeat' apply And.intro <;> omega)
    (by simp [eBufTmp, h35 R3B (by decide), h03 R3B (by decide) (by decide) (by decide), hbase, h35 R3L (by decide), h03 R3L (by decide) (by decide) (by decide), hLd, bufTmp, base, Ld])
    (by simp [h35 R3_CHUNK (by decide), hc3, h35 R3D (by decide), h03 R3D (by decide) (by decide) (by decide), hdlen])
    (by simp [eBufR, h35 R3B (by decide), h03 R3B (by decide) (by decide) (by decide), hbase, h35 R3L (by decide), h03 R3L (by decide) (by decide) (by decide), hLd, bufR, base, Ld])
    (by simp [h35 R3_S (by decide), h03 R3_S (by decide) (by decide) (by decide), hS])
    (by rw [hL_eq]; omega) (by rw [hL_eq]; omega)
    (Or.inl (by rw [hL_eq]; omega)) (Or.inl (by rw [hL_eq]; omega))
    hvTmp5 (hm5_out.valid hvR (Or.inl (by omega)))
    hM2 (by rw [hL_eq]; omega) (by omega) (by omega)) ?_
  intro s6 ⟨hr6, hm6, hvOut6, hvalOut6⟩
  have h36 : RE 59 s3 s6 := h35.trans (RE.mono (by decide) hr6)
  have hm6_out : ME sb (sb + 117 * Ld + 8) s5 s6 := by simpa [hL_eq, show 39 * (3 * Ld) = 117 * Ld by omega] using hm6
  have hvOut6' : VL B s6.mem bufOut (6 * Ld) := by
    simpa [hL_eq, bufOut, show 10 * (3 * Ld) = 30 * Ld by omega, show 2 * (3 * Ld) = 6 * Ld by omega] using hvOut6
  have hq_eq : oL B s6.mem (bufOut + (dlen + s)) (dlen + 1) = q := by
    have hfull : oL B s6.mem bufOut (6 * Ld) = X * R := by
      have := hvalOut6
      simp only [hL_eq, show 10 * (3 * Ld) = 30 * Ld by omega, show 2 * (3 * Ld) = 6 * Ld by omega] at this
      rw [this, hvalTmp5, hm5_out.val (Or.inl (by omega))]
    have htr := oLTL (by omega : (dlen + s) + (dlen + 1) ≤ 6 * Ld) (hfull.symm ▸ hXR_lt)
    exact (ofLimbs_div_pow (by omega) (fun i hi => hvOut6' i (by omega)) (htr.trans hfull)).symm
  refine Runs.seq (eval_runCopyStmt (M := M) (src := bufOut + (dlen + s)) (dst := bufR2) (len := dlen + 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [h36 RZ (by decide), h03 RZ (by decide) (by decide) (by decide), hstd.z])
    (by rw [h36 RO (by decide), h03 RO (by decide) (by decide) (by decide), hstd.one])
    (by simp [eBufOut, h36 RTB (by decide), h03 RTB (by decide) (by decide) (by decide), hsb, h36 R3L (by decide), h03 R3L (by decide) (by decide) (by decide), hLd, h36 R3D (by decide), h03 R3D (by decide) (by decide) (by decide), hdlen, h36 R3_S (by decide), h03 R3_S (by decide) (by decide) (by decide), hS]; repeat' apply And.intro <;> omega)
    (by simp [eBufR2, h36 R3B (by decide), h03 R3B (by decide) (by decide) (by decide), hbase, h36 R3L (by decide), h03 R3L (by decide) (by decide) (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp [h36 R3D (by decide), h03 R3D (by decide) (by decide) (by decide), hdlen]; repeat' apply And.intro <;> omega)
    (by simp [eBufOut, h36 RTB (by decide), h03 RTB (by decide) (by decide) (by decide), hsb, h36 R3L (by decide), h03 R3L (by decide) (by decide) (by decide), hLd, h36 R3D (by decide), h03 R3D (by decide) (by decide) (by decide), hdlen, h36 R3_S (by decide), h03 R3_S (by decide) (by decide) (by decide), hS, bufOut, Ld])
    (by simp [eBufR2, h36 R3B (by decide), h03 R3B (by decide) (by decide) (by decide), hbase, h36 R3L (by decide), h03 R3L (by decide) (by decide) (by decide), hLd, bufR2, base, Ld])
    (by simp [h36 R3D (by decide), h03 R3D (by decide) (by decide) (by decide), hdlen]) (Or.inl (by omega)) (by omega)) ?_
  intro s7 ⟨hr7, hm7⟩
  have h37 : RE 59 s3 s7 := h36.trans (RE.mono (by decide) hr7)
  have hm7_R2 : ∀ i < dlen + 1, s7.mem (bufR2 + i) = s6.mem (bufOut + (dlen + s) + i) := fun i hi => by
    rw [hm7 _]; simp [show bufR2 ≤ bufR2 + i ∧ bufR2 + i < bufR2 + (dlen + 1) by omega]
  have hvR2_7 : VL B s7.mem bufR2 (dlen + 1) := fun i hi => by
    rw [hm7_R2 i hi, Nat.add_assoc]; exact hvOut6' (dlen + s + i) (by omega)
  have hvalR2_7 : oL B s7.mem bufR2 (dlen + 1) = q := (oLCS hm7_R2).trans hq_eq
  have hm7_base : ∀ a, base ≤ a → a < base + 6 * Ld → s7.mem a = st.mem a := fun a h1 h2 => by
    simp only [hm7 a, show ¬ (bufR2 ≤ a ∧ a < bufR2 + (dlen + 1)) by omega, and_self, ↓reduceIte,
      hm6_out a (Or.inr (by omega)), hm5_out a (Or.inl (by omega))]
  refine Runs.seq (eval_callMulStmt (M := M) (B := B) (sb := sb) (k := kd + 1) (aPtr := bufR2) (aLen := dlen + 1)
    (bPtr := base) (bLen := dlen) hB (hstd.of_eq (fun r hr => by rw [h37 r (by omega), h03 r (by omega) (by dsimp only [R3_POS]; omega) (by dsimp only [R3_CHUNK]; omega)]))
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [h37 RTB (by decide), h03 RTB (by decide) (by decide) (by decide), hsb])
    (by rw [h37 R3_L (by decide), h03 R3_L (by decide) (by decide) (by decide), hL])
    (by simp [eBufR2, h37 R3B (by decide), h03 R3B (by decide) (by decide) (by decide), hbase, h37 R3L (by decide), h03 R3L (by decide) (by decide) (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp [h37 R3D (by decide), h03 R3D (by decide) (by decide) (by decide), hdlen]; repeat' apply And.intro <;> omega)
    (by simp [eBufD, h37 R3B (by decide), h03 R3B (by decide) (by decide) (by decide), hbase]; omega)
    (by simp [h37 R3D (by decide), h03 R3D (by decide) (by decide) (by decide), hdlen]; omega)
    (by simp [eBufR2, h37 R3B (by decide), h03 R3B (by decide) (by decide) (by decide), hbase, h37 R3L (by decide), h03 R3L (by decide) (by decide) (by decide), hLd, bufR2, base, Ld])
    (by simp [h37 R3D (by decide), h03 R3D (by decide) (by decide) (by decide), hdlen])
    (by simp [eBufD, h37 R3B (by decide), h03 R3B (by decide) (by decide) (by decide), hbase, base])
    (by simp [h37 R3D (by decide), h03 R3D (by decide) (by decide) (by decide), hdlen])
    (by rw [hL_eq]; omega) (by rw [hL_eq]; omega)
    (Or.inl (by rw [hL_eq]; omega)) (Or.inl (by rw [hL_eq]; omega))
    hvR2_7 (fun i hi => by rw [hm7_base _ (by omega) (by omega)]; exact hvD i (by omega))
    hM2 (by rw [hL_eq]; omega) (by omega) (by omega)) ?_
  intro s8 ⟨hr8, hm8, hvOut8, hvalOut8⟩
  have h38 : RE 59 s3 s8 := h37.trans (RE.mono (by decide) hr8)
  have hm8_out : ME sb (sb + 117 * Ld + 8) s7 s8 := by simpa [hL_eq, show 39 * (3 * Ld) = 117 * Ld by omega] using hm8
  have hvOut8' : VL B s8.mem bufOut (6 * Ld) := by
    simpa [hL_eq, bufOut, show 10 * (3 * Ld) = 30 * Ld by omega, show 2 * (3 * Ld) = 6 * Ld by omega] using hvOut8
  have hvalOut8' : oL B s8.mem bufOut (chunk + dlen) = q * D := by
    have hfull : oL B s8.mem bufOut (6 * Ld) = q * D := by
      have := hvalOut8
      simp only [hL_eq, show 10 * (3 * Ld) = 30 * Ld by omega, show 2 * (3 * Ld) = 6 * Ld by omega] at this
      rw [this, hvalR2_7, oLCS (fun i hi => hm7_base _ (by omega) (by omega))]
    have hX_lt_cd : X < B ^ (chunk + dlen) := by
      rw [← hvalTmp5]; exact oLL (by omega) hvTmp5
    have hlt : q * D < B ^ (chunk + dlen) := lt_of_le_of_lt hq_le hX_lt_cd
    exact (oLTL (by omega : chunk + dlen ≤ 6 * Ld) (hfull.symm ▸ hlt)).trans hfull
  have hm8_Tmp : ∀ i < chunk + dlen, s8.mem (bufTmp + i) = s5.mem (bufTmp + i) := fun i hi => by
    rw [hm8_out _ (Or.inr (by omega)), hm7 _]
    simp only [show ¬ (bufR2 ≤ bufTmp + i ∧ bufTmp + i < bufR2 + (dlen + 1)) by omega, and_self, ↓reduceIte]
    exact hm6_out _ (Or.inr (by omega))
  refine Runs.seq (erSI (M := M) (B := B) (dst := bufTmp) (sub := bufOut) (len := chunk + dlen)
    (by omega) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (hstd.of_eq (fun r hr => by rw [h38 r (by omega), h03 r (by omega) (by dsimp only [R3_POS]; omega) (by dsimp only [R3_CHUNK]; omega)]))
    (by simp [eBufTmp, h38 R3B (by decide), h03 R3B (by decide) (by decide) (by decide), hbase, h38 R3L (by decide), h03 R3L (by decide) (by decide) (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp [eBufOut, h38 RTB (by decide), h03 RTB (by decide) (by decide) (by decide), hsb, h38 R3L (by decide), h03 R3L (by decide) (by decide) (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp [h38 R3_CHUNK (by decide), hc3, h38 R3D (by decide), h03 R3D (by decide) (by decide) (by decide), hdlen]; repeat' apply And.intro <;> omega)
    (by simp [eBufTmp, h38 R3B (by decide), h03 R3B (by decide) (by decide) (by decide), hbase, h38 R3L (by decide), h03 R3L (by decide) (by decide) (by decide), hLd, bufTmp, base, Ld])
    (by simp [eBufOut, h38 RTB (by decide), h03 RTB (by decide) (by decide) (by decide), hsb, h38 R3L (by decide), h03 R3L (by decide) (by decide) (by decide), hLd, bufOut, Ld])
    (by simp [h38 R3_CHUNK (by decide), hc3, h38 R3D (by decide), h03 R3D (by decide) (by decide) (by decide), hdlen])
    (Or.inr (Or.inl (by omega)))
    (fun i hi => by rw [hm8_Tmp i hi]; exact hvTmp5 i hi)
    (fun i hi => hvOut8' i (by omega))
    (by rw [oLCS hm8_Tmp, hvalTmp5, hvalOut8']; exact hq_le)
    (by omega) (by omega)) ?_
  intro s9 ⟨hr9, hm9, hvTmp9, hvalTmp9⟩
  have h39 : RE 59 s3 s9 := h38.trans (RE.mono (by decide) hr9)
  rw [oLCS hm8_Tmp, hvalTmp5, hvalOut8'] at hvalTmp9
  have hrem1_lt_Bd1 : X - q * D < B ^ (dlen + 1) := by
    have : 2 * D < B * B ^ dlen := by nlinarith
    rw [pow_succ']; omega
  have hvalTmp9_d1 : oL B s9.mem bufTmp (dlen + 1) = X - q * D := by
    have := oLTL (by omega : dlen + 1 ≤ chunk + dlen) (by rw [hvalTmp9]; exact hrem1_lt_Bd1)
    rw [this, hvalTmp9]
  have hm9_base : ∀ a, base ≤ a → a < base + 6 * Ld → s9.mem a = st.mem a := fun a h1 h2 => by
    rw [hm9 a (Or.inl (by omega)), hm8_out a (Or.inr (by omega)), hm7_base a h1 h2]
  refine Runs.seq (ebAS (M := M) (B := B) (base := base) (Ld := Ld) (dlen := dlen)
    (rBuf := 0) (rLen := 0) (incR := false) (rBufExpr := eC 0) (rLenExpr := eC 0) hB
    (hstd.of_eq (fun r hr => by rw [h39 r (by omega), h03 r (by omega) (by dsimp only [R3_POS]; omega) (by dsimp only [R3_CHUNK]; omega)]))
    (by rw [h39 R3B (by decide), h03 R3B (by decide) (by decide) (by decide), hbase])
    (by rw [h39 R3L (by decide), h03 R3L (by decide) (by decide) (by decide), hLd])
    (by rw [h39 R3D (by decide), h03 R3D (by decide) (by decide) (by decide), hdlen])
    hdlen_le hLd_ge (by simp) (by simp) (by simp) (by simp)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
    (fun i hi => hvTmp9 i (by omega)) (fun i hi => by rw [hm9_base _ (by omega) (by omega)]; exact hvD i hi)
    (by rw [hm9_base _ (by omega) (by omega)]; exact hD0)
    (by rw [hvalTmp9_d1, oLCS (fun i hi => hm9_base _ (by omega) (by omega))]; exact hq_lt2)
    (fun h => by cases h) (fun h => by cases h) (by omega) (by simp; omega)) ?_
  intro s10 ⟨hr10, hm10, hvTmp10, hvalTmp10, _⟩
  have h310 := h39.trans hr10
  rw [hvalTmp9_d1, oLCS (fun i hi => hm9_base _ (by omega) (by omega))] at hvalTmp10
  refine Runs.weaken (eval_runCopyStmt (M := M) (src := bufTmp) (dst := bufCur) (len := dlen)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [h310 RZ (by decide), h03 RZ (by decide) (by decide) (by decide), hstd.z])
    (by rw [h310 RO (by decide), h03 RO (by decide) (by decide) (by decide), hstd.one])
    (by simp [eBufTmp, h310 R3B (by decide), h03 R3B (by decide) (by decide) (by decide), hbase, h310 R3L (by decide), h03 R3L (by decide) (by decide) (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp [eBufCur, h310 R3B (by decide), h03 R3B (by decide) (by decide) (by decide), hbase, h310 R3L (by decide), h03 R3L (by decide) (by decide) (by decide), hLd]; repeat' apply And.intro <;> omega)
    (by simp [h310 R3D (by decide), h03 R3D (by decide) (by decide) (by decide), hdlen]; omega)
    (by simp [eBufTmp, h310 R3B (by decide), h03 R3B (by decide) (by decide) (by decide), hbase, h310 R3L (by decide), h03 R3L (by decide) (by decide) (by decide), hLd, bufTmp, base, Ld])
    (by simp [eBufCur, h310 R3B (by decide), h03 R3B (by decide) (by decide) (by decide), hbase, h310 R3L (by decide), h03 R3L (by decide) (by decide) (by decide), hLd, bufCur, base, Ld])
    (by simp [h310 R3D (by decide), h03 R3D (by decide) (by decide) (by decide), hdlen])
    (Or.inl (by omega)) (by omega)) (le_refl _) ?_
  intro s11 ⟨hr11, hm11⟩
  have h311 := h310.trans (RE.mono (by decide) hr11)
  refine ⟨fun r hr h1 h2 => by rw [h311 r hr, h03 r hr h1 h2], by rw [h311 R3_POS (by decide), hp3], ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hm11 x]; simp only [show ¬ (bufCur ≤ x ∧ x < bufCur + dlen) by omega, and_self, ↓reduceIte]
    rw [hm10 x (by omega) (fun h => by cases h), hm9 x (by omega), hm8_out x (by omega), hm7 x]
    simp only [show ¬ (bufR2 ≤ x ∧ x < bufR2 + (dlen + 1)) by omega, and_self, ↓reduceIte]
    rw [hm6_out x (by omega), hm5_out x (by omega)]
  · intro i hi
    rw [hm11 _, if_neg (by omega), hm10 _ (Or.inl (by omega)) (fun h => by cases h), hm9_base _ (by omega) (by omega)]
  · intro i hi
    rw [hm11 _, if_neg (by omega), hm10 _ (Or.inl (by omega)) (fun h => by cases h), hm9_base _ (by omega) (by omega)]
  · intro i hi
    rw [hm11 _, if_pos (by omega), Nat.add_sub_cancel_left]
    exact hvTmp10 i hi
  · have hcur11 : oL B s11.mem bufCur dlen = oL B s10.mem bufTmp dlen :=
      oLCS (fun i hi => by
        rw [hm11 _]; simp only [show bufCur ≤ bufCur + i ∧ bufCur + i < bufCur + dlen by omega, and_self, ↓reduceIte, Nat.add_sub_cancel_left])
    rw [hcur11, hvalTmp10]
    have hX_mod : (if X - q * D < D then X - q * D else X - q * D - D) = X % D := by
      split_ifs with hlt
      · have h1 : X = (X - q * D) + q * D := by omega
        conv_rhs => rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      · have hlt2 : X - q * D - D < D := by omega
        have h1 : X = (X - q * D - D) + (q + 1) * D := by rw [add_mul, one_mul]; omega
        conv_rhs => rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt2]
    rw [hX_mod]
    have hsplit : oL B st.mem (a + pos') (la - pos') =
        oL B st.mem (a + pos') chunk + oL B st.mem (a + pos) (la - pos) * B ^ chunk := by
      have : la - pos' = chunk + (la - pos) := by omega
      rw [this, ofLimbs_add, show a + pos' + chunk = a + pos by omega]
    rw [hsplit]; dsimp only [X]; rw [hcur_eq]
    calc (oL B st.mem (a + pos') chunk + oL B st.mem (a + pos) (la - pos) % D * B ^ chunk) % D
        = (oL B st.mem (a + pos') chunk % D + (oL B st.mem (a + pos) (la - pos) % D * B ^ chunk) % D) % D := Nat.add_mod _ _ _
      _ = (oL B st.mem (a + pos') chunk % D + (oL B st.mem (a + pos) (la - pos) * B ^ chunk) % D) % D := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (oL B st.mem (a + pos') chunk + oL B st.mem (a + pos) (la - pos) * B ^ chunk) % D := (Nat.add_mod _ _ _).symm
lemma eval_biRemBarrettLoop {M B sb a la kd dlen s : ℕ}
    (hB : 32 ≤ B) (hM4 : B ^ 4 + 1000 < M)
    (hdlen_ge : 3 ≤ dlen) (hdlen_le : dlen ≤ 3 ^ kd)
    (hs_ge : dlen ≤ s) (hs_lt : s < 2 * dlen)
    (hdisjA : sb + 140 * 3 ^ kd + 50 ≤ a ∨ a + la ≤ sb)
    (hM_a : a + la + 100 < M) (hM_sb : sb + 140 * 3 ^ kd + 50 < M) :
    ∀ (steps pos : ℕ) (st : State),
      pos ≤ steps * dlen → pos ≤ la →
      SR B st → st.reg RTB = sb → st.reg R_IN_A = a →
      st.reg R3L = 3 ^ kd → st.reg R3_L = 3 ^ (kd + 1) →
      st.reg R3B = sb + 120 * 3 ^ kd + 20 →
      st.reg R3D = dlen → st.reg R3_S = s → st.reg R3_POS = pos →
      VL B st.mem a la →
      VL B st.mem (sb + 120 * 3 ^ kd + 20) (dlen + 1) →
      1 ≤ st.mem (sb + 120 * 3 ^ kd + 20 + (dlen - 1)) →
      st.mem (sb + 120 * 3 ^ kd + 20 + dlen) = 0 →
      VL B st.mem (sb + 120 * 3 ^ kd + 20 + 2 * 3 ^ kd) (s + 2) →
      oL B st.mem (sb + 120 * 3 ^ kd + 20 + 2 * 3 ^ kd) (s + 2) *
        oL B st.mem (sb + 120 * 3 ^ kd + 20) dlen ≤ B ^ (dlen + s) →
      B ^ (dlen + s) <
        (oL B st.mem (sb + 120 * 3 ^ kd + 20 + 2 * 3 ^ kd) (s + 2) + 1) *
          oL B st.mem (sb + 120 * 3 ^ kd + 20) dlen →
      VL B st.mem (sb + 120 * 3 ^ kd + 20 + 9 * 3 ^ kd) dlen →
      oL B st.mem (sb + 120 * 3 ^ kd + 20 + 9 * 3 ^ kd) dlen =
        oL B st.mem (a + pos) (la - pos) % oL B st.mem (sb + 120 * 3 ^ kd + 20) dlen →
      Runs M (.whileLT RZ R3_POS biRemBarrettStepStmt) st (steps * (52000 * 5 ^ kd + 2) + 2) fun st' =>
        RE 52 st st' ∧
        (∀ r < 59, r ≠ R3_POS → r ≠ R3_CHUNK → st'.reg r = st.reg r) ∧
        ME sb (sb + 120 * 3 ^ kd + 20 + 13 * 3 ^ kd) st st' ∧
        VL B st'.mem (sb + 120 * 3 ^ kd + 20 + 9 * 3 ^ kd) dlen ∧
        oL B st'.mem (sb + 120 * 3 ^ kd + 20 + 9 * 3 ^ kd) dlen =
          oL B st.mem a la % oL B st.mem (sb + 120 * 3 ^ kd + 20) dlen := by
  intro steps
  induction steps with
  | zero =>
      intro pos st hpos0 _ hstd _ _ _ _ _ _ _ hpos _ _ _ _ _ _ _ hvCur hcur_eq
      have hp0 : pos = 0 := by omega
      subst hp0
      refine Runs.weaken (runs_whileLT_done (by rw [hstd.z, hpos]) ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, hvCur, ?_⟩) (by omega) (fun _ h => h)
      simpa using hcur_eq
  | succ m ih =>
      intro pos st hpos_le_sd hpos_le hstd hsb ha hLd hL hbase hdlen hS hpos hva hvD hD_top hD0 hvR hR_le hR_gt hvCur hcur_eq
      by_cases hp0 : pos = 0
      · subst hp0
        refine Runs.weaken (runs_whileLT_done (by rw [hstd.z, hpos])
          ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, hvCur, by simpa using hcur_eq⟩)
          (by omega) (fun _ h => h)
      · have hpos_pos : 0 < pos := by omega
        refine Runs.weaken (runs_whileLT_step (T2 := m * (52000 * 5 ^ kd + 2) + 2) (by rw [hstd.z, hpos]; exact hpos_pos)
          (eval_biRemBarrettStepStmt hB hM4 hstd hsb ha hLd hL hbase hdlen hS hpos
            hdlen_ge hdlen_le hs_ge hs_lt hpos_pos hpos_le hdisjA hva hvD hD_top hD0 hvR hR_le hR_gt hvCur hcur_eq hM_a hM_sb) ?_)
          (by rw [add_mul, one_mul]; omega) (fun _ h => h)
        intro s1 ⟨hr1, hp1, hm1, hD1, hR1, hvCur1, hcur1⟩
        have hA1 : ∀ i < la, s1.mem (a + i) = st.mem (a + i) := fun i hi =>
          hm1 _ (hdisjA.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
        have hD1_val : oL B s1.mem (sb + 120 * 3 ^ kd + 20) dlen = oL B st.mem (sb + 120 * 3 ^ kd + 20) dlen :=
          oLCS (fun i hi => hD1 i (by omega))
        have hR1_val : oL B s1.mem (sb + 120 * 3 ^ kd + 20 + 2 * 3 ^ kd) (s + 2) =
            oL B st.mem (sb + 120 * 3 ^ kd + 20 + 2 * 3 ^ kd) (s + 2) := oLCS hR1
        refine Runs.weaken (ih (pos - min pos dlen) s1 (by rw [Nat.succ_mul] at hpos_le_sd; omega) (by omega)
          (hstd.of_eq (fun r h => hr1 r (by omega) (by dsimp only [R3_POS]; omega) (by dsimp only [R3_CHUNK]; omega)))
          (by rw [hr1 RTB (by decide) (by decide) (by decide), hsb])
          (by rw [hr1 R_IN_A (by decide) (by decide) (by decide), ha])
          (by rw [hr1 R3L (by decide) (by decide) (by decide), hLd])
          (by rw [hr1 R3_L (by decide) (by decide) (by decide), hL])
          (by rw [hr1 R3B (by decide) (by decide) (by decide), hbase])
          (by rw [hr1 R3D (by decide) (by decide) (by decide), hdlen])
          (by rw [hr1 R3_S (by decide) (by decide) (by decide), hS]) hp1
          (fun i hi => by rw [hA1 i hi]; exact hva i hi)
          (fun i hi => by rw [hD1 i hi]; exact hvD i hi)
          (by rw [hD1 (dlen - 1) (by omega)]; exact hD_top)
          (by rw [hD1 dlen (by omega)]; exact hD0)
          (fun i hi => by rw [hR1 i hi]; exact hvR i hi)
          (by rw [hR1_val, hD1_val]; exact hR_le) (by rw [hR1_val, hD1_val]; exact hR_gt)
          hvCur1 (by
            rw [hD1_val, hcur1]
            congr 1; apply oLCS; intro i hi
            rw [Nat.add_assoc]; exact (hA1 _ (by omega)).symm)) (le_refl _) ?_
        intro s2 ⟨_, hr2, hm2, hvCur2, hcur2⟩
        rw [hD1_val, oLCS hA1] at hcur2
        exact ⟨fun r hr => (hr2 r (by omega) (by dsimp only [R3_POS]; omega) (by dsimp only [R3_CHUNK]; omega)).trans
            (hr1 r (by omega) (by dsimp only [R3_POS]; omega) (by dsimp only [R3_CHUNK]; omega)),
          fun r hr h1 h2 => (hr2 r hr h1 h2).trans (hr1 r hr h1 h2), hm1.trans hm2, hvCur2, hcur2⟩
def biRemTopStmt : Stmt :=
  stmts [
    biNormLenStmt R_IN_B R_IN_LB R3D,
    .ifLT R3D RTH biRemSmallStmt (stmts [
      pow3CeilStmt R3D R3L,
      hSet R3_L (eM (eC 3) (eR R3L)),
      hSet R3B (eA (eA (eR RTB) (eM (eC 120) (eR R3L))) (eC 20)),
      runZeroStmt eBufD (eA (eR R3D) (eC 1)),
      runCopyStmt (eR R_IN_B) eBufD (eR R3D),
      biRemNewtonInitStmt,
      .whileLT R3_S R3D biRemNewtonStepStmt,
      runZeroStmt eBufCur (eR R3D),
      hSet R3_POS (eR R_IN_LA),
      .whileLT RZ R3_POS biRemBarrettStepStmt,
      bZS R_IN_O R_IN_LB,
      runCopyStmt eBufCur (eR R_IN_O) (eR R3D)
    ])
  ]
lemma barrett_chunk_work_bound {la lb dlen kd k : ℕ}
    (hdlen_ge : 3 ≤ dlen) (hdlen_lb : dlen ≤ lb) (hkd : kd = p3C dlen) (hk : k = p3C lb) :
    (la / dlen + 1) * 5 ^ kd ≤ (3 * (la / lb) + 4) * 5 ^ k := by
  have hkd_le : kd ≤ k := by rw [hkd, hk]; exact pow3CeilExp_mono hdlen_lb
  have h3kd_lt : 3 ^ kd < 3 * dlen := by rw [hkd]; exact three_pow_ceilExp_lt_mul3 (by omega)
  have hlb_le : lb ≤ 3 ^ k := by rw [hk]; exact le_three_pow_ceilExp lb
  have hla_lt : la < (la / lb + 1) * lb := by
    have h1 := Nat.div_add_mod la lb
    have h2 : la % lb < lb := Nat.mod_lt la (by omega)
    rw [add_mul, one_mul, mul_comm lb (la / lb)] at *; omega
  have hpow_diff : 3 ^ k = 3 ^ kd * 3 ^ (k - kd) := by rw [← pow_add, Nat.add_sub_of_le hkd_le]
  have h5_diff : 5 ^ k = 5 ^ kd * 5 ^ (k - kd) := by rw [← pow_add, Nat.add_sub_of_le hkd_le]
  have h3_le_5 : 3 ^ (k - kd) ≤ 5 ^ (k - kd) := three_pow_le_five_pow (k - kd)
  have hlb_bound : lb ≤ 3 * dlen * 5 ^ (k - kd) := by
    calc lb ≤ 3 ^ k := hlb_le
      _ = 3 ^ kd * 3 ^ (k - kd) := hpow_diff
      _ ≤ (3 * dlen) * 5 ^ (k - kd) := Nat.mul_le_mul (le_of_lt h3kd_lt) h3_le_5
  have hdiv_bound : la / dlen ≤ 3 * (la / lb + 1) * 5 ^ (k - kd) := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < dlen)]
    have h1 : la ≤ (la / lb + 1) * (3 * dlen * 5 ^ (k - kd)) :=
      le_trans (le_of_lt hla_lt) (Nat.mul_le_mul_left _ hlb_bound)
    calc la ≤ (la / lb + 1) * (3 * dlen * 5 ^ (k - kd)) := h1
      _ = dlen * (3 * (la / lb + 1) * 5 ^ (k - kd)) := by ring
      _ ≤ dlen * (3 * (la / lb + 1) * 5 ^ (k - kd)) + (dlen - 1) := Nat.le_add_right _ _
  have h5_mono : 5 ^ kd ≤ 5 ^ k := Nat.pow_le_pow_right (by decide) hkd_le
  calc (la / dlen + 1) * 5 ^ kd
      = (la / dlen) * 5 ^ kd + 5 ^ kd := by ring
    _ ≤ (3 * (la / lb + 1) * 5 ^ (k - kd)) * 5 ^ kd + 5 ^ k := Nat.add_le_add (Nat.mul_le_mul_right _ hdiv_bound) h5_mono
    _ = 3 * (la / lb + 1) * (5 ^ kd * 5 ^ (k - kd)) + 5 ^ k := by ring
    _ = (3 * (la / lb) + 4) * 5 ^ k := by rw [← h5_diff]; ring
set_option maxHeartbeats 800000 in
lemma eval_biRemTopStmt {M B sb a la b lb o : ℕ} {st : State}
    (hB : 32 ≤ B) (hM4 : B ^ 4 + 1000 < M) (hstd : SR B st)
    (hsb : st.reg RTB = sb)
    (ha : st.reg R_IN_A = a) (hla : st.reg R_IN_LA = la)
    (hb : st.reg R_IN_B = b) (hlb : st.reg R_IN_LB = lb) (ho : st.reg R_IN_O = o)
    (hlb_pos : 1 ≤ lb) (hD_pos : 0 < oL B st.mem b lb)
    (hva : VL B st.mem a la) (hvb : VL B st.mem b lb)
    (hdisjA : sb + (160 * 3 ^ p3C lb + 220) ≤ a ∨ a + la ≤ sb)
    (hdisjB : sb + (160 * 3 ^ p3C lb + 220) ≤ b ∨ b + lb ≤ sb)
    (hdisjO : sb + (160 * 3 ^ p3C lb + 220) ≤ o ∨ o + lb ≤ sb)
    (hM_a : a + la + 100 < M) (hM_b : b + lb + 100 < M) (hM_o : o + lb + 100 < M)
    (hM_sb : sb + (160 * 3 ^ p3C lb + 220) + 100 < M) :
    let k := p3C lb
    let sz := 160 * 3 ^ k + 220
    Runs M biRemTopStmt st (300000 * (la / lb + lb.log2 + 2) * 5 ^ k) fun st' =>
      RE 52 st st' ∧
      (∀ x, (x < o ∨ o + lb ≤ x) → (x < sb ∨ sb + sz ≤ x) → st'.mem x = st.mem x) ∧
      VL B st'.mem o lb ∧
      oL B st'.mem o lb = oL B st.mem a la % oL B st.mem b lb := by
  set k := p3C lb
  set L := 3 ^ k
  set sz := 160 * L + 220
  have hlb_le : lb ≤ L := le_three_pow_ceilExp lb
  have h3_5 : L ≤ 5 ^ k := three_pow_le_five_pow k
  have hL_pos : 1 ≤ L := Nat.one_le_pow k 3 (by decide)
  unfold biRemTopStmt; dsimp only [stmts]
  obtain ⟨s1, t1, he1, ht1, hm1, hr1, hdlen_le, hdlen_top, hdlen_zero⟩ := eval_biNormLenStmt (M := M)
    (ptrReg := R_IN_B) (lenReg := R_IN_LB) (outReg := R3D)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hstd.z hstd.one hb hlb (by omega)
  set dlen := s1.reg R3D
  have h01 : RE 52 st s1 := fun r hr => hr1 r (by omega) (by dsimp only [R3D]; omega)
  have hD_eq : oL B st.mem b dlen = oL B st.mem b lb :=
    (oLZT hdlen_le hdlen_zero).symm
  have hdlen_pos : 1 ≤ dlen := by
    by_contra h0; push_neg at h0
    have hd0 : dlen = 0 := by omega
    rw [hd0, ofLimbs_zero] at hD_eq; omega
  have htop_pos : 1 ≤ st.mem (b + (dlen - 1)) := by
    rcases hdlen_top with h0 | hp
    · omega
    · omega
  by_cases hsmall : dlen < 3
  ·
    have hbr : s1.reg R3D < s1.reg RTH := by rw [h01 RTH (by decide), hstd.three]; exact hsmall
    obtain ⟨s2, t2, he2, ht2, hr2, hm2, hv2, hval2⟩ := eval_biRemSmallStmt (M := M) hB hM4 (h01.std (by decide) hstd)
      (by rw [h01 R_IN_A (by decide), ha]) (by rw [h01 R_IN_LA (by decide), hla])
      (by rw [h01 R_IN_B (by decide), hb]) (by rw [h01 R_IN_LB (by decide), hlb])
      (by rw [h01 R_IN_O (by decide), ho]) rfl hdlen_pos (by omega) hdlen_le
      (by rw [hm1]; exact hva) (by rw [hm1]; exact hvb) (by rw [hm1]; exact hD_eq) (by rw [hm1]; exact hD_pos)
      hM_a hM_b hM_o
    rw [hm1] at hval2
    have hla_le : la ≤ (la / lb + 1) * 5 ^ k := by
      have h1 := Nat.div_add_mod la lb
      have h2 : la % lb < lb := Nat.mod_lt la hlb_pos
      calc la = lb * (la / lb) + la % lb := h1.symm
        _ ≤ lb * (la / lb) + lb := by omega
        _ = (la / lb + 1) * lb := by ring
        _ ≤ (la / lb + 1) * 5 ^ k := Nat.mul_le_mul_left _ (le_trans hlb_le h3_5)
    refine ⟨s2, t1 + (1 + t2), Eval.seq he1 (Eval.ifLT_true hbr he2), ?_, h01.trans hr2,
      fun x hxo _ => by rw [hm2 x hxo, hm1], hv2, hval2⟩
    have h5_pos : 1 ≤ 5 ^ k := Nat.one_le_pow k 5 (by decide)
    nlinarith
  ·
    have hdlen_ge : 3 ≤ dlen := by omega
    have hge : ¬ (s1.reg R3D < s1.reg RTH) := by rw [h01 RTH (by decide), hstd.three]; omega
    set kd := p3C dlen
    set Ld := 3 ^ kd
    set base := sb + 120 * Ld + 20
    have hkd_le : kd ≤ k := pow3CeilExp_mono hdlen_le
    have hLd_le : Ld ≤ L := Nat.pow_le_pow_right (by decide) hkd_le
    have hdlen_le_Ld : dlen ≤ Ld := le_three_pow_ceilExp dlen
    have hkd_le_Ld : kd ≤ Ld := nat_le_three_pow kd
    have h5_mono : 5 ^ kd ≤ 5 ^ k := Nat.pow_le_pow_right (by decide) hkd_le
    have h3_5d : Ld ≤ 5 ^ kd := three_pow_le_five_pow kd
    have hM_sbd : sb + 140 * Ld + 50 < M := by omega
    have hdisjA_d : sb + 140 * Ld + 50 ≤ a ∨ a + la ≤ sb := hdisjA.imp (fun h => by omega) id
    have hdisjB_d : b + dlen ≤ base ∨ base + (dlen + 1) ≤ b := hdisjB.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))
    have hdisjO_cur : base + 9 * Ld + dlen ≤ o ∨ o + lb ≤ base + 9 * Ld := hdisjO.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
    clear hdisjA hdisjB hdisjO
    have hnewt_iters : dlen ≤ 1 * 2 ^ (lb.log2 + 1) := by
      have h1 : lb < 2 ^ (lb.log2 + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
      omega
    have hbar_steps : la ≤ (la / dlen + 1) * dlen := by
      have h1 := Nat.div_add_mod la dlen
      have h2 : la % dlen < dlen := Nat.mod_lt la (by omega)
      calc la = dlen * (la / dlen) + la % dlen := h1.symm
        _ ≤ dlen * (la / dlen) + dlen := by omega
        _ = (la / dlen + 1) * dlen := by ring
    have hbar_bound := barrett_chunk_work_bound (la := la) hdlen_ge hdlen_le (rfl : kd = p3C dlen) (rfl : k = p3C lb)
    have helse : Runs M (stmts [
        pow3CeilStmt R3D R3L,
        hSet R3_L (eM (eC 3) (eR R3L)),
        hSet R3B (eA (eA (eR RTB) (eM (eC 120) (eR R3L))) (eC 20)),
        runZeroStmt eBufD (eA (eR R3D) (eC 1)),
        runCopyStmt (eR R_IN_B) eBufD (eR R3D),
        biRemNewtonInitStmt,
        .whileLT R3_S R3D biRemNewtonStepStmt,
        runZeroStmt eBufCur (eR R3D),
        hSet R3_POS (eR R_IN_LA),
        .whileLT RZ R3_POS biRemBarrettStepStmt,
        bZS R_IN_O R_IN_LB,
        runCopyStmt eBufCur (eR R_IN_O) (eR R3D)
      ]) s1 ((3 * kd + 3) + (4 + (8 + ((8 * (dlen + 1) + 30) + ((12 * dlen + 45) + ((26000 * 5 ^ kd) +
        (((lb.log2 + 1) * (52000 * 5 ^ kd + 2) + 2) + ((8 * dlen + 30) + (2 + (((la / dlen + 1) * (52000 * 5 ^ kd + 2) + 2) +
        ((8 * lb + 4) + (12 * dlen + 45)))))))))))) fun sF =>
          RE 52 st sF ∧
          (∀ x, (x < o ∨ o + lb ≤ x) → (x < sb ∨ sb + sz ≤ x) → sF.mem x = st.mem x) ∧
          VL B sF.mem o lb ∧
          oL B sF.mem o lb = oL B st.mem a la % oL B st.mem b lb := by
      dsimp only [stmts]
      refine Runs.seq (eval_pow3CeilStmt (M := M) (s := dlen) (by decide) (by decide) (by omega) (by change Ld < M; omega)
        rfl (by rw [h01 RTH (by decide), hstd.three])) ?_
      intro s2 ⟨hm2, hLd2, hr2⟩
      change s2.reg R3L = Ld at hLd2
      have h02 : RE 52 st s2 := h01.trans (fun r h => hr2 r (by dsimp only [R3L]; omega))
      have hdlen2 : s2.reg R3D = dlen := by rw [hr2 R3D (by decide)]
      refine Runs.seq (rhS (M := M) (dst := R3_L) (e := eM (eC 3) (eR R3L)) (v := 3 ^ (kd + 1))
        (by decide) (by simp) (by rw [h02 RZ (by decide), hstd.z])
        (by simp [hLd2]; repeat' apply And.intro <;> omega)
        (by simp [hLd2, Ld, pow_succ']) (by rw [pow_succ']; omega)) ?_
      intro s3 ⟨hm3, hL3, hr3⟩
      have h03 : RE 52 st s3 := h02.trans (fun r h => hr3 r (by omega) (by dsimp only [R3_L]; omega))
      have hLd3 : s3.reg R3L = Ld := by rw [hr3 R3L (by decide) (by decide), hLd2]
      have hdlen3 : s3.reg R3D = dlen := by rw [hr3 R3D (by decide) (by decide), hdlen2]
      refine Runs.seq (rhS (M := M) (dst := R3B)
        (e := eA (eA (eR RTB) (eM (eC 120) (eR R3L))) (eC 20)) (v := base)
        (by decide) (by simp) (by rw [h03 RZ (by decide), hstd.z])
        (by simp [h03 RTB (by decide), hsb, hLd3]; repeat' apply And.intro <;> omega)
        (by simp [h03 RTB (by decide), hsb, hLd3, base, Ld]) (by omega)) ?_
      intro s4 ⟨hm4, hbase4, hr4⟩
      have h04 : RE 52 st s4 := h03.trans (fun r h => hr4 r (by omega) (by dsimp only [R3B]; omega))
      have hLd4 : s4.reg R3L = Ld := by rw [hr4 R3L (by decide) (by decide), hLd3]
      have hL4 : s4.reg R3_L = 3 ^ (kd + 1) := by rw [hr4 R3_L (by decide) (by decide), hL3]
      have hdlen4 : s4.reg R3D = dlen := by rw [hr4 R3D (by decide) (by decide), hdlen3]
      have hm04 : s4.mem = st.mem := by rw [hm4, hm3, hm2, hm1]
      refine Runs.seq (eval_runZeroStmt (M := M) (dst := base) (len := dlen + 1)
        (by decide) (by decide) (by decide) (by decide)
        (by rw [h04 RZ (by decide), hstd.z]) (by rw [h04 RO (by decide), hstd.one])
        (by simp [eBufD, hbase4]; omega) (by simp [hdlen4]; repeat' apply And.intro <;> omega)
        (by simp [eBufD, hbase4]) (by simp [hdlen4]) (by omega)) ?_
      intro s5 ⟨hr5, hm5⟩
      have h45 : RE 59 s4 s5 := RE.mono (by decide) hr5
      refine Runs.seq (eval_runCopyStmt (M := M) (src := b) (dst := base) (len := dlen)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by rw [h45 RZ (by decide), h04 RZ (by decide), hstd.z])
        (by rw [h45 RO (by decide), h04 RO (by decide), hstd.one])
        (by simp [h45 R_IN_B (by decide), h04 R_IN_B (by decide), hb]; omega)
        (by simp [eBufD, h45 R3B (by decide), hbase4]; omega)
        (by simp [h45 R3D (by decide), hdlen4]; omega)
        (by simp [h45 R_IN_B (by decide), h04 R_IN_B (by decide), hb])
        (by simp [eBufD, h45 R3B (by decide), hbase4])
        (by simp [h45 R3D (by decide), hdlen4]) (hdisjB_d.imp id (fun h => by omega)) (by omega)) ?_
      intro s6 ⟨hr6, hm6⟩
      have h46 : RE 59 s4 s6 := h45.trans (RE.mono (by decide) hr6)
      have hm6_out : ME base (base + (dlen + 1)) st s6 := fun x hx => by
        simp only [hm6 x, show ¬ (base ≤ x ∧ x < base + dlen) by omega, and_self, ↓reduceIte,
          hm5 x, show ¬ (base ≤ x ∧ x < base + (dlen + 1)) by omega, and_self, ↓reduceIte, hm04]
      have hm6_D : ∀ i < dlen, s6.mem (base + i) = st.mem (b + i) := fun i hi => by
        rw [hm6 _]; simp only [show base ≤ base + i ∧ base + i < base + dlen by omega, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
        rw [hm5 _]; simp only [show ¬ (base ≤ b + i ∧ b + i < base + (dlen + 1)) by rcases hdisjB_d with h | h <;> omega, and_self, ↓reduceIte, hm04]
      have hD6_0 : s6.mem (base + dlen) = 0 := by
        rw [hm6 _]; simp only [show ¬ (base ≤ base + dlen ∧ base + dlen < base + dlen) by omega, and_self, ↓reduceIte]
        rw [hm5 _]; simp only [show base ≤ base + dlen ∧ base + dlen < base + (dlen + 1) by omega, and_self, ↓reduceIte]
      have hvD6 : VL B s6.mem base (dlen + 1) := fun i hi => by
        by_cases hid : i < dlen
        · rw [hm6_D i hid]; exact hvb i (by omega)
        · have heq : i = dlen := by omega
          subst heq; rw [hD6_0]; omega
      have hD6_val : oL B s6.mem base dlen = oL B st.mem b lb :=
        (oLCS hm6_D).trans hD_eq
      refine Runs.seq (eval_biRemNewtonInitStmt (M := M) (B := B) (sb := sb) (kd := kd) (dlen := dlen)
        hB hM4 (hstd.of_eq (fun r hr => by rw [h46 r (by omega), h04 r (by omega)]))
        (by rw [h46 RTB (by decide), h04 RTB (by decide), hsb])
        (by rw [h46 R3L (by decide), hLd4]) (by rw [h46 R3_L (by decide), hL4])
        (by rw [h46 R3B (by decide), hbase4]) (by rw [h46 R3D (by decide), hdlen4])
        hdlen_ge hdlen_le_Ld hvD6 (by rw [hm6_D (dlen - 1) (by omega)]; exact htop_pos) hD6_0 hM_sbd) ?_
      intro s7 ⟨hr7, hS7, hm7, hD7, hvR7, hvE7, hinv7, hE7_lt⟩
      have hD7_val : oL B s7.mem base dlen = oL B s6.mem base dlen := oLCS (fun i hi => hD7 i (by omega))
      refine Runs.seq (eval_biRemNewtonLoop hB hM4 hdlen_ge hdlen_le_Ld hM_sbd (lb.log2 + 1) 1 s7
        (by decide) hnewt_iters (by omega)
        (hstd.of_eq (fun r hr => by rw [hr7 r (by omega) (by dsimp only [R3_S]; omega), h46 r (by omega), h04 r (by omega)]))
        (by rw [hr7 RTB (by decide) (by decide), h46 RTB (by decide), h04 RTB (by decide), hsb])
        (by rw [hr7 R3L (by decide) (by decide), h46 R3L (by decide), hLd4])
        (by rw [hr7 R3_L (by decide) (by decide), h46 R3_L (by decide), hL4])
        (by rw [hr7 R3B (by decide) (by decide), h46 R3B (by decide), hbase4])
        (by rw [hr7 R3D (by decide) (by decide), h46 R3D (by decide), hdlen4]) hS7
        (fun i hi => by rw [hD7 i hi]; exact hvD6 i hi)
        (by rw [hD7 (dlen - 1) (by omega), hm6_D (dlen - 1) (by omega)]; exact htop_pos)
        (by rw [hD7 dlen (by omega)]; exact hD6_0)
        hvR7 hvE7 (by rw [hD7_val]; exact hinv7) (by rw [hD7_val]; exact hE7_lt)) ?_
      intro s8 ⟨hr8, hS8_ge, hS8_lt, hm8, hD8, hvR8, hR8_le, hR8_gt⟩
      set s_fin := s8.reg R3_S
      have h48 : ∀ r < 59, r ≠ R3_S → s8.reg r = s4.reg r := fun r hr hne => by
        rw [hr8 r hr hne, hr7 r hr hne, h46 r hr]
      have hD8_val : oL B s8.mem base dlen = oL B st.mem b lb :=
        (oLCS (fun i hi => hD8 i (by omega))).trans (hD7_val.trans hD6_val)
      rw [hD7_val, hD6_val] at hR8_le hR8_gt
      refine Runs.seq (eval_runZeroStmt (M := M) (dst := base + 9 * Ld) (len := dlen)
        (by decide) (by decide) (by decide) (by decide)
        (by rw [h48 RZ (by decide) (by decide), h04 RZ (by decide), hstd.z])
        (by rw [h48 RO (by decide) (by decide), h04 RO (by decide), hstd.one])
        (by simp [eBufCur, h48 R3B (by decide) (by decide), hbase4, h48 R3L (by decide) (by decide), hLd4]; repeat' apply And.intro <;> omega)
        (by simp [h48 R3D (by decide) (by decide), hdlen4]; omega)
        (by simp [eBufCur, h48 R3B (by decide) (by decide), hbase4, h48 R3L (by decide) (by decide), hLd4, base, Ld])
        (by simp [h48 R3D (by decide) (by decide), hdlen4]) (by omega)) ?_
      intro s9 ⟨hr9, hm9⟩
      have h89 : RE 59 s8 s9 := RE.mono (by decide) hr9
      refine Runs.seq (rhS (M := M) (dst := R3_POS) (e := eR R_IN_LA) (v := la)
        (by decide) (by simp) (by rw [h89 RZ (by decide), h48 RZ (by decide) (by decide), h04 RZ (by decide), hstd.z])
        (by simp [h89 R_IN_LA (by decide), h48 R_IN_LA (by decide) (by decide), h04 R_IN_LA (by decide), hla]; omega)
        (by simp [h89 R_IN_LA (by decide), h48 R_IN_LA (by decide) (by decide), h04 R_IN_LA (by decide), hla]) (by omega)) ?_
      intro s10 ⟨hm10, hpos10, hr10⟩
      have h810 : ∀ r < 59, r ≠ R3_POS → s10.reg r = s8.reg r := fun r hr hne => by
        rw [hr10 r (by omega) hne, h89 r hr]
      have hm10_out : ME sb (base + 13 * Ld) st s10 := fun x hx => by
        simp only [hm10, hm9 x, show ¬ (base + 9 * Ld ≤ x ∧ x < base + 9 * Ld + dlen) by omega, and_self, ↓reduceIte,
          hm8 x hx, hm7 x hx, hm6_out x (by omega)]
      have hm10_base6 : ∀ x, base ≤ x → x < base + 6 * Ld → s10.mem x = s8.mem x := fun x h1 h2 => by
        simp only [hm10, hm9 x, show ¬ (base + 9 * Ld ≤ x ∧ x < base + 9 * Ld + dlen) by omega, and_self, ↓reduceIte]
      have hvCur10 : VL B s10.mem (base + 9 * Ld) dlen := fun i hi => by
        rw [hm10, hm9 _]; simp only [show base + 9 * Ld ≤ base + 9 * Ld + i ∧ base + 9 * Ld + i < base + 9 * Ld + dlen by omega, and_self, ↓reduceIte]; omega
      have hcur10 : oL B s10.mem (base + 9 * Ld) dlen = 0 := by
        unfold oL; apply Finset.sum_eq_zero; intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [hm10, hm9 _]; simp only [show base + 9 * Ld ≤ base + 9 * Ld + i ∧ base + 9 * Ld + i < base + 9 * Ld + dlen by omega, and_self, ↓reduceIte, zero_mul]
      have hD10_val : oL B s10.mem base dlen = oL B st.mem b lb :=
        (oLCS (fun i hi => hm10_base6 _ (by omega) (by omega))).trans hD8_val
      have hR10_val : oL B s10.mem (base + 2 * Ld) (s_fin + 2) = oL B s8.mem (base + 2 * Ld) (s_fin + 2) :=
        oLCS (fun i hi => hm10_base6 _ (by omega) (by omega))
      have hA10 : ∀ i < la, s10.mem (a + i) = st.mem (a + i) := fun i hi =>
        hm10_out _ (hdisjA_d.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
      refine Runs.seq (eval_biRemBarrettLoop hB hM4 hdlen_ge hdlen_le_Ld hS8_ge hS8_lt hdisjA_d hM_a hM_sbd
        (la / dlen + 1) la s10 hbar_steps (le_refl _)
        (hstd.of_eq (fun r hr => by rw [h810 r (by omega) (by dsimp only [R3_POS]; omega), h48 r (by omega) (by dsimp only [R3_S]; omega), h04 r (by omega)]))
        (by rw [h810 RTB (by decide) (by decide), h48 RTB (by decide) (by decide), h04 RTB (by decide), hsb])
        (by rw [h810 R_IN_A (by decide) (by decide), h48 R_IN_A (by decide) (by decide), h04 R_IN_A (by decide), ha])
        (by rw [h810 R3L (by decide) (by decide), h48 R3L (by decide) (by decide), hLd4])
        (by rw [h810 R3_L (by decide) (by decide), h48 R3_L (by decide) (by decide), hL4])
        (by rw [h810 R3B (by decide) (by decide), h48 R3B (by decide) (by decide), hbase4])
        (by rw [h810 R3D (by decide) (by decide), h48 R3D (by decide) (by decide), hdlen4])
        (by rw [h810 R3_S (by decide) (by decide)]) hpos10
        (fun i hi => by rw [hA10 i hi]; exact hva i hi)
        (fun i hi => by rw [hm10_base6 _ (by omega) (by omega), hD8 i hi, hD7 i hi]; exact hvD6 i hi)
        (by rw [hm10_base6 _ (by omega) (by omega), hD8 (dlen - 1) (by omega), hD7 (dlen - 1) (by omega), hm6_D (dlen - 1) (by omega)]; exact htop_pos)
        (by rw [hm10_base6 _ (by omega) (by omega), hD8 dlen (by omega), hD7 dlen (by omega)]; exact hD6_0)
        (fun i hi => by rw [hm10_base6 _ (by omega) (by omega)]; exact hvR8 i hi)
        (by rw [hR10_val, hD10_val]; exact hR8_le) (by rw [hR10_val, hD10_val]; exact hR8_gt)
        hvCur10 (by dsimp only [base, Ld] at hcur10; simp [hcur10, ofLimbs_zero])) ?_
      intro s11 ⟨hr11_52, hr11, hm11, hvCur11, hcur11⟩
      rw [oLCS hA10, hD10_val] at hcur11
      have h011 : RE 52 st s11 := fun r hr => by
        rw [hr11_52 r hr, h810 r (by omega) (by dsimp only [R3_POS]; omega),
          h48 r (by omega) (by dsimp only [R3_S]; omega), h04 r hr]
      have hstd11 := h011.std (by decide) hstd
      refine Runs.seq (rbZS (M := M) (ptrReg := R_IN_O) (lenReg := R_IN_LB)
        (by decide) (by decide) hstd11.z hstd11.one (by rw [h011 R_IN_O (by decide), ho]) (by rw [h011 R_IN_LB (by decide), hlb]) (by omega)) ?_
      intro s12 ⟨hr12, hm12⟩
      have h11_12 : RE 59 s11 s12 := RE.mono (by decide) hr12
      have h012 : RE 52 st s12 := h011.trans (RE.mono (by decide) hr12)
      refine Runs.weaken (eval_runCopyStmt (M := M) (src := base + 9 * Ld) (dst := o) (len := dlen)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by rw [h012 RZ (by decide), hstd.z]) (by rw [h012 RO (by decide), hstd.one])
        (by simp [eBufCur, h11_12 R3B (by decide), hr11 R3B (by decide) (by decide) (by decide), h810 R3B (by decide) (by decide), h48 R3B (by decide) (by decide), hbase4, h11_12 R3L (by decide), hr11 R3L (by decide) (by decide) (by decide), h810 R3L (by decide) (by decide), h48 R3L (by decide) (by decide), hLd4]; repeat' apply And.intro <;> omega)
        (by simp [h012 R_IN_O (by decide), ho]; omega)
        (by simp [h11_12 R3D (by decide), hr11 R3D (by decide) (by decide) (by decide), h810 R3D (by decide) (by decide), h48 R3D (by decide) (by decide), hdlen4]; omega)
        (by simp [eBufCur, h11_12 R3B (by decide), hr11 R3B (by decide) (by decide) (by decide), h810 R3B (by decide) (by decide), h48 R3B (by decide) (by decide), hbase4, h11_12 R3L (by decide), hr11 R3L (by decide) (by decide) (by decide), h810 R3L (by decide) (by decide), h48 R3L (by decide) (by decide), hLd4, base, Ld])
        (by simp [h012 R_IN_O (by decide), ho])
        (by simp [h11_12 R3D (by decide), hr11 R3D (by decide) (by decide) (by decide), h810 R3D (by decide) (by decide), h48 R3D (by decide) (by decide), hdlen4])
        (hdisjO_cur.imp id (fun h => by omega)) (by omega)) (le_refl _) ?_
      intro s13 ⟨hr13, hm13⟩
      refine ⟨h012.trans (RE.mono (by decide) hr13), ?_, ?_, ?_⟩
      · intro x hxo hxsb
        rw [hm13 x]; simp only [show ¬ (o ≤ x ∧ x < o + dlen) by omega, and_self, ↓reduceIte]
        rw [hm12 x]; simp only [show ¬ (o ≤ x ∧ x < o + lb) by omega, and_self, ↓reduceIte]
        rw [hm11 x (by omega), hm10_out x (by omega)]
      · intro i hi
        rw [hm13 _]
        by_cases hid : i < dlen
        · simp only [show o ≤ o + i ∧ o + i < o + dlen by omega, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
          rw [hm12 _]; simp only [show ¬ (o ≤ base + 9 * Ld + i ∧ base + 9 * Ld + i < o + lb) by rcases hdisjO_cur with h | h <;> omega, and_self, ↓reduceIte]
          exact hvCur11 i hid
        · simp only [show ¬ (o ≤ o + i ∧ o + i < o + dlen) by omega, and_self, ↓reduceIte]
          rw [hm12 _]; simp only [show o ≤ o + i ∧ o + i < o + lb by omega, and_self, ↓reduceIte]; omega
      · rw [oLZT hdlen_le (fun i h1 h2 => by
          rw [hm13 _]; simp only [show ¬ (o ≤ o + i ∧ o + i < o + dlen) by omega, and_self, ↓reduceIte]
          rw [hm12 _]; simp only [show o ≤ o + i ∧ o + i < o + lb by omega, and_self, ↓reduceIte]), ← hcur11]
        apply oLCS; intro i hi
        rw [hm13 _, if_pos (by omega), Nat.add_sub_cancel_left, hm12 _, if_neg (by rcases hdisjO_cur with h | h <;> omega)]
    obtain ⟨sF, tF, heF, htF, hregF, hmemF, hvF, hvalF⟩ := helse
    refine ⟨sF, t1 + (1 + tF + 1), Eval.seq he1 (Eval.ifLT_false hge heF), ?_, hregF, hmemF, hvF, hvalF⟩
    have h5_pos : 1 ≤ 5 ^ k := Nat.one_le_pow k 5 (by decide)
    have hbar_step_le : (la / dlen + 1) * (52000 * 5 ^ kd + 2) ≤ 52002 * ((3 * (la / lb) + 4) * 5 ^ k) := by
      have h1 : 52000 * 5 ^ kd + 2 ≤ 52002 * 5 ^ kd := by
        have : 1 ≤ 5 ^ kd := Nat.one_le_pow kd 5 (by decide); omega
      calc (la / dlen + 1) * (52000 * 5 ^ kd + 2)
          ≤ (la / dlen + 1) * (52002 * 5 ^ kd) := Nat.mul_le_mul_left _ h1
        _ = 52002 * ((la / dlen + 1) * 5 ^ kd) := by ring
        _ ≤ 52002 * ((3 * (la / lb) + 4) * 5 ^ k) := Nat.mul_le_mul_left _ hbar_bound
    have hnewt_le : (lb.log2 + 1) * (52000 * 5 ^ kd + 2) ≤ 52002 * (lb.log2 + 1) * 5 ^ k := by
      have h1 : 52000 * 5 ^ kd + 2 ≤ 52002 * 5 ^ k := by
        have : 1 ≤ 5 ^ kd := Nat.one_le_pow kd 5 (by decide); omega
      calc (lb.log2 + 1) * (52000 * 5 ^ kd + 2)
          ≤ (lb.log2 + 1) * (52002 * 5 ^ k) := Nat.mul_le_mul_left _ h1
        _ = 52002 * (lb.log2 + 1) * 5 ^ k := by ring
    nlinarith
end OMA.P_mo_104415_R1_H2_R1_H1
theorem OMA.solution : OMA.R_mo_104415_R1_H2_R1_H1_R1.H1 := by
  refine ⟨fun op => if op then OMA.P_mo_104415_R1_H2_R1_H1.biRemTopStmt.len else OMA.P_mo_104415_R1_H2_R1_H1.biMulTopStmt.len,
    300000,
    fun op pc => OMA.P_mo_104415_R1_H2_R1_H1.compile pc
      (if op then OMA.P_mo_104415_R1_H2_R1_H1.biRemTopStmt else OMA.P_mo_104415_R1_H2_R1_H1.biMulTopStmt),
    ?_, ?_⟩
  · intro op pc
    cases op <;> exact OMA.P_mo_104415_R1_H2_R1_H1.compile_length pc _
  · intro op P pc M B sb a la b lb o r m V D s k sz ol hc hB hM4 hregs hpos hv hdisj haddr
    have hc' : OMA.P_mo_104415_R1_H2_R1_H1.CodeAt P pc
        (OMA.P_mo_104415_R1_H2_R1_H1.compile pc
          (if op then OMA.P_mo_104415_R1_H2_R1_H1.biRemTopStmt else OMA.P_mo_104415_R1_H2_R1_H1.biMulTopStmt)) := hc
    obtain ⟨hz, h1, h2, h3, hBreg, hsb, ha, hla, hb, hlb, ho⟩ := hregs
    have hstd : OMA.P_mo_104415_R1_H2_R1_H1.SR B ⟨r, m⟩ := ⟨hz, h1, h2, h3, hBreg⟩
    cases op with
    | false =>
        dsimp only [V, D, s, k, sz, ol, Bool.false_eq_true, and_self, ↓reduceIte] at hc' hdisj haddr ⊢
        obtain ⟨st', t, hev, ht, hreg', hmem', hv', hval'⟩ :=
          OMA.P_mo_104415_R1_H2_R1_H1.eval_biMulTopStmt (M := M) (B := B) (st := ⟨r, m⟩)
            hB hM4 hstd hsb ha hla hb hlb ho hv.1 hv.2 hdisj.1 hdisj.2.1 hdisj.2.2
            haddr.1 haddr.2.1 haddr.2.2.1 haddr.2.2.2
        have hrun := OMA.P_mo_104415_R1_H2_R1_H1.eval_sound hev P pc hc'
        have ht' : t ≤ 300000 * 2 * 5 ^ OMA.P_mo_104415_R1_H2_R1_H1.p3C (max la lb) := by
          have : 1 ≤ 5 ^ OMA.P_mo_104415_R1_H2_R1_H1.p3C (max la lb) := Nat.one_le_pow _ 5 (by decide)
          omega
        exact ⟨t, st'.reg, st'.mem, ht', hrun, hreg', hmem', hv', hval'⟩
    | true =>
        dsimp only [V, D, s, k, sz, ol, and_self, ↓reduceIte] at hc' hpos hdisj haddr ⊢
        obtain ⟨hlb_pos, hD_pos⟩ := hpos rfl
        obtain ⟨st', t, hev, ht, hreg', hmem', hv', hval'⟩ :=
          OMA.P_mo_104415_R1_H2_R1_H1.eval_biRemTopStmt (M := M) (B := B) (st := ⟨r, m⟩)
            hB hM4 hstd hsb ha hla hb hlb ho hlb_pos hD_pos hv.1 hv.2 hdisj.1 hdisj.2.1 hdisj.2.2
            haddr.1 haddr.2.1 haddr.2.2.1 haddr.2.2.2
        have hrun := OMA.P_mo_104415_R1_H2_R1_H1.eval_sound hev P pc hc'
        exact ⟨t, st'.reg, st'.mem, ht, hrun, hreg', hmem', hv', hval'⟩
