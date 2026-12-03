import OMAReductions.R_wpc_factoring_in_p_R1
import Mathlib.Data.Fintype.OfMap

-- Step H2 of reduction wpc-factoring-in-p.R1 (reductions/wpc-factoring-in-p.R1.lean)
-- Credit: @julianibarz


-- Adapted from proofs/PolyTime.isPolyTime_primeFactorsList.R1.H4.lean.

namespace FactorMachineLift

open Turing.TM2

variable {K J Λ Λ' σ σ' : Type} {Γ : K → Type} {Γ' : J → Type}

/-- The stack/symbol embedding and register operations for a machine inside a caller. -/
structure Lift (Γ : K → Type) (Γ' : J → Type) (Λ Λ' σ σ' : Type) where
  stack : K ↪ J
  symbol : ∀ k, Γ k ≃ Γ' (stack k)
  label : Λ → Λ'
  exitLabel : Option Λ'
  read : σ' → σ
  write : σ' → σ → σ'
  read_write : ∀ w v, read (write w v) = v
  write_write : ∀ w v u, write (write w v) u = write w u

namespace Lift

variable (e : Lift Γ Γ' Λ Λ' σ σ')

def mapLabel : Option Λ → Option Λ'
  | none => e.exitLabel
  | some l => some (e.label l)

/-- Translate operations on the callee's stacks, registers and control labels. -/
def stmt : Stmt Γ Λ σ → Stmt Γ' Λ' σ'
  | .push k f q => .push (e.stack k) (fun w => e.symbol k (f (e.read w))) (stmt q)
  | .peek k f q => .peek (e.stack k)
      (fun w a => e.write w (f (e.read w) (a.map (e.symbol k).symm))) (stmt q)
  | .pop k f q => .pop (e.stack k)
      (fun w a => e.write w (f (e.read w) (a.map (e.symbol k).symm))) (stmt q)
  | .load f q => .load (fun w => e.write w (f (e.read w))) (stmt q)
  | .branch f qt qf => .branch (fun w => f (e.read w)) (stmt qt) (stmt qf)
  | .goto f => .goto (fun w => e.label (f (e.read w)))
  | .halt => match e.exitLabel with
    | none => .halt
    | some l => .goto (fun _ => l)

/-- The selected stacks encode the callee's stacks and every other stack retains its
contents from the start of the call. -/
structure StacksMatch (frozen : ∀ j, List (Γ' j))
    (s : ∀ k, List (Γ k)) (t : ∀ j, List (Γ' j)) : Prop where
  inside : ∀ k, t (e.stack k) = (s k).map (e.symbol k)
  outside : ∀ j, (∀ k, e.stack k ≠ j) → t j = frozen j

structure Matches (base : σ') (frozen : ∀ j, List (Γ' j))
    (c : Cfg Γ Λ σ) (C : Cfg Γ' Λ' σ') : Prop where
  label_eq : C.l = e.mapLabel c.l
  state_eq : C.var = e.write base c.var
  stack_eq : e.StacksMatch frozen c.stk C.stk

variable [DecidableEq K] [DecidableEq J]

theorem StacksMatch.update {frozen s t} (h : e.StacksMatch frozen s t)
    (k : K) (xs : List (Γ k)) :
    e.StacksMatch frozen (Function.update s k xs)
      (Function.update t (e.stack k) (xs.map (e.symbol k))) := by
  constructor
  · intro i
    by_cases hi : i = k
    · subst i
      simp
    · have hkey : e.stack i ≠ e.stack k := fun a => hi (e.stack.injective a)
      simpa [Function.update_of_ne hi, Function.update_of_ne hkey] using h.inside i
  · intro j hj
    have hkey : j ≠ e.stack k := (hj k).symm
    simpa [Function.update_of_ne hkey] using h.outside j hj

private theorem decode_head {α β : Type} (h : α ≃ β) (xs : List α) :
    ((xs.map h).head?).map h.symm = xs.head? := by
  cases xs <;> simp

/-- A source statement and its translation take exactly one step, including every nested
stack primitive before the next goto or halt. -/
theorem stepAux_stmt (q : Stmt Γ Λ σ) (base : σ') (frozen : ∀ j, List (Γ' j))
    (v : σ) (s : ∀ k, List (Γ k)) (t : ∀ j, List (Γ' j))
    (h : e.StacksMatch frozen s t) :
    e.Matches base frozen (stepAux q v s) (stepAux (e.stmt q) (e.write base v) t) := by
  induction q generalizing v s t with
  | push k f q ih =>
    simp only [stmt, stepAux, e.read_write, h.inside k]
    exact ih _ _ _ (h.update e k (f v :: s k))
  | peek k f q ih =>
    simp only [stmt, stepAux, e.read_write, e.write_write, h.inside k, decode_head]
    exact ih _ _ _ h
  | pop k f q ih =>
    simp only [stmt, stepAux, e.read_write, e.write_write, h.inside k, decode_head]
    simpa using ih _ _ _ (h.update e k (s k).tail)
  | load f q ih =>
    simp only [stmt, stepAux, e.read_write, e.write_write]
    exact ih _ _ _ h
  | branch f qt qf iht ihf =>
    simp only [stmt, stepAux, e.read_write]
    cases f v
    · exact ihf _ _ _ h
    · exact iht _ _ _ h
  | goto f =>
    exact ⟨by simp [stmt, stepAux, mapLabel, e.read_write], rfl, h⟩
  | halt =>
    cases hx : e.exitLabel with
    | none => exact ⟨by simp [stmt, stepAux, mapLabel, hx], by simp [stmt, stepAux, hx],
                       by simpa [stmt, stepAux, hx] using h⟩
    | some l => exact ⟨by simp [stmt, stepAux, mapLabel, hx], by simp [stmt, stepAux, hx],
                         by simpa [stmt, stepAux, hx] using h⟩

omit [DecidableEq K] [DecidableEq J] in
/-- The callee configuration, caller register base and untouched stacks determine the host. -/
theorem Matches.unique {base frozen c C D}
    (hc : e.Matches base frozen c C) (hd : e.Matches base frozen c D) : C = D := by
  have hl := hc.label_eq.trans hd.label_eq.symm
  have hv := hc.state_eq.trans hd.state_eq.symm
  have hs : C.stk = D.stk := by
    funext j
    by_cases hj : ∃ k, e.stack k = j
    · obtain ⟨k, rfl⟩ := hj
      exact (hc.stack_eq.inside k).trans (hd.stack_eq.inside k).symm
    · have hout : ∀ k, e.stack k ≠ j := fun k hk => hj ⟨k, hk⟩
      exact (hc.stack_eq.outside j hout).trans (hd.stack_eq.outside j hout).symm
  cases C
  cases D
  congr

variable {p : Λ → Stmt Γ Λ σ} {P : Λ' → Stmt Γ' Λ' σ'}

/-- A live transition produces an agreeing host configuration. The rest of the host
program, including the continuation's code, is unrestricted. -/
theorem step_matches (hprog : ∀ l, P (e.label l) = e.stmt (p l))
    {base frozen c d C} (hc : e.Matches base frozen c C) (hs : step p c = some d) :
    ∃ D, step P C = some D ∧ e.Matches base frozen d D := by
  cases c with
  | mk l v s =>
    cases l with
    | none => simp [step] at hs
    | some l =>
      cases C with
      | mk L V S =>
        have hL : L = some (e.label l) := hc.label_eq
        have hV : V = e.write base v := hc.state_eq
        subst L
        subst V
        have hd : stepAux (p l) v s = d := Option.some.inj hs
        subst d
        exact ⟨_, by simp [step, hprog], e.stepAux_stmt _ _ _ _ _ _ hc.stack_eq⟩

/-- Transfer an exact number of live transitions. An embedded halt may be a live
continuation label, so the statement ends on the same step as the callee. -/
theorem iterate_matches (hprog : ∀ l, P (e.label l) = e.stmt (p l))
    (n : ℕ) {base frozen c d C} (hc : e.Matches base frozen c C)
    (hs : (flip bind (step p))^[n] (some c) = some d) :
    ∃ D, (flip bind (step P))^[n] (some C) = some D ∧ e.Matches base frozen d D := by
  induction n generalizing c C with
  | zero =>
    have hd : c = d := Option.some.inj hs
    subst d
    exact ⟨C, rfl, hc⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hs ⊢
    change (flip bind (step p))^[n] (step p c) = some d at hs
    cases hnext : step p c with
    | none =>
      rw [hnext, Function.iterate_fixed (f := flip bind (step p)) (x := none) rfl n] at hs
      cases hs
    | some cnext =>
      obtain ⟨Cnext, hCnext, hmatch⟩ := e.step_matches hprog hc hnext
      obtain ⟨D, hsteps, hD⟩ := ih hmatch (hnext ▸ hs)
      exact ⟨D, by change (flip bind (step P))^[n] (step P C) = some D; rwa [hCnext], hD⟩

/-- Lift a time-bounded execution to named host configurations. Its step count is unchanged. -/
def evalsToInTime (hprog : ∀ l, P (e.label l) = e.stmt (p l))
    {base frozen c d C D budget} (hc : e.Matches base frozen c C)
    (hd : e.Matches base frozen d D)
    (run : StateTransition.EvalsToInTime (step p) c (some d) budget) :
    StateTransition.EvalsToInTime (step P) C (some D) budget where
  steps := run.steps
  steps_le_m := run.steps_le_m
  evals_in_steps := by
    obtain ⟨actual, ha, hactual⟩ := e.iterate_matches hprog run.steps hc run.evals_in_steps
    simpa only [hactual.unique e hd] using ha

end Lift

end FactorMachineLift

/- Compilation of finite-stack programs making calls to a Boolean-valued TM2 machine. -/

namespace FactorOracleMachine

open Turing FactorMachineLift StateTransition

structure OracleProgram where
  K : Type
  [kDec : DecidableEq K]
  [kFin : Fintype K]
  Λ : Type
  [lDec : DecidableEq Λ]
  [lFin : Fintype Λ]
  σ : Type
  [sFin : Fintype σ]
  k₀ : K
  k₁ : K
  arg : K
  main : Λ
  call : Λ
  resume : Λ
  initialState : σ
  m : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ

instance (C : OracleProgram) : DecidableEq C.K := C.kDec
instance (C : OracleProgram) : Fintype C.K := C.kFin
instance (C : OracleProgram) : DecidableEq C.Λ := C.lDec
instance (C : OracleProgram) : Fintype C.Λ := C.lFin
instance (C : OracleProgram) : Fintype C.σ := C.sFin

namespace OracleProgram

variable (C : OracleProgram)

abbrev Cfg := TM2.Cfg (fun _ : C.K => Bool) C.Λ C.σ

def tm : FinTM2 where
  K := C.K
  Γ _ := Bool
  Λ := C.Λ
  σ := C.σ
  k₀ := C.k₀
  k₁ := C.k₁
  main := C.main
  initialState := C.initialState
  m := C.m

variable (Q : FinTM2)

abbrev Index := C.K ⊕ (Q.K ⊕ Unit)
abbrev Register := C.σ × Q.σ × Option Bool
abbrev Alphabet : C.Index Q → Type := Sum.elim (fun _ => Bool) (Sum.elim Q.Γ (fun _ => Bool))
def tapes (s : C.K → List Bool) (t : ∀ k, List (Q.Γ k)) (b : List Bool) :
    ∀ j, List (C.Alphabet Q j)
  | .inl k => s k
  | .inr (.inl k) => t k
  | .inr (.inr _) => b

@[simp] private theorem tapes_c (s t b k) : C.tapes Q s t b (.inl k) = s k := rfl
@[simp] private theorem tapes_q (s t b k) : C.tapes Q s t b (.inr (.inl k)) = t k := rfl
@[simp] private theorem tapes_b (s t b) : C.tapes Q s t b (.inr (.inr ())) = b := rfl

@[simp] private theorem update_c (s t b k) (xs : List Bool) :
    Function.update (C.tapes Q s t b) (.inl k) xs = C.tapes Q (Function.update s k xs) t b := by
  funext j
  rcases j with i | i | u
  · by_cases h : i = k
    · subst i; simp [Function.update, tapes]
    · simp [Function.update, tapes, h]
  · simp [Function.update, tapes]
  · cases u; simp [Function.update, tapes]

@[simp] private theorem update_q (s t b k) (xs : List (Q.Γ k)) :
    Function.update (C.tapes Q s t b) (.inr (.inl k)) xs = C.tapes Q s (Function.update t k xs) b := by
  funext j
  rcases j with i | i | u
  · simp [Function.update, tapes]
  · by_cases h : i = k
    · subst i; simp [Function.update, tapes]
    · simp [Function.update, tapes, h]
  · cases u; simp [Function.update, tapes]

@[simp] private theorem update_b (s t b) (xs : List Bool) :
    Function.update (C.tapes Q s t b) (.inr (.inr ())) xs = C.tapes Q s t xs := by
  funext j
  rcases j with i | i | u
  · simp [Function.update, tapes]
  · simp [Function.update, tapes]
  · cases u; simp [Function.update, tapes]

end OracleProgram
end FactorOracleMachine

namespace FactorMachineBound

open Turing

private def pushes {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => pushes q
  | .branch _ q r => max (pushes q) (pushes r)
  | .goto _ | .halt => 0

private theorem stepAux_bound {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (j : K) :
    ((TM2.stepAux q v S).stk j).length ≤ (S j).length + pushes q := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, pushes]
    have h := ih v (Function.update S k (f v :: S k))
    by_cases heq : j = k
    · subst j
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
    · simp [Function.update_of_ne heq] at h
      omega
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    simp only [TM2.stepAux, pushes]
    have h := ih (f v (S k).head?) (Function.update S k (S k).tail)
    by_cases heq : j = k
    · subst j
      simpa only [Function.update_self] using h.trans
        (Nat.add_le_add_right (by simp) (pushes q))
    · simpa [Function.update_of_ne heq] using h
  | load f q ih => exact ih _ _
  | branch f q r ihq ihr =>
    cases he : f v <;> simp only [TM2.stepAux, he, cond_true, cond_false, pushes]
    · exact (ihr v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ihq v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f => simp [TM2.stepAux, pushes]
  | halt => simp [TM2.stepAux, pushes]

private def growth (M : FinTM2) : ℕ :=
  letI := M.ΛFin
  Finset.univ.sup fun l => pushes (M.m l)

private theorem step_bound (M : FinTM2) (x y : M.Cfg) (j : M.K) (h : M.step x = some y) :
    (y.stk j).length ≤ (x.stk j).length + growth M := by
  let _ := M.ΛFin
  rcases x with ⟨_ | l, v, S⟩
  · contradiction
  · change some (TM2.stepAux (M.m l) v S) = some y at h
    cases h
    exact (stepAux_bound (M.m l) v S j).trans
      (Nat.add_le_add_left (Finset.le_sup (f := fun l => pushes (M.m l)) (Finset.mem_univ l)) _)

private def stackLength (M : FinTM2) (j : M.K) : Option M.Cfg → ℕ
  | none => 0
  | some c => (c.stk j).length

private theorem iterate_bound (M : FinTM2) (j : M.K) (x : Option M.Cfg) (t : ℕ) :
    stackLength M j ((flip bind M.step)^[t] x) ≤ stackLength M j x + t * growth M := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, Nat.succ_mul]
    have hs : stackLength M j ((flip bind M.step) x) ≤ stackLength M j x + growth M := by
      cases x with
      | none => exact Nat.zero_le _
      | some c =>
        change stackLength M j (M.step c) ≤ _
        cases he : M.step c with
        | none => exact Nat.zero_le _
        | some c' => exact step_bound M c c' j he
    have h := ih ((flip bind M.step) x)
    omega

/-- A machine can grow any designated output by only a constant number of cells per step. -/
theorem output_length_le (M : FinTM2) : ∃ c : ℕ,
    ∀ (input : List (M.Γ M.k₀)) (output : List (M.Γ M.k₁)) (t : ℕ),
      TM2OutputsInTime M input (some output) t → output.length ≤ input.length + t * c := by
  refine ⟨growth M, ?_⟩
  intro input output t h
  have hbound := iterate_bound M M.k₁ (some (initList M input)) h.steps
  rw [h.evals_in_steps] at hbound
  have hin (k : M.K) : ((initList M input).stk k).length ≤ input.length := by
    by_cases he : k = M.k₀
    · subst k
      simp [initList]
    · simp [initList, he]
  change ((haltList M output).stk M.k₁).length ≤ _ at hbound
  simpa [haltList] using hbound.trans (Nat.add_le_add (hin M.k₁) (Nat.mul_le_mul_right _ h.steps_le_m))


end FactorMachineBound

namespace FactorWordOracle

open FactorOracleMachine Turing FactorMachineLift StateTransition

variable (C : OracleProgram)

/-- An atomic call can be used only with a validly encoded argument. -/
inductive Run {A B : Type} (encode : A → List Bool) (encodeOut : B → List Bool) (query : A → B) (cost : ℕ → ℕ) :
    C.Cfg → C.Cfg → ℕ → Prop
  | refl (c) : Run encode encodeOut query cost c c 0
  | normal {c d} (hc : c.l ≠ some C.call) (hs : TM2.step C.m c = some d) : Run encode encodeOut query cost c d 1
  | oracle (x : A) (v : C.σ) (s : C.K → List Bool) (h : s C.arg = encode x) :
      Run encode encodeOut query cost ⟨some C.call, v, s⟩
        ⟨some C.resume, v, Function.update s C.arg (encodeOut (query x))⟩
        (cost (encode x).length)
  | trans {a b c t u} : Run encode encodeOut query cost a b t → Run encode encodeOut query cost b c u →
      Run encode encodeOut query cost a c (t + u)
  | mono {a b t u} : Run encode encodeOut query cost a b t → t ≤ u → Run encode encodeOut query cost a b u

inductive Phase | reverse | transfer | collect | deliver deriving DecidableEq
instance : Fintype Phase := ⟨{.reverse, .transfer, .collect, .deliver}, by intro p; cases p <;> simp⟩

variable (Q : FinTM2) (ei : Q.Γ Q.k₀ ≃ Bool) (eo : Q.Γ Q.k₁ ≃ Bool)

abbrev Label := C.Λ ⊕ (Q.Λ ⊕ Phase)
abbrev HostCfg := TM2.Cfg (C.Alphabet Q) (Label C Q) (C.Register Q)

def caller : Lift (fun _ : C.K => Bool) (C.Alphabet Q) C.Λ (Label C Q) C.σ (C.Register Q) where
  stack := ⟨Sum.inl, Sum.inl_injective⟩
  symbol _ := Equiv.refl _
  label := Sum.inl
  exitLabel := none
  read := Prod.fst
  write w v := (v, w.2)
  read_write _ _ := rfl
  write_write _ _ _ := rfl

def callee : Lift Q.Γ (C.Alphabet Q) Q.Λ (Label C Q) Q.σ (C.Register Q) where
  stack := ⟨fun k => .inr (.inl k), fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩
  symbol _ := Equiv.refl _
  label l := .inr (.inl l)
  exitLabel := some (.inr (.inr .collect))
  read v := v.2.1
  write w v := (w.1, v, w.2.2)
  read_write _ _ := rfl
  write_write _ _ _ := rfl

def program : Label C Q → TM2.Stmt (C.Alphabet Q) (Label C Q) (C.Register Q)
  | .inl l => if l = C.call then .goto (fun _ => .inr (.inr .reverse)) else (caller C Q).stmt (C.m l)
  | .inr (.inl l) => (callee C Q).stmt (Q.m l)
  | .inr (.inr .reverse) =>
      .pop (.inl C.arg) (fun w o => (w.1, w.2.1, o))
        (.branch (fun w => w.2.2.isSome)
          (.push (.inr (.inr ())) (fun w => w.2.2.getD false) (.goto fun _ => .inr (.inr .reverse)))
          (.goto fun _ => .inr (.inr .transfer)))
  | .inr (.inr .transfer) =>
      .pop (.inr (.inr ())) (fun w o => (w.1, w.2.1, o))
        (.branch (fun w => w.2.2.isSome)
          (.push (.inr (.inl Q.k₀)) (fun w => ei.symm (w.2.2.getD false)) (.goto fun _ => .inr (.inr .transfer)))
          (.goto fun _ => .inr (.inl Q.main)))
  | .inr (.inr .collect) =>
      .pop (.inr (.inl Q.k₁)) (fun w o => (w.1, w.2.1, o.map eo))
        (.branch (fun w => w.2.2.isSome)
          (.push (.inr (.inr ())) (fun w => w.2.2.getD false) (.goto fun _ => .inr (.inr .collect)))
          (.goto fun _ => .inr (.inr .deliver)))
  | .inr (.inr .deliver) =>
      .pop (.inr (.inr ())) (fun w o => (w.1, w.2.1, o))
        (.branch (fun w => w.2.2.isSome)
          (.push (.inl C.arg) (fun w => w.2.2.getD false) (.goto fun _ => .inr (.inr .deliver)))
          (.goto fun _ => .inl C.resume))

def compiled : FinTM2 :=
  letI := Q.kFin
  letI := Q.ΛFin
  letI := Q.σFin
  { K := C.Index Q
    Γ := C.Alphabet Q
    Λ := Label C Q
    σ := C.Register Q
    k₀ := .inl C.k₀
    k₁ := .inl C.k₁
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    main := .inl C.main
    initialState := (C.initialState, Q.initialState, none)
    m := program C Q ei eo }

def embed (c : C.Cfg) : HostCfg C Q :=
  ⟨c.l.map Sum.inl, (c.var, Q.initialState, none), C.tapes Q c.stk (fun _ => []) []⟩

private abbrev Stores := ∀ k, List (Q.Γ k)

private def oneStack {K : Type} [DecidableEq K] (Γ : K → Type) (k : K) (xs : List (Γ k)) :
    ∀ j, List (Γ j) := Function.update (fun j => ([] : List (Γ j))) k xs

private def stage (l : Label C Q) (v : C.σ) (o : Option Bool) (s : C.K → List Bool)
    (t : Stores Q) (b : List Bool) : HostCfg C Q :=
  ⟨some l, (v, Q.initialState, o), C.tapes Q s t b⟩

private def Exact (a b : HostCfg C Q) (t : ℕ) : Prop :=
  (flip bind (TM2.step (program C Q ei eo)))^[t] (some a) = some b

private theorem next {a b d t} (ab : TM2.step (program C Q ei eo) a = some b)
    (bd : Exact C Q ei eo b d t) : Exact C Q ei eo a d (t+1) := by
  unfold Exact at *
  rw [Function.iterate_succ_apply]
  change (flip bind (TM2.step (program C Q ei eo)))^[t] (TM2.step (program C Q ei eo) a) = some d
  rwa [ab]

private theorem one {a b} (ab : TM2.step (program C Q ei eo) a = some b) : Exact C Q ei eo a b 1 := ab

private theorem join {a b d t u} (ab : Exact C Q ei eo a b t) (bd : Exact C Q ei eo b d u) :
    Exact C Q ei eo a d (u+t) := by
  unfold Exact at *
  rw [Function.iterate_add_apply, ab, bd]

private theorem reverse_run (v : C.σ) (s : C.K → List Bool) (xs bs : List Bool) (o : Option Bool) :
    Exact C Q ei eo
      (stage C Q (.inr (.inr .reverse)) v o (Function.update s C.arg xs) (fun _ => []) bs)
      (stage C Q (.inr (.inr .transfer)) v none (Function.update s C.arg []) (fun _ => []) (xs.reverse ++ bs))
      (xs.length+1) := by
  induction xs generalizing bs o with
  | nil => apply one C; simp [stage, program, TM2.stepAux]
  | cons a xs ih =>
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using
      (next C Q ei eo (a := stage C Q (.inr (.inr .reverse)) v o (Function.update s C.arg (a::xs)) (fun _ => []) bs)
        (by simp [stage, program, TM2.stepAux]) (ih (a::bs) (some a)))

private theorem transfer_run (v : C.σ) (s : C.K → List Bool) (bs : List Bool)
    (xs : List (Q.Γ Q.k₀)) (o : Option Bool) :
    Exact C Q ei eo
      (stage C Q (.inr (.inr .transfer)) v o s (oneStack Q.Γ Q.k₀ xs) bs)
      (stage C Q (.inr (.inl Q.main)) v none s (oneStack Q.Γ Q.k₀ (bs.reverse.map ei.symm ++ xs)) [])
      (bs.length+1) := by
  induction bs generalizing xs o with
  | nil => apply one C; simp [stage, program, TM2.stepAux]
  | cons a bs ih =>
    simpa only [List.length_cons, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.singleton_append] using
      (next C Q ei eo (a := stage C Q (.inr (.inr .transfer)) v o s (oneStack Q.Γ Q.k₀ xs) (a::bs))
        (by simp [stage, program, TM2.stepAux, oneStack]) (ih (ei.symm a::xs) (some a)))

private theorem caller_match (c : C.Cfg) : (caller C Q).Matches
    (C.initialState, Q.initialState, none) (fun _ => []) c (embed C Q c) := by
  refine ⟨?_, rfl, ⟨?_, ?_⟩⟩
  · change c.l.map Sum.inl = (caller C Q).mapLabel c.l
    cases c.l <;> rfl
  · intro k
    change c.stk k = (c.stk k).map id
    simp
  · rintro (k | k | u) h
    · exact False.elim (h k rfl)
    · rfl
    · cases u; rfl

private theorem ordinary_run {c d : C.Cfg} (hc : c.l ≠ some C.call) (hs : TM2.step C.m c = some d) :
    Exact C Q ei eo (embed C Q c) (embed C Q d) 1 := by
  rcases c with ⟨_ | l, v, s⟩
  · contradiction
  · have hl : l ≠ C.call := fun h => hc (congrArg some h)
    have hd : TM2.stepAux (C.m l) v s = d := Option.some.inj hs
    subst d
    have hmatch := (caller C Q).stepAux_stmt (C.m l) (C.initialState, Q.initialState, none)
      (fun _ => []) v s (C.tapes Q s (fun _ => []) []) (caller_match C Q ⟨some l, v, s⟩).stack_eq
    apply one C
    change some (TM2.stepAux (program C Q ei eo (.inl l)) _ _) = _
    rw [show program C Q ei eo (.inl l) = (caller C Q).stmt (C.m l) by simp [program, hl]]
    exact congrArg some (hmatch.unique _ (caller_match C Q _))

private def embedQuery (v : C.σ) (s : C.K → List Bool) (d : Q.Cfg) : HostCfg C Q :=
  ⟨(callee C Q).mapLabel d.l, (v, d.var, none), C.tapes Q s d.stk []⟩

private theorem callee_match (v : C.σ) (s : C.K → List Bool) (d : Q.Cfg) :
    (callee C Q).Matches (v, Q.initialState, none) (C.tapes Q s (fun _ => []) []) d (embedQuery C Q v s d) := by
  refine ⟨rfl, rfl, ⟨?_, ?_⟩⟩
  · intro k
    change d.stk k = (d.stk k).map id
    simp
  · rintro (k | k | u) h
    · rfl
    · exact False.elim (h k rfl)
    · cases u; rfl

private theorem init_tapes (T : FinTM2) (xs : List (T.Γ T.k₀)) :
    (initList T xs).stk = oneStack T.Γ T.k₀ xs := by
  funext j
  by_cases h : j = T.k₀
  · subst j; simp [initList, oneStack, Function.update]
  · simp [initList, oneStack, Function.update, h]

private theorem halt_tapes (T : FinTM2) (xs : List (T.Γ T.k₁)) :
    (haltList T xs).stk = oneStack T.Γ T.k₁ xs := by
  funext j
  by_cases h : j = T.k₁
  · subst j; simp [haltList, oneStack, Function.update]
  · simp [haltList, oneStack, Function.update, h]

private theorem nil_stack {K : Type} [DecidableEq K] (Γ : K → Type) (k : K) :
    oneStack Γ k [] = (fun _ => []) := by
  funext j
  by_cases h : j = k
  · subst j; simp [oneStack]
  · simp [oneStack, h]

private theorem start_call (v : C.σ) (s : C.K → List Bool) (w : List Bool) (harg : s C.arg = w) :
    Exact C Q ei eo (embed C Q ⟨some C.call, v, s⟩)
      (embedQuery C Q v (Function.update s C.arg []) (initList Q (w.map ei.symm))) (2 * w.length + 3) := by
  have hrev := reverse_run C Q ei eo v s w [] none
  have htrans := transfer_run C Q ei eo v (Function.update s C.arg []) w.reverse [] none
  have hstart : Function.update s C.arg w = s := by rw [← harg]; exact Function.update_eq_self _ _
  rw [hstart, List.append_nil] at hrev
  rw [List.reverse_reverse, List.append_nil, nil_stack, List.length_reverse] at htrans
  have henter := one C Q ei eo (a := embed C Q ⟨some C.call, v, s⟩)
    (b := stage C Q (.inr (.inr .reverse)) v none s (fun _ => []) []) (by simp [embed, stage, program, TM2.stepAux])
  have hs := join C Q ei eo (join C Q ei eo henter hrev) htrans
  convert hs using 1
  · unfold embedQuery stage
    rw [init_tapes]
    rfl
  · omega

private theorem collect_run (v : C.σ) (s : C.K → List Bool) (xs bs : List Bool) (o : Option Bool) :
    Exact C Q ei eo
      (stage C Q (.inr (.inr .collect)) v o s (oneStack Q.Γ Q.k₁ (xs.map eo.symm)) bs)
      (stage C Q (.inr (.inr .deliver)) v none s (oneStack Q.Γ Q.k₁ []) (xs.reverse ++ bs))
      (xs.length + 1) := by
  induction xs generalizing bs o with
  | nil => apply one C; simp [stage, program, TM2.stepAux, oneStack]
  | cons a xs ih =>
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using
      (next C Q ei eo (a := stage C Q (.inr (.inr .collect)) v o s (oneStack Q.Γ Q.k₁ ((a::xs).map eo.symm)) bs)
        (by simp [stage, program, TM2.stepAux, oneStack]) (ih (a::bs) (some a)))

private theorem deliver_run (v : C.σ) (s : C.K → List Bool) (bs xs : List Bool) (o : Option Bool) :
    Exact C Q ei eo
      (stage C Q (.inr (.inr .deliver)) v o (Function.update s C.arg xs) (fun _ => []) bs)
      (embed C Q ⟨some C.resume, v, Function.update s C.arg (bs.reverse ++ xs)⟩)
      (bs.length + 1) := by
  induction bs generalizing xs o with
  | nil => apply one C; simp [stage, program, TM2.stepAux, embed]
  | cons a bs ih =>
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using
      (next C Q ei eo (a := stage C Q (.inr (.inr .deliver)) v o (Function.update s C.arg xs) (fun _ => []) (a::bs))
        (by simp [stage, program, TM2.stepAux]) (ih (a::xs) (some a)))

private theorem finish_call (v : C.σ) (s : C.K → List Bool) (r : List Bool) :
    Exact C Q ei eo
      (embedQuery C Q v (Function.update s C.arg []) (haltList Q (r.map eo.symm)))
      (embed C Q ⟨some C.resume, v, Function.update s C.arg r⟩) (2*r.length + 2) := by
  have hcollect := collect_run C Q ei eo v (Function.update s C.arg []) r [] none
  have hdeliver := deliver_run C Q ei eo v s r.reverse [] none
  rw [List.append_nil, nil_stack] at hcollect
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hdeliver
  have h := join C Q ei eo hcollect hdeliver
  convert h using 1
  · unfold embedQuery stage
    rw [halt_tapes]
    rfl
  · omega

private theorem call_run (v : C.σ) (s : C.K → List Bool) (w : List Bool) (r : List Bool) (t : ℕ)
    (harg : s C.arg = w) (oracleRun : TM2OutputsInTime Q (w.map ei.symm) (some (r.map eo.symm)) t) :
    ∃ k ≤ t + 2*w.length + 2*r.length + 5, Exact C Q ei eo (embed C Q ⟨some C.call, v, s⟩)
      (embed C Q ⟨some C.resume, v, Function.update s C.arg r⟩) k := by
  let cleared := Function.update s C.arg []
  let middle := (callee C Q).evalsToInTime (p := Q.m) (P := program C Q ei eo) (fun _ => rfl)
    (callee_match C Q v cleared (initList Q (w.map ei.symm)))
    (callee_match C Q v cleared (haltList Q (r.map eo.symm))) oracleRun
  have hmiddle : Exact C Q ei eo (embedQuery C Q v cleared (initList Q (w.map ei.symm)))
      (embedQuery C Q v cleared (haltList Q (r.map eo.symm))) middle.steps := middle.evals_in_steps
  have h := join C Q ei eo (join C Q ei eo (start_call C Q ei eo v s w harg) hmiddle) (finish_call C Q ei eo v s r)
  exact ⟨_, by have := middle.steps_le_m; omega, h⟩

private theorem simulate {A B : Type} {encode : A → List Bool} {encodeOut : B → List Bool} {query : A → B} {cost time : ℕ → ℕ}
    (oracleRun : ∀ x, TM2OutputsInTime Q ((encode x).map ei.symm) (some ((encodeOut (query x)).map eo.symm)) (time (encode x).length))
    (hcost : ∀ x, time (encode x).length + 2 * (encode x).length + 2 * (encodeOut (query x)).length + 5 ≤ cost (encode x).length)
    {a b : C.Cfg} {t : ℕ} (run : Run C encode encodeOut query cost a b t) :
    ∃ k ≤ t, Exact C Q ei eo (embed C Q a) (embed C Q b) k := by
  induction run with
  | refl a => exact ⟨0, Nat.le_refl _, rfl⟩
  | normal hc hs => exact ⟨1, Nat.le_refl _, ordinary_run C Q ei eo hc hs⟩
  | oracle x v s h =>
    obtain ⟨k, hk, steps⟩ := call_run C Q ei eo v s _ _ _ h (oracleRun x)
    exact ⟨k, hk.trans (hcost x), steps⟩
  | trans _ _ ih ih' =>
    obtain ⟨k, hk, h⟩ := ih
    obtain ⟨j, hj, h'⟩ := ih'
    exact ⟨j+k, by omega, join C Q ei eo h h'⟩
  | mono _ hle ih =>
    obtain ⟨k, hk, h⟩ := ih
    exact ⟨k, hk.trans hle, h⟩

private theorem singleCaller (k : C.K) (xs : List Bool) :
    C.tapes Q (oneStack (fun _ : C.K => Bool) k xs) (fun _ => []) [] =
      oneStack (C.Alphabet Q) (.inl k) xs := by
  have empty : C.tapes Q (fun _ => []) (fun _ => []) [] = (fun _ => []) := by
    funext j
    rcases j with i | i | u <;> rfl
  unfold oneStack
  have hu := show Function.update (C.tapes Q (fun _ => []) (fun _ => []) []) (.inl k) xs =
      C.tapes Q (Function.update (fun _ => []) k xs) (fun _ => []) [] by simp
  simpa only [empty] using hu.symm

private theorem embed_init (xs : List Bool) : embed C Q (initList C.tm xs) =
    initList (compiled C Q ei eo) xs := by
  apply congrArg (fun s => (⟨some (.inl C.main), (C.initialState, Q.initialState, none), s⟩ : HostCfg C Q))
  change C.tapes Q (initList C.tm xs).stk (fun _ => []) [] = (initList (compiled C Q ei eo) xs).stk
  exact (congrArg (fun s => C.tapes Q s (fun _ => []) []) (init_tapes C.tm xs)).trans
    ((singleCaller C Q C.k₀ xs).trans (init_tapes (compiled C Q ei eo) xs).symm)

private theorem embed_halt (xs : List Bool) : embed C Q (haltList C.tm xs) =
    haltList (compiled C Q ei eo) xs := by
  apply congrArg (fun s => (⟨none, (C.initialState, Q.initialState, none), s⟩ : HostCfg C Q))
  change C.tapes Q (haltList C.tm xs).stk (fun _ => []) [] = (haltList (compiled C Q ei eo) xs).stk
  exact (congrArg (fun s => C.tapes Q s (fun _ => []) []) (halt_tapes C.tm xs)).trans
    ((singleCaller C Q C.k₁ xs).trans (halt_tapes (compiled C Q ei eo) xs).symm)

/-- Any valid time-budgeted oracle program executes on a standard finite TM2 machine.
The caller's workspace survives every call and all callee workspace is cleared before resuming. -/
theorem compile_run {A B : Type} {encode : A → List Bool} {encodeOut : B → List Bool} {query : A → B} {cost time : ℕ → ℕ}
    (oracleRun : ∀ x, TM2OutputsInTime Q ((encode x).map ei.symm) (some ((encodeOut (query x)).map eo.symm)) (time (encode x).length))
    (hcost : ∀ x, time (encode x).length + 2 * (encode x).length + 2 * (encodeOut (query x)).length + 5 ≤ cost (encode x).length)
    {input output : List Bool} {t : ℕ}
    (run : Run C encode encodeOut query cost (initList C.tm input) (haltList C.tm output) t) :
    Nonempty (TM2OutputsInTime (compiled C Q ei eo) input (some output) t) := by
  obtain ⟨k, hk, h⟩ := simulate C Q ei eo oracleRun hcost run
  unfold Exact at h
  rw [embed_init C Q ei eo, embed_halt C Q ei eo] at h
  exact ⟨⟨⟨k, h⟩, hk⟩⟩


/-- Compile a polynomially bounded caller with explicit input and output encodings. -/
theorem polytime_from_runs {A B X Y : Type}
    (encode : A → List Bool) (encodeOut : B → List Bool)
    (ea : X → List Bool) (eb : Y → List Bool)
    (C : OracleProgram) (q : A → B) (f : X → Y)
    (hq : Nonempty (TM2ComputableInPolyTime encode encodeOut q))
    (runs : ∀ charge : Polynomial ℕ, ∃ total : Polynomial ℕ, ∀ x,
      Run C encode encodeOut q charge.eval (initList C.tm (ea x))
        (haltList C.tm (eb (f x))) (total.eval (ea x).length)) :
    Nonempty (TM2ComputableInPolyTime ea eb f) := by
  obtain ⟨Q⟩ := hq
  obtain ⟨c, hc⟩ := FactorMachineBound.output_length_le Q.tm
  let size : Polynomial ℕ := Polynomial.X + Q.time * Polynomial.C c
  have hsize (x : A) : (encodeOut (q x)).length ≤ size.eval (encode x).length := by
    simpa [size] using hc _ _ _ (Q.outputsFun x)
  let charge : Polynomial ℕ := Q.time + 2 * Polynomial.X + 2 * size + 5
  have budget (x : A) : Q.time.eval (encode x).length + 2 * (encode x).length +
      2 * (encodeOut (q x)).length + 5 ≤ charge.eval (encode x).length := by
    have h := hsize x
    simp [charge]
    omega
  obtain ⟨total, run⟩ := runs charge
  refine ⟨{ tm := compiled C Q.tm Q.inputAlphabet Q.outputAlphabet
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := total
            outputsFun := fun x => ?_ }⟩
  let out := Classical.choice (compile_run C Q.tm Q.inputAlphabet Q.outputAlphabet
    (encode := encode) (encodeOut := encodeOut) (query := q) (time := Q.time.eval)
    Q.outputsFun budget (run x))
  change TM2OutputsInTime (compiled C Q.tm Q.inputAlphabet Q.outputAlphabet) ((ea x).map id)
    (some ((eb (f x)).map id)) (total.eval (ea x).length)
  erw [List.map_id, List.map_id]
  exact out

end FactorWordOracle

-- Adapted from proofs/PolyTime.isPolyTime_primeFactorsList.R1.H4.lean.

namespace FactorDivisionBits

open Computability
/-- Extend the high prefix by a less significant digit, retaining the empty word
for zero. -/
def digit : Bool → List Bool → List Bool
  | false, [] => []
  | b, high => b :: high

/-- Extending a canonical prefix implements the binary place-value recurrence. -/
theorem digit_encode (b : Bool) (h : ℕ) :
    digit b (encodeNat h) = encodeNat (2 * h + b.toNat) := by
  have hb : 2 * h + b.toNat = Nat.bit b h := by cases b <;> simp [Nat.bit]
  change digit b (encodeNum (h : Num)) = encodeNum ((2 * h + b.toNat : ℕ) : Num)
  rw [hb, ← Num.ofNat'_eq (Nat.bit b h), Num.ofNat'_bit, Num.ofNat'_eq h]
  cases b <;> cases (h : Num) with
    | zero => rfl
    | pos p => cases p <;> rfl

theorem encodeNat_eq_bits (n : ℕ) : encodeNat n = n.bits := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h, Nat.bit_val, ← digit_encode, ih]
    cases hb : b with
    | true => rfl
    | false =>
      have hn : n ≠ 0 := fun he => Bool.noConfusion (hb.symm.trans (h he))
      have hbits : n.bits ≠ [] := by
        intro he
        have hsize := Nat.size_eq_bits_len n
        rw [he, List.length_nil] at hsize
        exact hn (by have := Nat.size_le.mp hsize.ge; simpa using this)
      cases hs : n.bits with
      | nil => exact (hbits hs).elim
      | cons x xs => rfl

/-- Arithmetic value of a little-endian word, including padded words. -/
def value : List Bool → ℕ
  | [] => 0
  | b :: bs => 2 * value bs + b.toNat

def diffBit (a b carry : Bool) : Bool := xor (xor a b) carry

def borrowBit (a b carry : Bool) : Bool := (!a && (b || carry)) || (b && carry)

/-- Scan the candidate from its low end. An exhausted denominator supplies zero
bits. A remaining nonempty suffix of a canonical denominator is nonzero. -/
def trial : List Bool → List Bool → Bool → Bool × List Bool
  | [], v, carry => (carry || !v.isEmpty, [])
  | a :: as, v, carry =>
    let b := v.head?.getD false
    let higher := trial as v.tail (borrowBit a b carry)
    (higher.1, diffBit a b carry :: higher.2)

/-- Drop high zeroes from a least-significant-bit-first word. -/
def trim (w : List Bool) : List Bool := (w.reverse.dropWhile (!·)).reverse

/-- The state holds the quotient prefix and the current remainder, in that order. -/
def divisionStep (den : List Bool) (qr : List Bool × List Bool) (b : Bool) :
    List Bool × List Bool :=
  let x := digit b qr.2
  let t := trial x den false
  (digit (!t.1) qr.1, if t.1 then x else trim t.2)

/-- The zero divisor returns the empty encoding of zero, matching natural division. -/
def divide (num den : List Bool) : List Bool :=
  if den.isEmpty then [] else (num.reverse.foldl (divisionStep den) ([], [])).1

def nonzeroFlag (r : List Bool) : List Bool := if r.isEmpty then [] else [true]

def remainderFlag (num den : List Bool) : List Bool :=
  if den.isEmpty then [] else nonzeroFlag (num.reverse.foldl (divisionStep den) ([], [])).2

private theorem toNat_le_one (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem digit_length (b : Bool) (w : List Bool) :
    (digit b w).length ≤ w.length + 1 := by
  cases b <;> cases w <;> simp [digit]

theorem trial_length (u v : List Bool) (c : Bool) :
    (trial u v c).2.length = u.length := by
  induction u generalizing v c with
  | nil => rfl
  | cons a as ih => simp [trial, ih]

theorem trim_length (w : List Bool) : (trim w).length ≤ w.length := by
  simpa [trim] using (List.dropWhile_sublist (l := w.reverse) (!·)).length_le

private theorem digit_value (b : Bool) (w : List Bool) :
    value (digit b w) = 2 * value w + b.toNat := by
  cases b <;> cases w <;> rfl

private theorem bit_arith (b : Bool) (n : ℕ) : Nat.bit b n = 2 * n + b.toNat := by
  cases b <;> simp [Nat.bit]

theorem value_encodeNat (n : ℕ) : value (encodeNat n) = n := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih => rw [bit_arith, ← digit_encode, digit_value, ih]

private def Canonical : List Bool → Prop
  | [] => True
  | b :: bs => (b = true ∨ 0 < value bs) ∧ Canonical bs

private theorem value_pos {b : Bool} {w : List Bool} (hw : Canonical (b :: w)) :
    0 < value (b :: w) := by
  rcases hw.1 with rfl | h <;> simp [value]
  omega

private theorem canonical_digit (b : Bool) (w : List Bool) (hw : Canonical w) :
    Canonical (digit b w) := by
  cases w with
  | nil => cases b <;> simp [digit, Canonical]
  | cons a as =>
    have hp := value_pos hw
    cases b <;> exact ⟨Or.inr hp, hw⟩

private theorem canonical_encode (n : ℕ) : Canonical (encodeNat n) := by
  induction n using Nat.binaryRec with
  | zero => trivial
  | bit b n ih => rw [bit_arith, ← digit_encode]; exact canonical_digit _ _ ih

private theorem trim_cons (b : Bool) (w : List Bool) : trim (b :: w) = digit b (trim w) := by
  simp only [trim, List.reverse_cons, List.dropWhile_append]
  cases h : (w.reverse.dropWhile (!·)) with
  | nil => cases b <;> rfl
  | cons a rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, if_false, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append]
    cases b <;> simp [digit]

theorem trim_encode (w : List Bool) : trim w = encodeNat (value w) := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [trim_cons, ih, digit_encode, value]

private theorem sub_digit_identity (a b c : Bool) :
    a.toNat + 2 * (borrowBit a b c).toNat = b.toNat + c.toNat + (diffBit a b c).toNat := by
  cases a <;> cases b <;> cases c <;> decide

private theorem trial_spec (u v : List Bool) (c : Bool) (hv : Canonical v) :
    ((trial u v c).1 = true ↔ value u < value v + c.toNat) ∧
    ((trial u v c).1 = false → value (trial u v c).2 + value v + c.toNat = value u) := by
  induction u generalizing v c with
  | nil =>
    cases v with
    | nil => cases c <;> decide
    | cons b bs =>
      have hp := value_pos hv
      cases c <;> simp [trial, value] at *
      omega
  | cons a as ih =>
    let b := v.head?.getD false
    have htail : Canonical v.tail := by cases v with
      | nil => trivial
      | cons d ds => exact hv.2
    have hval : value v = 2 * value v.tail + b.toNat := by cases v <;> rfl
    obtain ⟨hborrow, hdiff⟩ := ih v.tail (borrowBit a b c) htail
    have hbit := sub_digit_identity a b c
    have hsmall := toNat_le_one (diffBit a b c)
    change ((trial as v.tail (borrowBit a b c)).1 = true ↔ 2 * value as + a.toNat < value v + c.toNat) ∧
      ((trial as v.tail (borrowBit a b c)).1 = false →
        2 * value (trial as v.tail (borrowBit a b c)).2 + (diffBit a b c).toNat +
          value v + c.toNat = 2 * value as + a.toNat)
    rw [hborrow, hval]
    constructor
    · omega
    · intro hc
      have := hdiff hc
      omega

/-- A single bit scan compares with the denominator and, on success, produces
the canonical nonnegative difference after trimming. -/
theorem trial_encode (u d : ℕ) :
    ((trial (encodeNat u) (encodeNat d) false).1 = true ↔ u < d) ∧
    (d ≤ u → trim (trial (encodeNat u) (encodeNat d) false).2 = encodeNat (u - d)) := by
  obtain ⟨hb, hs⟩ := trial_spec (encodeNat u) (encodeNat d) false (canonical_encode d)
  simp only [value_encodeNat, Bool.toNat_false, Nat.add_zero] at hb hs
  refine ⟨hb, fun h => ?_⟩
  have hf : (trial (encodeNat u) (encodeNat d) false).1 = false := by
    cases h' : (trial (encodeNat u) (encodeNat d) false).1 with
    | false => rfl
    | true => exact False.elim ((Nat.not_lt.mpr h) (hb.mp h'))
  rw [trim_encode]
  congr 1
  have := hs hf
  omega

/-- One input digit extends the value of the processed prefix from `a` to
`2*a+b`, preserving the exact quotient and remainder. -/
theorem divisionStep_encode (d a : ℕ) (hd : 0 < d) (b : Bool) :
    divisionStep (encodeNat d) (encodeNat (a / d), encodeNat (a % d)) b =
      (encodeNat ((2 * a + b.toNat) / d), encodeNat ((2 * a + b.toNat) % d)) := by
  let x := 2 * (a % d) + b.toNat
  have hx : x < 2 * d := by
    have := Nat.mod_lt a hd
    have := toNat_le_one b
    dsimp [x]
    omega
  have hsplit : 2 * a + b.toNat = x + d * (2 * (a / d)) := by
    have h := Nat.mod_add_div a d
    dsimp [x]
    calc
      2 * a + b.toNat = 2 * (a % d + d * (a / d)) + b.toNat := by rw [h]
      _ = _ := by ring
  have hq : (2 * a + b.toNat) / d = x / d + 2 * (a / d) := by
    rw [hsplit, Nat.add_mul_div_left _ _ hd]
  have hr : (2 * a + b.toNat) % d = x % d := by rw [hsplit, Nat.add_mul_mod_self_left]
  obtain ⟨hborrow, hdiff⟩ := trial_encode x d
  change (digit (!(trial (digit b (encodeNat (a % d))) (encodeNat d) false).1) (encodeNat (a / d)),
    if (trial (digit b (encodeNat (a % d))) (encodeNat d) false).1
      then digit b (encodeNat (a % d))
      else trim (trial (digit b (encodeNat (a % d))) (encodeNat d) false).2) = _
  rw [digit_encode b (a % d), hq, hr]
  change (digit (!(trial (encodeNat x) (encodeNat d) false).1) (encodeNat (a / d)),
    if (trial (encodeNat x) (encodeNat d) false).1 then encodeNat x
    else trim (trial (encodeNat x) (encodeNat d) false).2) = _
  by_cases h : x < d
  · simp [hborrow.mpr h, digit_encode, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
  · have hb : (trial (encodeNat x) (encodeNat d) false).1 = false :=
      Bool.eq_false_iff.mpr (fun e => h (hborrow.mp e))
    have hd' : d ≤ x := by omega
    have hsmall : x - d < d := by omega
    have hdiv : x / d = 1 := by rw [Nat.div_eq_sub_div hd hd', Nat.div_eq_of_lt hsmall]
    have hmod : x % d = x - d := by rw [Nat.mod_eq_sub_mod hd', Nat.mod_eq_of_lt hsmall]
    simp [hb, hdiff hd', hdiv, hmod, digit_encode, Nat.add_comm]

/-- The state after reading any prefix, stored here least significant bit first. -/
theorem fold_encode (w : List Bool) (d : ℕ) (hd : 0 < d) :
    w.reverse.foldl (divisionStep (encodeNat d)) ([], []) =
      (encodeNat (value w / d), encodeNat (value w % d)) := by
  induction w with
  | nil => simp [value]; rfl
  | cons b w ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    exact divisionStep_encode _ _ hd _

/-- Machine-level output specification including natural division by zero. -/
theorem divide_encode (n d : ℕ) :
    divide (encodeNat n) (encodeNat d) = encodeNat (n / d) := by
  by_cases hd : d = 0
  · subst d
    simp [divide]
    rfl
  · have hne : encodeNat d ≠ [] := by
      intro h
      have hv := value_encodeNat d
      rw [h] at hv
      exact hd hv.symm
    simp [divide, hne, fold_encode _ _ (by omega : 0 < d), value_encodeNat]

theorem remainderFlag_encode (n d : ℕ) :
    remainderFlag (encodeNat n) (encodeNat d) = if d = 0 ∨ n % d = 0 then [] else [true] := by
  have empty_iff (x : ℕ) : (encodeNat x).isEmpty = true ↔ x = 0 := by
    constructor
    · intro h
      have henc := List.isEmpty_iff.mp h
      simpa [henc, value] using (value_encodeNat x).symm
    · rintro rfl
      rfl
  by_cases hd : d = 0
  · subst d
    rfl
  · have hp : 0 < d := Nat.pos_of_ne_zero hd
    simp [remainderFlag, nonzeroFlag, empty_iff, hd, fold_encode _ _ hp, value_encodeNat]

private theorem length_encode (n : ℕ) : (encodeNat n).length = n.size := by
  rw [encodeNat_eq_bits, Nat.size_eq_bits_len]

private theorem value_lt_pow (w : List Bool) : value w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    have hb := toNat_le_one b
    simp only [value, List.length_cons, Nat.pow_succ]
    omega

/-- The quotient and remainder each grow by at most one bit in a single
iteration. This bound does not require a canonical incoming state. -/
theorem divisionStep_lengths (den : List Bool) (qr : List Bool × List Bool) (b : Bool) :
    (divisionStep den qr b).1.length ≤ qr.1.length + 1 ∧
    (divisionStep den qr b).2.length ≤ qr.2.length + 1 := by
  constructor
  · exact digit_length _ _
  · dsimp only [divisionStep]
    split
    · exact digit_length _ _
    · exact (trim_length _).trans ((trial_length _ _ _).le.trans (digit_length _ _))

/-- After `w.length` input digits the quotient has at most that many bits.
The remainder is also bounded by the denominator width. -/
theorem prefix_lengths (w : List Bool) (d : ℕ) (hd : 0 < d) :
    let qr := w.reverse.foldl (divisionStep (encodeNat d)) ([], [])
    qr.1.length ≤ w.length ∧ qr.2.length ≤ min w.length (encodeNat d).length := by
  dsimp only
  rw [fold_encode w d hd]
  simp only [length_encode, le_min_iff]
  have hv : (value w).size ≤ w.length := Nat.size_le.mpr (value_lt_pow w)
  exact ⟨(Nat.size_le_size (Nat.div_le_self _ _)).trans hv,
    (Nat.size_le_size (Nat.mod_le _ _)).trans hv, Nat.size_le_size (Nat.mod_lt _ hd).le⟩

/-- The candidate remainder and its raw trial-difference buffer have the
same length. Both use at most one bit beyond the smaller of the divisor width
and the number of digits processed before this step. -/
theorem trial_working_lengths (w : List Bool) (d : ℕ) (hd : 0 < d) (b : Bool) :
    let rem := (w.reverse.foldl (divisionStep (encodeNat d)) ([], [])).2
    let x := digit b rem
    x.length ≤ min w.length (encodeNat d).length + 1 ∧
    (trial x (encodeNat d) false).2.length = x.length := by
  dsimp only
  exact ⟨(digit_length _ _).trans (Nat.succ_le_succ (prefix_lengths w d hd).2),
    trial_length _ _ _⟩

end FactorDivisionBits
namespace FactorQuotientSpec

open Turing Computability

/-- Both arguments are little-endian natural number encodings. The quotient
replaces the numerator. The denominator stack records a nonzero remainder
for positive divisors, and the other working stacks finish empty. -/
structure Routine where
  K : Type
  [kDec : DecidableEq K]
  [kFin : Fintype K]
  Λ : Type
  [lDec : DecidableEq Λ]
  [lFin : Fintype Λ]
  σ : Type
  [sFin : Fintype σ]
  numerator : K
  denominator : K
  separate : numerator ≠ denominator
  entry : Λ
  initial : σ
  code : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ

instance (D : Routine) : DecidableEq D.K := D.kDec
instance (D : Routine) : Fintype D.K := D.kFin
instance (D : Routine) : DecidableEq D.Λ := D.lDec
instance (D : Routine) : Fintype D.Λ := D.lFin
instance (D : Routine) : Fintype D.σ := D.sFin

namespace Routine

variable (D : Routine)

abbrev Cfg := TM2.Cfg (fun _ : D.K => Bool) D.Λ D.σ

/-- Denominator and numerator words in the otherwise empty division block. -/
def inputs (x y : List Bool) (k : D.K) : List Bool :=
  if k = D.numerator then x else if k = D.denominator then y else []

def beginCfg (x y : ℕ) : D.Cfg :=
  ⟨some D.entry, D.initial, D.inputs (encodeNat x) (encodeNat y)⟩

def endCfg (x y : ℕ) : D.Cfg :=
  ⟨none, D.initial, D.inputs (encodeNat (x / y)) (if y = 0 ∨ x % y = 0 then [] else [true])⟩

def CorrectIn (P : Polynomial ℕ) : Prop :=
  ∀ x y : ℕ, Nonempty (StateTransition.EvalsToInTime (TM2.step D.code)
    (D.beginCfg x y) (some (D.endCfg x y))
    (P.eval ((encodeNat x).length + (encodeNat y).length)))

end Routine
end FactorQuotientSpec

/- Restoring binary long division on finite Bool stacks. The input is reversed
once. Each round tries one subtraction, restores the divisor, and outputs one bit. -/

namespace FactorDivisionController

open Turing.TM2

inductive Stack
  | num | den | bits | rem | savedDen | savedRem | diff
  deriving DecidableEq

inductive Label
  | start | zero | reverseIn | readBit | subtract (borrow : Bool)
  | reject | restoreRem | clearDiff | accept | trim | writeRem | clearSaved
  | restoreDen | clearDen | clearRem
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList
  [.num, .den, .bits, .rem, .savedDen, .savedRem, .diff] (by intro k; cases k <;> decide)

instance : Fintype Label := Fintype.ofList
  [.start, .zero, .reverseIn, .readBit, .subtract false, .subtract true,
   .reject, .restoreRem, .clearDiff, .accept, .trim, .writeRem, .clearSaved,
   .restoreDen, .clearDen, .clearRem]
  (by intro l; cases l <;> first | decide | (rename_i borrow; cases borrow <;> decide))

abbrev Reg := Option Bool × Option Bool
abbrev Code := Stmt (fun _ : Stack => Bool) Label Reg
abbrev Config := Cfg (fun _ : Stack => Bool) Label Reg

private def go (l : Label) : Code := .load (fun _ => (none, none)) (.goto (fun _ => l))
private def stop : Code := .load (fun _ => (none, none)) .halt
private def put (k : Stack) (b : Bool) (q : Code) : Code := .push k (fun _ => b) q
private def bit₁ (r : Reg) : Bool := r.1.getD false
private def bit₂ (r : Reg) : Bool := r.2.getD false
private def pop (k : Stack) (item empty : Code) : Code :=
  .pop k (fun _ v => (v, none)) (.branch (fun r => r.1.isSome) item empty)
private def peek (k : Stack) (item empty : Code) : Code :=
  .peek k (fun _ v => (v, none)) (.branch (fun r => r.1.isSome) item empty)
private def skip (k : Stack) (q : Code) : Code := .pop k (fun r _ => r) q
private def transfer (from_ to_ : Stack) (again next : Label) : Code :=
  pop from_ (.push to_ bit₁ (go again)) (go next)

private def subtractBit (borrow : Bool) : Code :=
  let calculate := .push Stack.diff (fun r => FactorDivisionBits.diffBit (bit₁ r) (bit₂ r) borrow)
    (.branch (fun r => FactorDivisionBits.borrowBit (bit₁ r) (bit₂ r) borrow)
      (go (.subtract true)) (go (.subtract false)))
  .push .savedRem bit₁ (.pop .den (fun r v => (r.1, v))
    (.branch (fun r => r.2.isSome) (.push .savedDen bit₂ calculate) calculate))

def program : Label → Code
  | .start => peek .den (go .reverseIn) (go .zero)
  | .zero => pop .num (go .zero) stop
  | .reverseIn => transfer .num .bits .reverseIn .readBit
  | .readBit => pop .bits
      (.branch bit₁ (put .rem true (go (.subtract false)))
        (peek .rem (put .rem false (go (.subtract false))) (go (.subtract false))))
      (go .clearDen)
  | .subtract borrow => pop .rem (subtractBit borrow)
      (if borrow then go .reject else peek .den (go .reject) (go .accept))
  | .reject => peek .num (put .num false (go .restoreRem)) (go .restoreRem)
  | .restoreRem => transfer .savedRem .rem .restoreRem .clearDiff
  | .clearDiff => pop .diff (go .clearDiff) (go .restoreDen)
  | .accept => put .num true (go .trim)
  | .trim => peek .diff (.branch bit₁ (go .writeRem) (skip .diff (go .trim))) (go .writeRem)
  | .writeRem => transfer .diff .rem .writeRem .clearSaved
  | .clearSaved => pop .savedRem (go .clearSaved) (go .restoreDen)
  | .restoreDen => transfer .savedDen .den .restoreDen .readBit
  | .clearDen => pop .den (go .clearDen) (peek .rem (put .den true (go .clearRem)) (go .clearRem))
  | .clearRem => pop .rem (go .clearRem) stop

def division : FactorQuotientSpec.Routine where
  K := Stack
  Λ := Label
  σ := Reg
  numerator := .num
  denominator := .den
  separate := by decide
  entry := .start
  initial := (none, none)
  code := program

def words (num den bits rem savedDen savedRem diff : List Bool) : Stack → List Bool
  | .num => num
  | .den => den
  | .bits => bits
  | .rem => rem
  | .savedDen => savedDen
  | .savedRem => savedRem
  | .diff => diff

def cfg (l : Option Label) (num den bits rem sd sr df : List Bool) : Config :=
  ⟨l, (none, none), words num den bits rem sd sr df⟩
abbrev atL (l : Label) := cfg (some l)

inductive Work : Config → Config → ℕ → Prop
  | refl (c) : Work c c 0
  | one {c d} : step program c = some d → Work c d 1
  | trans {a b c t u} : Work a b t → Work b c u → Work a c (t + u)
  | mono {a b t u} : Work a b t → t ≤ u → Work a b u

private theorem workStep {l n d bs r sd sr df dest}
    (hl : (stepAux (program l) (none,none) (words n d bs r sd sr df)).l = dest.l)
    (hv : (stepAux (program l) (none,none) (words n d bs r sd sr df)).var = dest.var)
    (hs : ∀ k, (stepAux (program l) (none,none) (words n d bs r sd sr df)).stk k = dest.stk k) :
    Work (atL l n d bs r sd sr df) dest 1 := by
  apply Work.one
  apply congrArg some
  change stepAux _ _ _ = dest
  have hstk := funext hs
  cases ha : stepAux (program l) (none,none) (words n d bs r sd sr df) with
  | mk L V S =>
    rw [ha] at hl hv hstk
    cases dest
    congr

private theorem consume (stage : List Bool → List Bool → Config) (finish : List Bool → Config)
    (next : ∀ b xs acc, Work (stage (b :: xs) acc) (stage xs (b :: acc)) 1)
    (done_ : ∀ acc, Work (stage [] acc) (finish acc) 1)
    (xs acc : List Bool) : Work (stage xs acc) (finish (xs.reverse ++ acc)) (xs.length + 1) := by
  induction xs generalizing acc with
  | nil => simpa using done_ acc
  | cons b xs ih =>
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm 1 (xs.length + 1)] using
      (next b xs acc).trans (ih (b :: acc))

private theorem clear (stage : List Bool → Config) (finish : Config)
    (next : ∀ b xs, Work (stage (b :: xs)) (stage xs) 1)
    (done_ : Work (stage []) finish 1)
    (xs : List Bool) : Work (stage xs) finish (xs.length + 1) := by
  have h := consume (fun xs _ => stage xs) (fun _ => finish)
    (fun b xs _ => next b xs) (fun _ => done_) xs []
  exact h

theorem initNonzero (x : List Bool) (d : Bool) (ds : List Bool) :
    Work (atL .start x (d :: ds) [] [] [] [] [])
      (atL .readBit [] (d :: ds) x.reverse [] [] [] []) (x.length + 2) := by
  have a : Work (atL .start x (d :: ds) [] [] [] [] [])
      (atL .reverseIn x (d :: ds) [] [] [] [] []) 1 := by
    apply workStep <;> first | rfl | (intro k; cases k <;> rfl)
  have b := consume (fun xs acc => atL .reverseIn xs (d :: ds) acc [] [] [] [])
    (fun acc => atL .readBit [] (d :: ds) acc [] [] [] [])
    (by intros; apply workStep <;> first | rfl | (intro k; cases k <;> rfl))
    (by intros; apply workStep <;> first | rfl | (intro k; cases k <;> rfl)) x []
  simpa [Nat.add_comm 1 (x.length + 1)] using a.trans b

theorem initZero (x : List Bool) :
    Work (atL .start x [] [] [] [] [] []) (cfg none [] [] [] [] [] [] []) (x.length + 2) := by
  have a : Work (atL .start x [] [] [] [] [] []) (atL .zero x [] [] [] [] [] []) 1 := by
    apply workStep <;> first | rfl | (intro k; cases k <;> rfl)
  have b := clear (fun xs => atL .zero xs [] [] [] [] [] []) (cfg none [] [] [] [] [] [] [])
    (by intros; apply workStep <;> first | rfl | (intro k; cases k <;> rfl))
    (by apply workStep <;> first | rfl | (intro k; cases k <;> rfl)) x
  simpa [Nat.add_comm 1 (x.length + 1)] using a.trans b

theorem finishPath (q d r : List Bool) :
    Work (atL .readBit q d [] r [] [] [])
      (cfg none q (FactorDivisionBits.nonzeroFlag r) [] [] [] [] [])
      (d.length + r.length + 3) := by
  have a : Work (atL .readBit q d [] r [] [] []) (atL .clearDen q d [] r [] [] []) 1 := by
    apply workStep <;> first | rfl | (intro k; cases k <;> rfl)
  let flag := FactorDivisionBits.nonzeroFlag r
  have b := clear (fun xs => atL .clearDen q xs [] r [] [] [])
    (atL .clearRem q flag [] r [] [] [])
    (by intros; apply workStep <;> first | rfl | (intro k; cases k <;> rfl))
    (by
      cases r <;> apply workStep <;> first | rfl | (intro k; cases k <;> rfl)) d
  have c := clear (fun xs => atL .clearRem q flag [] xs [] [] [])
    (cfg none q flag [] [] [] [] [])
    (by intros; apply workStep <;> first | rfl | (intro k; cases k <;> rfl))
    (by apply workStep <;> first | rfl | (intro k; cases k <;> rfl)) r
  convert (a.trans b).trans c using 1
  omega

private theorem subtractRun (q bs u : List Bool) (d : List Bool) (borrow : Bool) (sd sr df : List Bool) :
    Work (atL (.subtract borrow) q d bs u sd sr df)
      (atL (cond (FactorDivisionBits.trial u d borrow).1 .reject .accept)
        q (d.drop u.length) bs [] ((d.take u.length).reverse ++ sd)
        (u.reverse ++ sr) ((FactorDivisionBits.trial u d borrow).2.reverse ++ df)) (u.length + 1) := by
  induction u generalizing d borrow sd sr df with
  | nil =>
    cases d <;> cases borrow <;> apply workStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons a u ih =>
    cases d with
    | nil =>
      let c := FactorDivisionBits.borrowBit a false borrow
      let z := FactorDivisionBits.diffBit a false borrow
      have h : Work (atL (.subtract borrow) q [] bs (a :: u) sd sr df)
          (atL (.subtract c) q [] bs u sd (a :: sr) (z :: df)) 1 := by
        cases a <;> cases borrow <;> apply workStep <;> first | rfl | (intro k; cases k <;> rfl)
      simpa [FactorDivisionBits.trial, c, z, List.reverse_cons, List.append_assoc,
        Nat.add_comm 1 (u.length + 1)] using h.trans (ih [] c sd (a :: sr) (z :: df))
    | cons y ys =>
      let c := FactorDivisionBits.borrowBit a y borrow
      let z := FactorDivisionBits.diffBit a y borrow
      have h : Work (atL (.subtract borrow) q (y :: ys) bs (a :: u) sd sr df)
          (atL (.subtract c) q ys bs u (y :: sd) (a :: sr) (z :: df)) 1 := by
        cases a <;> cases y <;> cases borrow <;> apply workStep <;> first | rfl | (intro k; cases k <;> rfl)
      simpa [FactorDivisionBits.trial, c, z, List.reverse_cons, List.append_assoc,
        Nat.add_comm 1 (u.length + 1)] using h.trans (ih ys c (y :: sd) (a :: sr) (z :: df))

private theorem trimPath (q d bs sd sr df : List Bool) :
    Work (atL .trim q d bs [] sd sr df)
      (atL .writeRem q d bs [] sd sr (df.dropWhile (!·))) (df.length + 1) := by
  induction df with
  | nil => apply workStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons b df ih =>
    cases b with
    | false =>
      have h : Work (atL .trim q d bs [] sd sr (false :: df))
          (atL .trim q d bs [] sd sr df) 1 := by
        apply workStep <;> first | rfl | (intro k; cases k <;> rfl)
      simpa [List.dropWhile, Nat.add_comm 1 (df.length + 1)] using h.trans ih
    | true =>
      have h : Work (atL .trim q d bs [] sd sr (true :: df))
          (atL .writeRem q d bs [] sd sr (true :: df)) 1 := by
        apply workStep <;> first | rfl | (intro k; cases k <;> rfl)
      exact h.mono (by simp)

private theorem restoreDenPath (q d bs r sd : List Bool) :
    Work (atL .restoreDen q d bs r sd [] [])
      (atL .readBit q (sd.reverse ++ d) bs r [] [] []) (sd.length + 1) := by
  exact consume (fun xs acc => atL .restoreDen q acc bs r xs [] [])
    (fun acc => atL .readBit q acc bs r [] [] [])
    (by intros; apply workStep <;> first | rfl | (intro k; cases k <;> rfl))
    (by intros; apply workStep <;> first | rfl | (intro k; cases k <;> rfl)) sd d

private theorem rejectPath (q d bs sd sr df : List Bool) :
    Work (atL .reject q d bs [] sd sr df)
      (atL .readBit (FactorDivisionBits.digit false q) (sd.reverse ++ d) bs sr.reverse [] [] [])
      (sr.length + df.length + sd.length + 4) := by
  let out := FactorDivisionBits.digit false q
  have a : Work (atL .reject q d bs [] sd sr df) (atL .restoreRem out d bs [] sd sr df) 1 := by
    cases q <;> apply workStep <;> first | rfl | (intro k; cases k <;> rfl)
  have b := consume (fun xs acc => atL .restoreRem out d bs acc sd xs df)
    (fun acc => atL .clearDiff out d bs acc sd [] df)
    (by intros; apply workStep <;> first | rfl | (intro k; cases k <;> rfl))
    (by intros; apply workStep <;> first | rfl | (intro k; cases k <;> rfl)) sr []
  have c := clear (fun xs => atL .clearDiff out d bs sr.reverse sd [] xs)
    (atL .restoreDen out d bs sr.reverse sd [] [])
    (by intros; apply workStep <;> first | rfl | (intro k; cases k <;> rfl))
    (by apply workStep <;> first | rfl | (intro k; cases k <;> rfl)) df
  simp only [List.append_nil] at b
  convert ((a.trans b).trans c).trans (restoreDenPath out d bs sr.reverse sd) using 1
  omega

private theorem acceptPath (q d bs sd sr df : List Bool) :
    Work (atL .accept q d bs [] sd sr df)
      (atL .readBit (true :: q) (sd.reverse ++ d) bs (df.dropWhile (!·)).reverse [] [] [])
      (2 * df.length + sr.length + sd.length + 5) := by
  let out := true :: q
  let trimmed := df.dropWhile (!·)
  have a : Work (atL .accept q d bs [] sd sr df) (atL .trim out d bs [] sd sr df) 1 := by
    apply workStep <;> first | rfl | (intro k; cases k <;> rfl)
  have b := trimPath out d bs sd sr df
  have c := consume (fun xs acc => atL .writeRem out d bs acc sd sr xs)
    (fun acc => atL .clearSaved out d bs acc sd sr [])
    (by intros; apply workStep <;> first | rfl | (intro k; cases k <;> rfl))
    (by intros; apply workStep <;> first | rfl | (intro k; cases k <;> rfl)) trimmed []
  simp only [List.append_nil] at c
  have e := clear (fun xs => atL .clearSaved out d bs trimmed.reverse sd xs [])
    (atL .restoreDen out d bs trimmed.reverse sd [] [])
    (by intros; apply workStep <;> first | rfl | (intro k; cases k <;> rfl))
    (by apply workStep <;> first | rfl | (intro k; cases k <;> rfl)) sr
  apply ((((a.trans b).trans c).trans e).trans (restoreDenPath out d bs trimmed.reverse sd)).mono
  have hlen : trimmed.length ≤ df.length := (List.dropWhile_sublist (l := df) (!·)).length_le
  omega

/-- Process one numerator bit. Trial subtraction and restoration inspect no more
denominator bits than there are bits of the shifted remainder. -/
theorem roundStep (q d bs r : List Bool) (b : Bool) :
    Work (atL .readBit q d (b :: bs) r [] [] [])
      (atL .readBit (FactorDivisionBits.divisionStep d (q, r) b).1 d bs
        (FactorDivisionBits.divisionStep d (q, r) b).2 [] [] [])
      (6 * (r.length + 1) + 10) := by
  let u := FactorDivisionBits.digit b r
  let lhs := FactorDivisionBits.trial u d false
  have a : Work (atL .readBit q d (b :: bs) r [] [] [])
      (atL (.subtract false) q d bs u [] [] []) 1 := by
    cases b <;> cases r <;> apply workStep <;> first | rfl | (intro k; cases k <;> rfl)
  have sub := subtractRun q bs u d false [] [] []
  simp only [List.append_nil] at sub
  change Work _ (atL (cond lhs.1 .reject .accept) q (d.drop u.length) bs []
    (d.take u.length).reverse u.reverse lhs.2.reverse) _ at sub
  have hu : u.length ≤ r.length + 1 := FactorDivisionBits.digit_length b r
  have hraw : lhs.2.length = u.length := FactorDivisionBits.trial_length u d false
  have htake : (d.take u.length).length ≤ u.length := List.length_take_le ..
  change Work _ (atL .readBit (FactorDivisionBits.digit (!lhs.1) q) d bs
    (if lhs.1 then u else FactorDivisionBits.trim lhs.2) [] [] []) _
  cases hb : lhs.1 with
  | false =>
    rw [hb] at sub
    have h := acceptPath q (d.drop u.length) bs (d.take u.length).reverse u.reverse lhs.2.reverse
    simp only [List.reverse_reverse, List.take_append_drop, List.length_reverse] at h
    exact ((a.trans sub).trans h).mono (by omega)
  | true =>
    rw [hb] at sub
    have h := rejectPath q (d.drop u.length) bs (d.take u.length).reverse u.reverse lhs.2.reverse
    simp only [List.reverse_reverse, List.take_append_drop, List.length_reverse] at h
    exact ((a.trans sub).trans h).mono (by omega)

end FactorDivisionController

/- A quadratic clock for finite-stack binary long division, in the sum of both input lengths. -/

namespace FactorDivisionTime

open FactorDivisionBits FactorDivisionController FactorQuotientSpec Computability Turing

theorem work_to_evals {a b : Config} {t : ℕ} (h : Work a b t) :
    Nonempty (StateTransition.EvalsToInTime (TM2.step program) a (some b) t) := by
  induction h with
  | refl c => exact ⟨StateTransition.EvalsToInTime.refl _ _⟩
  | one hs => exact ⟨⟨⟨1, hs⟩, Nat.le_refl _⟩⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨u⟩ := ih₁
    obtain ⟨v⟩ := ih₂
    exact ⟨⟨u.toEvalsTo.trans _ _ _ _ v.toEvalsTo, by
      dsimp [StateTransition.EvalsTo.trans]
      have := u.steps_le_m
      have := v.steps_le_m
      omega⟩⟩
  | mono _ hle ih =>
    obtain ⟨u⟩ := ih
    exact ⟨⟨u.toEvalsTo, u.steps_le_m.trans hle⟩⟩

noncomputable def divisionClock : Polynomial ℕ := 6 * Polynomial.X ^ 2 + 19 * Polynomial.X + 5

private theorem run_rounds (d bs : List Bool) (qr : List Bool × List Bool) (L : ℕ)
    (hsize : qr.2.length + bs.length ≤ L) :
    Work (atL .readBit qr.1 d bs qr.2 [] [] [])
      (atL .readBit (bs.foldl (divisionStep d) qr).1 d [] (bs.foldl (divisionStep d) qr).2 [] [] [])
      (bs.length * (6*(L+1)+10)) ∧ (bs.foldl (divisionStep d) qr).2.length ≤ L := by
  induction bs generalizing qr with
  | nil => exact ⟨by simpa using Work.refl (atL .readBit qr.1 d [] qr.2 [] [] []), by simpa using hsize⟩
  | cons b bs ih =>
    have hnew := (divisionStep_lengths d qr b).2
    simp only [List.length_cons] at hsize
    obtain ⟨hrest, hend⟩ := ih (divisionStep d qr b) (by omega)
    refine ⟨((roundStep qr.1 d bs qr.2 b).trans hrest).mono ?_, hend⟩
    simp only [List.length_cons, Nat.succ_mul]
    omega

private theorem clock_arith (L D R : ℕ) (hR : R ≤ L) :
    L + 2 + L * (6 * (L + 1) + 10) + (D + R + 3) ≤ divisionClock.eval (L+D) := by
  have hL : L ≤ L+D := by omega
  have hD : D ≤ L+D := by omega
  calc
    _ ≤ (L+D) + 2 + (L+D) * (6 * ((L+D) + 1) + 10) + (2 * (L+D) + 3) := by
      apply Nat.add_le_add
      · apply Nat.add_le_add (by omega)
        exact Nat.mul_le_mul hL (by omega)
      · omega
    _ = _ := by simp [divisionClock]; ring

private theorem divide_words (x den : List Bool) : Work
    (atL .start x den [] [] [] [] [])
    (cfg none (divide x den) (remainderFlag x den) [] [] [] [] [])
    (divisionClock.eval (x.length+den.length)) := by
  cases den with
  | nil =>
    apply (initZero x).mono
    simp [divisionClock]
    omega
  | cons d ds =>
    let den := d :: ds
    obtain ⟨hr, hlen⟩ := run_rounds den x.reverse ([], []) x.length (by simp)
    rw [List.length_reverse] at hr
    let finalState := x.reverse.foldl (divisionStep den) ([], [])
    have h := ((initNonzero x d ds).trans hr).trans (finishPath finalState.1 den finalState.2)
    exact h.mono (clock_arith x.length den.length finalState.2.length hlen)

private theorem start_cfg (x y : ℕ) : division.beginCfg x y = atL .start (encodeNat x) (encodeNat y) [] [] [] [] [] := by
  apply congrArg (fun s => (⟨some Label.start, (none,none), s⟩ : Config))
  funext k
  cases k <;> rfl

private theorem stop_cfg (x y : ℕ) : division.endCfg x y =
    cfg none (encodeNat (x/y)) (if y = 0 ∨ x % y = 0 then [] else [true]) [] [] [] [] [] := by
  apply congrArg (fun s => (⟨none, (none,none), s⟩ : Config))
  funext k
  cases k <;> rfl

/-- On natural number inputs the finite machine returns the encoded quotient, including at a zero divisor. -/
theorem division_correct : division.CorrectIn divisionClock := by
  intro x y
  have h := divide_words (encodeNat x) (encodeNat y)
  rw [divide_encode, remainderFlag_encode] at h
  rw [start_cfg, stop_cfg]
  exact work_to_evals h

/-- Polynomial-time witness for embedding the quotient subroutine. -/
theorem exists_clock : ∃ P : Polynomial ℕ, division.CorrectIn P := ⟨divisionClock, division_correct⟩

end FactorDivisionTime

namespace OMA.FactoringH2.Driver

open Turing TM2

inductive Stack
  | io | pending | seedRev | widthRev | counter | temp | mirror
  | num | den | original | divisor | outputRev
  deriving DecidableEq

inductive Label
  | start | inputTag | inputBit | inputEnd | increment | counterRestore
  | trimRoot | packRoot | saveSeed | startWidth | saveWidth
  | badInput | badCounter | badTemp
  | next | nodeBit | nodeEnd
  | copySeed | restoreSeed | copyWidth | restoreWidth | startQuery | packQuery
  | ask | resume | divisorBit | divisorEnd | restoreDivisor
  | copyOriginal | restoreOriginal | divide | afterDivide
  | clearOriginal | reverseQuotient | packQuotient | reverseDivisor | packDivisor
  | clearQuotient | clearDivisor | clearFlag | emit | finishSeed | finishWidth | finishOutput
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList
  [.io, .pending, .seedRev, .widthRev, .counter, .temp, .mirror,
    .num, .den, .original, .divisor, .outputRev]
  (by intro k; cases k <;> decide)

instance : Fintype Label := Fintype.ofList
  [.start, .inputTag, .inputBit, .inputEnd, .increment, .counterRestore,
    .trimRoot, .packRoot, .saveSeed, .startWidth, .saveWidth,
    .badInput, .badCounter, .badTemp,
    .next, .nodeBit, .nodeEnd,
    .copySeed, .restoreSeed, .copyWidth, .restoreWidth, .startQuery, .packQuery,
    .ask, .resume, .divisorBit, .divisorEnd, .restoreDivisor,
    .copyOriginal, .restoreOriginal, .divide, .afterDivide,
    .clearOriginal, .reverseQuotient, .packQuotient, .reverseDivisor, .packDivisor,
    .clearQuotient, .clearDivisor, .clearFlag, .emit, .finishSeed, .finishWidth, .finishOutput]
  (by intro l; cases l <;> decide)

abbrev Reg := Option Bool × Option Bool
abbrev Cfg := TM2.Cfg (fun _ : Stack => Bool) Label Reg
abbrev Code := TM2.Stmt (fun _ : Stack => Bool) Label Reg

def jump (l : Label) : Code := .load (fun _ => (none, none)) (.goto fun _ => l)

def halt : Code := .load (fun _ => (none, none)) .halt

def put (k : Stack) (b : Bool) (thenDo : Code) : Code := .push k (fun _ => b) thenDo

def putBit (k : Stack) (thenDo : Code) : Code := .push k (fun r => r.1.getD false) thenDo

def branchBit : Code → Code → Code := .branch (fun r => r.1.getD false)

def take (k : Stack) (item empty : Code) : Code :=
  .pop k (fun _ o => (o, none)) (.branch (fun r => r.1.isSome) item empty)

def trimHigh (k : Stack) (again done : Label) : Code :=
  .peek k (fun _ o => (o, none))
    (.branch (fun r => r.1 == some false) (take k (jump again) (jump done)) (jump done))

def transfer (src dest : Stack) (again done : Label) : Code :=
  take src (putBit dest (jump again)) (jump done)

def copyReverse (src dest tmp : Stack) (again done : Label) : Code :=
  take src (putBit dest (putBit tmp (jump again))) (jump done)

def erase (k : Stack) (again : Label) (done : Code) : Code :=
  take k (jump again) done

def delimit (k : Stack) (thenDo : Code) : Code := put k false (put k false thenDo)

def putPair (k : Stack) (thenDo : Code) : Code := putBit k (put k true thenDo)

def putPairRev (k : Stack) (thenDo : Code) : Code := put k true (putBit k thenDo)

def hasTwo (k : Stack) (yes no : Code) : Code :=
  .pop k (fun _ o => (o, none))
    (.branch (fun r => r.1.isSome)
      (.peek k (fun r o => (r.1, o)) (putBit k (.branch (fun r => r.2.isSome) yes no)))
      no)

/-- The caller expects the oracle to replace the IO word at ask with a canonical
encoded divisor. At divide, the division block replaces num by the quotient
and den by an empty word or a one-bit nonzero-remainder flag. -/
def program : Label → Code
  | .start => put .counter true (jump .inputTag)
  | .inputTag => take .io (branchBit (jump .inputBit) (jump .inputEnd)) (jump .badInput)
  | .inputBit => take .io (putBit .temp (jump .increment)) (jump .badInput)
  | .inputEnd =>
      take .io (branchBit (jump .badInput) (delimit .pending (jump .trimRoot))) (jump .badInput)
  | .increment =>
      take .counter (branchBit (put .mirror false (jump .increment))
        (put .counter true (jump .counterRestore))) (put .counter true (jump .counterRestore))
  | .counterRestore => transfer .mirror .counter .counterRestore .inputTag
  | .trimRoot => trimHigh .temp .trimRoot .packRoot
  | .packRoot =>
      take .temp (putPair .pending (jump .packRoot)) (jump .saveSeed)
  | .saveSeed => transfer .io .seedRev .saveSeed .startWidth
  | .startWidth => put .widthRev true (put .widthRev false (jump .saveWidth))
  | .saveWidth =>
      take .counter (putPairRev .widthRev (jump .saveWidth)) (delimit .widthRev (jump .next))
  | .badInput => erase .io .badInput (jump .badCounter)
  | .badCounter => erase .counter .badCounter (jump .badTemp)
  | .badTemp => erase .temp .badTemp halt
  | .next =>
      take .pending (branchBit (jump .nodeBit) (jump .nodeEnd)) (jump .finishSeed)
  | .nodeBit =>
      take .pending (putBit .temp (jump .next)) (jump .finishSeed)
  | .nodeEnd => take .pending (jump .copySeed) (jump .finishSeed)
  | .copySeed => copyReverse .seedRev .io .mirror .copySeed .restoreSeed
  | .restoreSeed => transfer .mirror .seedRev .restoreSeed .copyWidth
  | .copyWidth => copyReverse .widthRev .io .mirror .copyWidth .restoreWidth
  | .restoreWidth => transfer .mirror .widthRev .restoreWidth .startQuery
  | .startQuery => delimit .io (jump .packQuery)
  | .packQuery => take .temp (putBit .num (putPair .io (jump .packQuery))) (jump .ask)
  | .ask => jump .resume
  | .resume => take .io (branchBit (jump .divisorBit) (jump .divisorEnd)) (jump .clearQuotient)
  | .divisorBit => take .io (putBit .temp (jump .resume)) (jump .clearQuotient)
  | .divisorEnd => take .io (jump .restoreDivisor) (jump .clearQuotient)
  | .restoreDivisor =>
      take .temp (putBit .den (putBit .divisor (jump .restoreDivisor))) (jump .copyOriginal)
  | .copyOriginal => transfer .num .temp .copyOriginal .restoreOriginal
  | .restoreOriginal =>
      take .temp (putBit .num (putBit .original (jump .restoreOriginal))) (jump .divide)
  | .divide => jump .afterDivide
  | .afterDivide =>
      take .den (jump .clearQuotient)
        (hasTwo .divisor (hasTwo .num (jump .clearOriginal) (jump .clearQuotient))
          (jump .clearQuotient))
  | .clearOriginal => erase .original .clearOriginal (jump .reverseQuotient)
  | .reverseQuotient =>
      take .num (putBit .temp (jump .reverseQuotient)) (delimit .pending (jump .packQuotient))
  | .packQuotient =>
      take .temp (putPair .pending (jump .packQuotient)) (jump .reverseDivisor)
  | .reverseDivisor =>
      take .divisor (putBit .temp (jump .reverseDivisor)) (delimit .pending (jump .packDivisor))
  | .packDivisor => take .temp (putPair .pending (jump .packDivisor)) (jump .next)
  | .clearQuotient => erase .num .clearQuotient (jump .clearDivisor)
  | .clearDivisor => erase .divisor .clearDivisor (jump .clearFlag)
  | .clearFlag => erase .den .clearFlag (jump .emit)
  | .emit => take .original (putPairRev .outputRev (jump .emit)) (delimit .outputRev (jump .next))
  | .finishSeed => erase .seedRev .finishSeed (jump .finishWidth)
  | .finishWidth => erase .widthRev .finishWidth (jump .finishOutput)
  | .finishOutput => take .outputRev (putBit .io (jump .finishOutput)) halt

end OMA.FactoringH2.Driver

namespace OMA.FactoringH2.Mount

open Turing Turing.TM2 FactorMachineLift FactorOracleMachine FactorQuotientSpec
open OMA.FactoringH2.Driver
open OMA.S_wpc_factoring_in_p (enc)

abbrev Query := ℕ × ℕ × List Bool

def encodeQuery (x : Query) : List Bool := enc x.1 ++ enc x.2.1 ++ x.2.2

variable (D : Routine)

abbrev PrivateIndex := {k : D.K // k ≠ D.numerator ∧ k ≠ D.denominator}
abbrev Idx := Stack ⊕ PrivateIndex D
abbrev PC := Label ⊕ D.Λ
abbrev HostReg := Reg × D.σ

def divIndex (k : D.K) : Idx D :=
  if hn : k = D.numerator then .inl .num else
  if hd : k = D.denominator then .inl .den else .inr ⟨k, hn, hd⟩

def divEmbedding : D.K ↪ Idx D where
  toFun := divIndex D
  inj' := by
    intro a b hab
    by_cases ha : a = D.numerator <;> by_cases hb : b = D.numerator <;>
      by_cases hda : a = D.denominator <;> by_cases hdb : b = D.denominator <;>
      simp_all [divIndex]

def outerLift : Lift (fun _ : Stack => Bool) (fun _ : Idx D => Bool)
    Label (PC D) Reg (HostReg D) where
  stack := ⟨Sum.inl, Sum.inl_injective⟩
  symbol _ := Equiv.refl _
  label := Sum.inl
  exitLabel := none
  read := Prod.fst
  write w v := (v, w.2)
  read_write _ _ := rfl
  write_write _ _ _ := rfl

def divisionLift : Lift (fun _ : D.K => Bool) (fun _ : Idx D => Bool)
    D.Λ (PC D) D.σ (HostReg D) where
  stack := divEmbedding D
  symbol _ := Equiv.refl _
  label := Sum.inr
  exitLabel := some (.inl .afterDivide)
  read := Prod.snd
  write w v := (w.1, v)
  read_write _ _ := rfl
  write_write _ _ _ := rfl

def hostCode : PC D → TM2.Stmt (fun _ : Idx D => Bool) (PC D) (HostReg D)
  | .inl l => if l = .divide then .goto (fun _ => .inr D.entry)
              else (outerLift D).stmt (program l)
  | .inr l => (divisionLift D).stmt (D.code l)

def machine : OracleProgram where
  K := Idx D
  Λ := PC D
  σ := HostReg D
  k₀ := .inl .io
  k₁ := .inl .io
  arg := .inl .io
  main := .inl .start
  call := .inl .ask
  resume := .inl .resume
  initialState := ((none, none), D.initial)
  m := hostCode D

def outerTapes (s : Stack → List Bool) : Idx D → List Bool := Sum.elim s (fun _ => [])

def embed (c : Driver.Cfg) : (machine D).Cfg :=
  ⟨c.l.map Sum.inl, (c.var, D.initial), outerTapes D c.stk⟩

theorem outerMatch (c : Driver.Cfg) :
    (outerLift D).Matches ((none, none), D.initial) (fun _ => []) c (embed D c) := by
  refine ⟨?_, rfl, ⟨?_, ?_⟩⟩
  · change c.l.map Sum.inl = (outerLift D).mapLabel c.l
    cases c.l <;> rfl
  · intro k
    exact (List.map_id _).symm
  · rintro (k | k) h
    · exact False.elim (h k rfl)
    · rfl

abbrev Runs (split : Query → ℕ) (charge : Polynomial ℕ) :=
  FactorWordOracle.Run (machine D) encodeQuery enc split charge.eval

theorem lift_outer_step (split : Query → ℕ) (charge : Polynomial ℕ)
    {c z : Driver.Cfg} (ha : c.l ≠ some .ask) (hd : c.l ≠ some .divide)
    (hs : TM2.step program c = some z) :
    Runs D split charge (embed D c) (embed D z) 1 := by
  rcases c with ⟨lo, v, s⟩
  cases lo with
  | none => cases hs
  | some l =>
    have hl : l ≠ .divide := fun h => hd (congrArg some h)
    have hq : l ≠ .ask := fun h => ha (congrArg some h)
    have he : TM2.stepAux (program l) v s = z := Option.some.inj hs
    subst z
    apply FactorWordOracle.Run.normal
    · exact fun h => hq (Sum.inl.inj (Option.some.inj h))
    · change some (TM2.stepAux (hostCode D (.inl l)) (v, D.initial) (outerTapes D s)) = _
      rw [hostCode, if_neg hl]
      apply congrArg some
      have h := (outerLift D).stepAux_stmt (program l) ((none, none), D.initial) (fun _ => [])
        v s (outerTapes D s) (outerMatch D ⟨some l, v, s⟩).stack_eq
      exact h.unique _ (outerMatch D _)

def state (label : Option Label) (s : Stack → List Bool) : Driver.Cfg :=
  ⟨label, (none, none), s⟩

abbrev atLabel (label : Label) := state (some label)

def mounted (s : Stack → List Bool) (c : D.Cfg) : (machine D).Cfg :=
  ⟨(divisionLift D).mapLabel c.l, ((none, none), c.var), fun j => match j with
    | .inl .num => c.stk D.numerator
    | .inl .den => c.stk D.denominator
    | .inl k => s k
    | .inr k => c.stk k.1⟩

theorem divMatch (s : Stack → List Bool) (c : D.Cfg) :
    (divisionLift D).Matches ((none, none), D.initial) (outerTapes D s) c (mounted D s c) := by
  refine ⟨rfl, rfl, ⟨?_, ?_⟩⟩
  · intro k
    change (mounted D s c).stk (divIndex D k) = (c.stk k).map id
    by_cases hn : k = D.numerator
    · subst k
      simp [mounted, divIndex]
    · by_cases hd : k = D.denominator
      · subst k
        simp [mounted, divIndex, hn]
      · simp [mounted, divIndex, hn, hd]
  · rintro (j | j) h
    · cases j <;> try rfl
      · exfalso; apply h D.numerator; change divIndex D _ = _; simp [divIndex]
      · exfalso; apply h D.denominator; change divIndex D _ = _; simp [divIndex, D.separate.symm]
    · exfalso
      apply h j.1
      change divIndex D _ = _
      simp [divIndex, j.2.1, j.2.2]

theorem division_steps (split : Query → ℕ) (charge : Polynomial ℕ) (s : Stack → List Bool)
    {a b : D.Cfg} (k : ℕ)
    (he : (flip bind (TM2.step D.code))^[k] (some a) = some b) :
    Runs D split charge (mounted D s a) (mounted D s b) k := by
  induction k generalizing a with
  | zero =>
    have hab : a = b := Option.some.inj he
    subst b
    exact .refl _
  | succ k ih =>
    rw [Function.iterate_succ_apply] at he
    change (flip bind (TM2.step D.code))^[k] (TM2.step D.code a) = some b at he
    cases hstep : TM2.step D.code a with
    | none =>
      rw [hstep, Function.iterate_fixed (f := flip bind (TM2.step D.code)) (x := none) rfl k] at he
      cases he
    | some next =>
      obtain ⟨actual, hactual, hm⟩ := (divisionLift D).step_matches (P := hostCode D)
        (fun _ => rfl) (divMatch D s a) hstep
      have hnormal : (mounted D s a).l ≠ some (machine D).call := by
        change (divisionLift D).mapLabel a.l ≠ some (Sum.inl Label.ask)
        cases a.l <;> simp [divisionLift, Lift.mapLabel]
      rw [hm.unique _ (divMatch D s next)] at hactual
      have firstStep : Runs D split charge _ _ 1 := .normal hnormal hactual
      have later := ih (hstep ▸ he)
      simpa only [Nat.add_comm 1 k] using firstStep.trans later

def divResult (x y : ℕ) (s : Stack → List Bool) : Stack → List Bool :=
  Function.update (Function.update s .num (x/y).bits) .den
    (if y = 0 ∨ x % y = 0 then [] else [true])

theorem doDivision {P : Polynomial ℕ} (hD : D.CorrectIn P) (split : Query → ℕ)
    (charge : Polynomial ℕ) (x y : ℕ) (s : Stack → List Bool)
    (hx : s .num = x.bits) (hy : s .den = y.bits) :
    Runs D split charge (embed D (atLabel .divide s))
      (embed D (atLabel .afterDivide (divResult x y s)))
      (1 + P.eval (x.bits.length + y.bits.length)) := by
  have entry : Runs D split charge (embed D (atLabel .divide s))
      (mounted D s (D.beginCfg x y)) 1 := by
    apply FactorWordOracle.Run.normal (by intro h; cases h)
    apply congrArg some
    change TM2.stepAux (.goto (fun _ => Sum.inr D.entry)) _ _ = _
    unfold mounted
    simp only [TM2.stepAux]
    congr 1
    funext j
    rcases j with j | j
    · cases j <;> simp [Routine.beginCfg, Routine.inputs, outerTapes, state,
        FactorDivisionBits.encodeNat_eq_bits, hx, hy, D.separate.symm]
    · simp [Routine.beginCfg, Routine.inputs, outerTapes, state, j.2.1, j.2.2]
  have hend : mounted D s (D.endCfg x y) =
      embed D (atLabel .afterDivide (divResult x y s)) := by
    unfold mounted embed
    congr 1
    funext j
    rcases j with j | j
    · cases j <;> simp [Routine.endCfg, Routine.inputs, outerTapes, state,
        FactorDivisionBits.encodeNat_eq_bits, divResult, Function.update, D.separate.symm]
    · simp [Routine.endCfg, Routine.inputs, outerTapes, j.2.1, j.2.2]
  obtain ⟨hr⟩ := hD x y
  have hd := division_steps D split charge s hr.steps hr.evals_in_steps
  rw [hend] at hd
  exact entry.trans (hd.mono (by simpa only [FactorDivisionBits.encodeNat_eq_bits] using hr.steps_le_m))

theorem doOracle (split : Query → ℕ) (charge : Polynomial ℕ) (q : Query)
    (s : Stack → List Bool) (h : s .io = encodeQuery q) :
    Runs D split charge (embed D (atLabel .ask s))
      (embed D (atLabel .resume (Function.update s .io (enc (split q)))))
      (charge.eval (encodeQuery q).length) := by
  have hup : Function.update (outerTapes D s) ((machine D).arg) (enc (split q)) =
      outerTapes D (Function.update s .io (enc (split q))) := by
    funext k
    rcases k with k | k
    · cases k <;> rfl
    · rfl
  have hrun := @FactorWordOracle.Run.oracle (machine D) Query ℕ encodeQuery enc split charge.eval q
    ((none, none), D.initial) (outerTapes D s) h
  erw [hup] at hrun
  exact hrun

theorem initial (w : List Bool) : initList (machine D).tm w =
    embed D (atLabel .start (Function.update (fun _ => []) .io w)) := by
  unfold initList embed
  congr 1
  funext j
  rcases j with j | j
  · cases j <;> rfl
  · rfl

theorem finalCfg (w : List Bool) : haltList (machine D).tm w =
    embed D (state none (Function.update (fun _ => []) .io w)) := by
  unfold haltList embed
  congr 1
  funext j
  rcases j with j | j
  · cases j <;> rfl
  · rfl

end OMA.FactoringH2.Mount

namespace OMA.FactoringH2.Driver

open Turing TM2
open Mount (state atLabel)

inductive Work : Driver.Cfg → Driver.Cfg → ℕ → Prop
  | refl (c) : Work c c 0
  | one {c d} (ha : c.l ≠ some .ask) (hd : c.l ≠ some .divide)
      (h : TM2.step program c = some d) : Work c d 1
  | trans {a b c t u} : Work a b t → Work b c u → Work a c (t + u)
  | mono {a b t u} : Work a b t → t ≤ u → Work a b u

theorem lift_work (D : FactorQuotientSpec.Routine) (split : Mount.Query → ℕ) (charge : Polynomial ℕ)
    {a b : Driver.Cfg} {t : ℕ} (h : Work a b t) :
    Mount.Runs D split charge (Mount.embed D a) (Mount.embed D b) t := by
  induction h with
  | refl => exact .refl _
  | one ha hd hs => exact Mount.lift_outer_step D split charge ha hd hs
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | mono _ ht ih => exact ih.mono ht

theorem workStep {l : Label} {s : Stack → List Bool} {dest : Driver.Cfg}
    (ha : l ≠ .ask) (hd : l ≠ .divide)
    (hl : (stepAux (program l) (none, none) s).l = dest.l)
    (hv : (stepAux (program l) (none, none) s).var = dest.var)
    (hs : ∀ k, (stepAux (program l) (none, none) s).stk k = dest.stk k) :
    Work (atLabel l s) dest 1 := by
  apply Work.one (fun he => ha (Option.some.inj he)) (fun he => hd (Option.some.inj he))
  apply congrArg some
  change stepAux _ _ _ = dest
  have hstk := funext hs
  cases h : stepAux (program l) (none, none) s with
  | mk L V S =>
    rw [h] at hl hv hstk
    cases dest
    congr

theorem consume {α β : Type} (stage : List α → List β → Driver.Cfg) (finish : List β → Driver.Cfg)
    (pushValue : α → List β)
    (step : ∀ b xs acc, Work (stage (b :: xs) acc) (stage xs (pushValue b ++ acc)) 1)
    (done : ∀ acc, Work (stage [] acc) (finish acc) 1)
    (xs : List α) (acc : List β) :
    Work (stage xs acc) (finish (xs.reverse.flatMap pushValue ++ acc)) (xs.length + 1) := by
  induction xs generalizing acc with
  | nil => simpa using done acc
  | cons b xs ih =>
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm 1 (xs.length + 1)] using
      (step b xs acc).trans (ih (pushValue b ++ acc))

theorem consume₂ {α β γ : Type} (stage : List α → List β → List γ → Driver.Cfg)
    (finish : List β → List γ → Driver.Cfg)
    (push₁ : α → List β) (push₂ : α → List γ)
    (step : ∀ b xs a c, Work (stage (b :: xs) a c) (stage xs (push₁ b ++ a) (push₂ b ++ c)) 1)
    (done : ∀ a c, Work (stage [] a c) (finish a c) 1)
    (xs : List α) (a : List β) (c : List γ) :
    Work (stage xs a c) (finish (xs.reverse.flatMap push₁ ++ a) (xs.reverse.flatMap push₂ ++ c))
      (xs.length + 1) := by
  induction xs generalizing a c with
  | nil => simpa using done a c
  | cons b xs ih =>
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm 1 (xs.length + 1)] using
      (step b xs a c).trans (ih (push₁ b ++ a) (push₂ b ++ c))

theorem erase_path (stage : List Bool → Driver.Cfg) (finish : Driver.Cfg)
    (step : ∀ b xs, Work (stage (b :: xs)) (stage xs) 1)
    (done : Work (stage []) finish 1)
    (xs : List Bool) :
    Work (stage xs) finish (xs.length + 1) := by
  have h := consume (fun xs (_ : List Bool) => stage xs) (fun _ => finish) (fun _ => [])
    (fun b xs _ => step b xs) (fun _ => done) xs []
  exact h

end OMA.FactoringH2.Driver

namespace OMA.FactoringH2

open OMA.S_wpc_factoring_in_p (enc)

def visit (split : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | 0, x => [x]
  | fuel + 1, x =>
    let d := split x
    if 2 ≤ d ∧ d < x ∧ d ∣ x then
      visit split fuel d ++ visit split fuel (x / d)
    else [x]

theorem visit_eq_rec (split : ℕ → ℕ) (fuel x : ℕ) :
    visit split fuel x = (Nat.rec (motive := fun _ => ℕ → List ℕ) (fun y => [y])
      (fun _ prev y =>
        let d := split y
        if 2 ≤ d ∧ d < y ∧ d ∣ y then prev d ++ prev (y / d) else [y]) fuel) x := by
  induction fuel generalizing x with
  | zero => rfl
  | succ fuel ih =>
    rw [visit]
    split <;> simp_all

theorem quotient_bounds {x d : ℕ} (hdx : d < x) (hdvd : d ∣ x) :
    2 ≤ x / d ∧ x / d ≤ x := by
  refine ⟨?_, Nat.div_le_self x d⟩
  by_contra! h
  have hle := Nat.mul_le_mul_right d (show x / d ≤ 1 by omega)
  rw [Nat.div_mul_cancel hdvd, one_mul] at hle
  omega

theorem divisor_test {x d : ℕ} :
    (2 ≤ d ∧ d < x ∧ d ∣ x) ↔ (2 ≤ d ∧ 2 ≤ x / d ∧ x % d = 0) := by
  constructor
  · intro ⟨hd₂, hdx, hdvd⟩
    exact ⟨hd₂, (quotient_bounds hdx hdvd).1, Nat.mod_eq_zero_of_dvd hdvd⟩
  · intro ⟨hd₂, hq₂, hrem⟩
    have hdvd := Nat.dvd_of_mod_eq_zero hrem
    refine ⟨hd₂, ?_, hdvd⟩
    have h := Nat.mul_lt_mul_of_pos_right (show 1 < x / d by omega) (show 0 < d by omega)
    simpa only [Nat.one_mul, Nat.div_mul_cancel hdvd] using h

theorem bits_two_iff (n : ℕ) : 2 ≤ n.bits.length ↔ 2 ≤ n := by
  rw [Nat.size_eq_bits_len]
  change 1 < n.size ↔ _
  exact Nat.lt_size

theorem visit_bounds (split : ℕ → ℕ) (fuel x : ℕ) :
    2 ^ (visit split fuel x).length ≤ max 2 x ∧ ∀ a ∈ visit split fuel x, a ≤ x := by
  induction fuel generalizing x with
  | zero => simp [visit]
  | succ fuel ih =>
    rw [visit]
    split
    next hd =>
      obtain ⟨hd₂, hdx, hdvd⟩ := hd
      obtain ⟨hq₂, hqx⟩ := quotient_bounds hdx hdvd
      obtain ⟨hdl, hda⟩ := ih (split x)
      obtain ⟨hql, hqa⟩ := ih (x / split x)
      rw [max_eq_right hd₂] at hdl
      rw [max_eq_right hq₂] at hql
      refine ⟨?_, ?_⟩
      · rw [List.length_append, pow_add]
        exact (Nat.mul_le_mul hdl hql).trans
          (by rw [Nat.mul_comm, Nat.div_mul_cancel hdvd]; exact le_max_right _ _)
      · intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact (hda a ha).trans hdx.le
        · exact (hqa a ha).trans hqx
    next hd =>
      simp

theorem enc_length (x : ℕ) : (enc x).length = x.size + x.size + 2 := by
  have hb (bs : List Bool) :
      (bs.flatMap (fun b => [true, b])).length = bs.length + bs.length := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp [ih]; omega
  simp [enc, hb, Nat.size_eq_bits_len]

theorem visit_card_bound (split : ℕ → ℕ) (fuel x : ℕ) :
    (visit split fuel x).length ≤ (enc x).length := by
  let w := (enc x).length
  have hw₂ : 2 ≤ w := by dsimp [w]; rw [enc_length]; omega
  have hx : x < 2 ^ w := OMA.R_wpc_factoring_in_p_R1.lt_two_pow_enc_length x
  have hp : 2 < 2 ^ w := by
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hw₂
    omega
  change (visit split fuel x).length ≤ w
  by_contra! h
  have hlow := Nat.pow_le_pow_right (by decide : 0 < 2) h.le
  exact (not_le_of_gt (max_lt hp hx)) (hlow.trans (visit_bounds split fuel x).1)

theorem enc_length_mono {a x : ℕ} (h : a ≤ x) : (enc a).length ≤ (enc x).length := by
  have hs : a.size ≤ x.size := Nat.size_le.mpr (h.trans_lt (Nat.size_le.mp le_rfl))
  rw [enc_length, enc_length]
  omega

theorem visit_output_bound (split : ℕ → ℕ) (fuel x : ℕ) :
    ((visit split fuel x).flatMap enc).length ≤ (enc x).length * (enc x).length := by
  let w := (enc x).length
  let L := visit split fuel x
  have aux (l : List ℕ) (hl : ∀ a ∈ l, (enc a).length ≤ w) :
      (l.flatMap enc).length ≤ l.length * w := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simpa only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul,
        one_mul, Nat.add_comm] using
        (Nat.add_le_add (hl a (by simp)) (ih (fun b hb => hl b (by simp [hb]))))
  exact (aux L (fun a ha => enc_length_mono ((visit_bounds split fuel x).2 a ha))).trans
    (Nat.mul_le_mul_right w (visit_card_bound split fuel x))

def work (split : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, x =>
    let d := split x
    if 2 ≤ d ∧ d < x ∧ d ∣ x then
      1 + work split fuel d + work split fuel (x / d)
    else 1

theorem work_eq (split : ℕ → ℕ) (fuel x : ℕ) :
    work split fuel x + 1 = 2 * (visit split fuel x).length := by
  induction fuel generalizing x with
  | zero => simp [work, visit]
  | succ fuel ih =>
    by_cases hd : 2 ≤ split x ∧ split x < x ∧ split x ∣ x
    · simp only [work, visit, if_pos hd, List.length_append]
      have hL := ih (split x)
      have hR := ih (x / split x)
      omega
    · simp [work, visit, hd]

abbrev Frame := ℕ × ℕ

theorem split_halves {x d fuel : ℕ} (hd : 2 ≤ d ∧ d < x ∧ d ∣ x)
    (hx : x < 2 ^ (fuel + 1)) : d < 2 ^ fuel ∧ x / d < 2 ^ fuel := by
  obtain ⟨hd₂, hdx, hdvd⟩ := hd
  have hq₂ := (quotient_bounds hdx hdvd).1
  have hmul := Nat.div_mul_cancel hdvd
  have hdhalf := Nat.mul_le_mul_right d hq₂
  have hqhalf := Nat.mul_le_mul_left (x / d) hd₂
  rw [hmul] at hdhalf hqhalf
  rw [pow_succ] at hx
  constructor <;> omega

end OMA.FactoringH2

namespace OMA.FactoringH2

open OMA.S_wpc_factoring_in_p (enc)

def frame (bits : List Bool) : List Bool :=
  bits.flatMap (fun b => [true, b]) ++ [false, false]

theorem frame_cons (b : Bool) (bits : List Bool) :
    frame (b :: bits) = true :: b :: frame bits := rfl

def splitFrame : List Bool → Option (List Bool × List Bool)
  | false :: false :: rest => some ([], rest)
  | true :: b :: rest => (splitFrame rest).map (fun (bits, tail) => (b :: bits, tail))
  | _ => none

theorem splitFrame_frame (bits seed : List Bool) :
    splitFrame (frame bits ++ seed) = some (bits, seed) := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simp only [frame_cons, List.cons_append, splitFrame, ih, Option.map_some]

theorem splitFrame_sound {input bits seed : List Bool}
    (h : splitFrame input = some (bits, seed)) : input = frame bits ++ seed := by
  induction input using splitFrame.induct generalizing bits seed with
  | case1 rest =>
    simp only [splitFrame, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | case2 b rest ih =>
    cases hs : splitFrame rest with
    | none => simp [splitFrame, hs] at h
    | some br =>
      rcases br with ⟨bs, tail⟩
      simp only [splitFrame, hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [frame_cons]
      exact congrArg (fun r => true :: b :: r) (ih hs)
  | case3 input h₁ h₂ =>
    simp_all [splitFrame]

def increment : List Bool → List Bool
  | [] => [true]
  | false :: bits => true :: bits
  | true :: bits => false :: increment bits

theorem increment_bits (n : ℕ) : increment n.bits = (n + 1).bits := by
  induction n using Nat.binaryRec' with
  | zero => simp [increment]
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h]
    cases b
    · have he : Nat.bit false n + 1 = Nat.bit true n := by simp [Nat.bit_val]
      rw [he, Nat.bits_append_bit n true (by simp)]
      rfl
    · have he : Nat.bit true n + 1 = Nat.bit false (n + 1) := by
        simp [Nat.bit_val]
        omega
      rw [he, Nat.bits_append_bit (n+1) false (by omega)]
      simp only [increment, ih]

end OMA.FactoringH2

namespace OMA.FactoringH2.Driver

open Mount (atLabel)

def bootTapes (input rev counter carry pending : List Bool) : Stack → List Bool
  | .io => input
  | .temp => rev
  | .counter => counter
  | .mirror => carry
  | .pending => pending
  | _ => []

def boot (l : Label) (input rev counter carry pending : List Bool) :=
  atLabel l (bootTapes input rev counter carry pending)

theorem counter_restore (input rev counter carry : List Bool) :
    Work (boot .counterRestore input rev counter carry [])
      (boot .inputTag input rev (carry.reverse ++ counter) [] []) (carry.length + 1) := by
  have h := consume
    (fun carry result => boot .counterRestore input rev result carry [])
    (fun result => boot .inputTag input rev result [] []) (fun b => [b])
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl))
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl))
    carry counter
  simpa [List.flatMap_singleton] using h

theorem increment_path (input rev counter carry : List Bool) :
    Work (boot .increment input rev counter carry [])
      (boot .inputTag input rev (carry.reverse ++ increment counter) [] [])
      (2 * counter.length + carry.length + 2) := by
  induction counter generalizing carry with
  | nil =>
    have h : Work (boot .increment input rev [] carry [])
        (boot .counterRestore input rev [true] carry []) 1 := by
      apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
    apply (h.trans (counter_restore input rev [true] carry)).mono
    simp
    omega
  | cons b bs ih =>
    cases b with
    | false =>
      have h : Work (boot .increment input rev (false :: bs) carry [])
          (boot .counterRestore input rev (true :: bs) carry []) 1 := by
        apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
      have hp := h.trans (counter_restore input rev (true :: bs) carry)
      exact hp.mono (by simp; omega)
    | true =>
      have h : Work (boot .increment input rev (true :: bs) carry [])
          (boot .increment input rev bs (false :: carry) []) 1 := by
        apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
      have hp := h.trans (ih (false :: carry))
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hp
      exact hp.mono (by simp; omega)

theorem bits_length_le (n : ℕ) : n.bits.length ≤ n := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

theorem scan_frame (word seed seen : List Bool) (L : ℕ) (hL : seen.length + word.length ≤ L) :
    Work (boot .inputTag (frame word ++ seed) seen (seen.length + 1).bits [] [])
      (boot .trimRoot seed (word.reverse ++ seen) (seen.length + word.length + 1).bits [] [false, false])
      ((word.length + 1) * (2 * L + 8)) := by
  induction word generalizing seen with
  | nil =>
    have h₁ : Work (boot .inputTag (false :: false :: seed) seen (seen.length + 1).bits [] [])
        (boot .inputEnd (false :: seed) seen (seen.length + 1).bits [] []) 1 := by
      apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
    have h₂ : Work (boot .inputEnd (false :: seed) seen (seen.length + 1).bits [] [])
        (boot .trimRoot seed seen (seen.length + 1).bits [] [false, false]) 1 := by
      apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
    simpa [frame] using (h₁.trans h₂).mono (show 1 + 1 ≤ (0 + 1) * (2 * L + 8) by omega)
  | cons b bs ih =>
    let counter := (seen.length + 1).bits
    have h₁ : Work (boot .inputTag (true :: b :: (frame bs ++ seed)) seen counter [] [])
        (boot .inputBit (b :: (frame bs ++ seed)) seen counter [] []) 1 := by
      apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
    have h₂ : Work (boot .inputBit (b :: (frame bs ++ seed)) seen counter [] [])
        (boot .increment (frame bs ++ seed) (b :: seen) counter [] []) 1 := by
      apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
    have hi := increment_path (frame bs ++ seed) (b :: seen) counter []
    have hcount := increment_bits (seen.length + 1)
    change increment counter = (seen.length + 1 + 1).bits at hcount
    simp only [List.reverse_nil, List.nil_append, hcount] at hi
    have hTail := ih (b :: seen) (by simp at hL ⊢; omega)
    simp only [List.length_cons] at hTail
    have hpath := ((h₁.trans h₂).trans hi).trans hTail
    have hw : (seen.length + 1 + bs.length + 1) = seen.length + (bs.length + 1) + 1 := by omega
    rw [hw] at hpath
    simp only [frame_cons, List.cons_append, List.reverse_cons, List.append_assoc, List.length_cons]
    apply hpath.mono
    have hc := bits_length_le (seen.length + 1)
    change counter.length ≤ seen.length + 1 at hc
    simp only [List.length_nil, Nat.add_zero, Nat.add_mul, Nat.one_mul]
    simp only [List.length_cons] at hL
    omega

end OMA.FactoringH2.Driver

namespace OMA.FactoringH2

open OMA.S_wpc_factoring_in_p (enc)

def factorWords (split : Mount.Query → ℕ) (input : List Bool) : List Bool :=
  match splitFrame input with
  | none => []
  | some (word, seed) =>
    let n := word.foldr Nat.bit 0
    let w := (frame word).length
    (visit (fun x => split (x, w, seed)) w n).flatMap enc

theorem value_bits (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih => simp [Nat.bits_append_bit n b h, ih]

theorem value_lt (word : List Bool) : word.foldr Nat.bit 0 < 2 ^ word.length := by
  induction word with
  | nil => decide
  | cons b word ih =>
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    simp only [List.foldr_cons, List.length_cons, Nat.bit_val, Nat.pow_succ]
    omega

theorem frame_width (word : List Bool) : (frame word).length = 2 * word.length + 2 := by
  induction word with
  | nil => rfl
  | cons b word ih =>
    simp only [frame_cons, List.length_cons, ih]
    omega

theorem factorWords_eq_visit (split : Mount.Query → ℕ) (n : ℕ) (seed : List Bool) :
    factorWords split (enc n ++ seed) =
      let w := (enc n).length
      (visit (fun x => split (x, w, seed)) w n).flatMap enc := by
  have he : enc n = frame n.bits := rfl
  simp only [factorWords, he, splitFrame_frame, value_bits]

theorem factorWords_spec (split : Mount.Query → ℕ) (n : ℕ) (seed : List Bool) :
    factorWords split (enc n ++ seed) =
      let w := (enc n).length
      ((Nat.rec (motive := fun _ => ℕ → List ℕ) (fun x => [x])
        (fun _ visit x =>
          let d := split (x, w, seed)
          if 2 ≤ d ∧ d < x ∧ d ∣ x then visit d ++ visit (x / d) else [x]) w) n).flatMap enc := by
  rw [factorWords_eq_visit]
  dsimp only
  rw [visit_eq_rec]

theorem factorWords_length (split : Mount.Query → ℕ) (input : List Bool) :
    (factorWords split input).length ≤ input.length * input.length := by
  unfold factorWords
  cases h : splitFrame input with
  | none => simp
  | some pair =>
    obtain ⟨word, seed⟩ := pair
    have ha := splitFrame_sound h
    have hs := Nat.size_le.mpr (value_lt word)
    have hlo : (enc (word.foldr Nat.bit 0)).length ≤ input.length := by
      rw [ha, List.length_append, enc_length, frame_width]
      omega
    exact (visit_output_bound _ _ _).trans (Nat.mul_le_mul hlo hlo)

end OMA.FactoringH2

namespace OMA.FactoringH2

open OMA.S_wpc_factoring_in_p (enc)
open Driver (Stack Label)
open Mount (atLabel embed Runs Query)

def readyTapes (w : ℕ) (seed : List Bool) (pending : List ℕ) (sent : List Bool) :
    Stack → List Bool
  | .pending => pending.flatMap enc
  | .seedRev => seed.reverse
  | .widthRev => (enc w).reverse
  | .outputRev => sent.reverse
  | _ => []

def ready (D : FactorQuotientSpec.Routine) (w : ℕ) (seed : List Bool)
    (pending : List ℕ) (sent : List Bool) :=
  embed D (atLabel .next (readyTapes w seed pending sent))

variable (D : FactorQuotientSpec.Routine) (split : Query → ℕ)
variable (charge : Polynomial ℕ) (w n K : ℕ) (seed : List Bool)

abbrev divisor (x : ℕ) := split (x, w, seed)

structure RoundSpec : Prop where
  good : ∀ x pending sent, x ≤ n →
    2 ≤ divisor split w seed x ∧ divisor split w seed x < x ∧ divisor split w seed x ∣ x →
    Runs D split charge (ready D w seed (x :: pending) sent)
      (ready D w seed
        (divisor split w seed x :: (x / divisor split w seed x) :: pending) sent) K
  bad : ∀ x pending sent, x ≤ n →
    ¬ (2 ≤ divisor split w seed x ∧ divisor split w seed x < x ∧ divisor split w seed x ∣ x) →
    Runs D split charge (ready D w seed (x :: pending) sent)
      (ready D w seed pending (sent ++ enc x)) K

def decoded (d : ℕ → ℕ) (pending : List Frame) : List Bool :=
  pending.flatMap (fun p => (visit d p.1 p.2).flatMap enc)

def remaining (d : ℕ → ℕ) (pending : List Frame) : ℕ :=
  (pending.map (fun p => work d p.1 p.2)).sum

theorem remaining_pos (d : ℕ → ℕ) (p : Frame) (ps : List Frame) :
    0 < remaining d (p :: ps) := by
  have hp : 0 < work d p.1 p.2 := by
    cases p.1 with
    | zero => simp [work]
    | succ fuel =>
      rw [work]
      split <;> omega
  simp only [remaining, List.map_cons, List.sum_cons]
  omega

theorem traverse (hround : RoundSpec D split charge w n K seed) (budget : ℕ)
    (pending : List Frame) (sent : List Bool)
    (hcost : remaining (divisor split w seed) pending ≤ budget)
    (hsize : ∀ p ∈ pending, p.2 ≤ n ∧ p.2 < 2 ^ p.1) :
    Runs D split charge (ready D w seed (pending.map Prod.snd) sent)
      (ready D w seed [] (sent ++ decoded (divisor split w seed) pending)) (budget * K) := by
  let d := divisor split w seed
  change remaining d pending ≤ budget at hcost
  change Runs D split charge _ (ready D w seed [] (sent ++ decoded d pending)) _
  induction budget generalizing pending sent with
  | zero =>
    rcases pending with _ | ⟨p, ps⟩
    · simpa [decoded] using FactorWordOracle.Run.refl (ready D w seed [] sent)
    · have := remaining_pos d p ps
      omega
  | succ budget ih =>
    rcases pending with _ | ⟨⟨f, x⟩, ps⟩
    · simpa [decoded] using (FactorWordOracle.Run.refl (ready D w seed [] sent)).mono
        (Nat.zero_le ((budget+1) * K))
    obtain ⟨hxn, hx⟩ := hsize (f, x) (List.mem_cons_self ..)
    have htail : ∀ p ∈ ps, p.2 ≤ n ∧ p.2 < 2 ^ p.1 :=
      fun p hp => hsize p (List.mem_cons_of_mem _ hp)
    by_cases hd : 2 ≤ d x ∧ d x < x ∧ d x ∣ x
    · cases f with
      | zero =>
        have hx0 : x = 0 := by simpa using hx
        omega
      | succ f =>
        let jobs := (f, d x) :: (f, x / d x) :: ps
        have hdecrease : remaining d jobs ≤ budget := by
          simp only [remaining, List.map_cons, List.sum_cons, work, if_pos hd] at hcost
          simp only [jobs, remaining, List.map_cons, List.sum_cons]
          omega
        obtain ⟨hl, hr⟩ := split_halves hd hx
        have hnew : ∀ p ∈ jobs, p.2 ≤ n ∧ p.2 < 2 ^ p.1 := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨hd.2.1.le.trans hxn, hl⟩
          · rcases List.mem_cons.mp hp with rfl | hp
            · exact ⟨(Nat.div_le_self _ _).trans hxn, hr⟩
            · exact htail p hp
        have path := (hround.good x (ps.map Prod.snd) sent hxn hd).trans
          (ih jobs sent hnew hdecrease)
        have hout : decoded d jobs = decoded d ((f + 1, x) :: ps) := by
          simp only [jobs, decoded, List.flatMap_cons, visit, if_pos hd, List.flatMap_append,
            List.append_assoc]
        rw [hout] at path
        simpa only [Nat.add_mul, Nat.one_mul, Nat.add_comm, List.map_cons] using path
    · have hvisit : visit d f x = [x] := by cases f <;> simp [visit, hd]
      have hwork : work d f x = 1 := by cases f <;> simp [work, hd]
      have hdec : remaining d ps ≤ budget := by
        simp only [remaining, List.map_cons, List.sum_cons, hwork] at hcost
        exact Nat.le_of_succ_le_succ (by simpa [remaining, Nat.add_comm] using hcost)
      have path := (hround.bad x (ps.map Prod.snd) sent hxn hd).trans
        (ih ps (sent ++ enc x) htail hdec)
      simpa only [decoded, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hvisit, List.append_assoc, Nat.add_mul, Nat.one_mul, Nat.add_comm, List.map_cons] using path

theorem traverse_root (hround : RoundSpec D split charge w n K seed)
    (hx : n < 2 ^ w) :
    Runs D split charge (ready D w seed [n] [])
      (ready D w seed [] ((visit (divisor split w seed) w n).flatMap enc))
      (2 * (enc n).length * K) := by
  have h := work_eq (divisor split w seed) w n
  have hle := Nat.mul_le_mul_left 2 (visit_card_bound (divisor split w seed) w n)
  have hcost : remaining (divisor split w seed) [(w, n)] ≤ 2 * (enc n).length := by
    simp only [remaining, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega
  have ht := traverse D split charge w n K seed hround (2 * (enc n).length) [(w, n)] [] hcost
    (by simpa using hx)
  simpa [decoded] using ht

end OMA.FactoringH2

namespace OMA.FactoringH2.Driver

open Mount (atLabel)
open OMA.S_wpc_factoring_in_p (enc)

structure Memory where
  io : List Bool := []
  pending : List Bool := []
  seed : List Bool := []
  width : List Bool := []
  temp : List Bool := []
  mirror : List Bool := []
  num : List Bool := []
  den : List Bool := []
  original : List Bool := []
  divisor : List Bool := []
  out : List Bool := []

def Memory.tapes (m : Memory) : Stack → List Bool
  | .io => m.io
  | .pending => m.pending
  | .seedRev => m.seed
  | .widthRev => m.width
  | .temp => m.temp
  | .mirror => m.mirror
  | .num => m.num
  | .den => m.den
  | .original => m.original
  | .divisor => m.divisor
  | .outputRev => m.out
  | .counter => []

def Memory.cfg (m : Memory) (l : Label) := atLabel l m.tapes

private theorem flatMap_bit (bits : List Bool) : bits.flatMap (fun b => [b]) = bits := by
  induction bits <;> simp_all

theorem parse_node (m : Memory) (word tail acc : List Bool) :
    Work (({ m with pending := frame word ++ tail, temp := acc } : Memory).cfg .next)
      (({ m with pending := tail, temp := word.reverse ++ acc } : Memory).cfg .copySeed)
      (2 * (word.length + 1)) := by
  induction word generalizing acc with
  | nil =>
    have a : Work (({m with pending := false :: false :: tail, temp := acc} : Memory).cfg .next)
        (({m with pending := false :: tail, temp := acc} : Memory).cfg .nodeEnd) 1 := by
      apply workStep <;> first | decide | rfl | (intro k; cases k <;>rfl)
    have b : Work (({m with pending := false :: tail, temp := acc} : Memory).cfg .nodeEnd)
        (({m with pending := tail, temp := acc} : Memory).cfg .copySeed) 1 := by
      apply workStep <;> first | decide | rfl | (intro k; cases k <;>rfl)
    exact a.trans b
  | cons x xs ih =>
    have a : Work (({m with pending := true :: x :: (frame xs ++ tail), temp := acc} : Memory).cfg .next)
        (({m with pending := x :: (frame xs ++ tail), temp := acc} : Memory).cfg .nodeBit) 1 := by
      apply workStep <;> first | decide | rfl | (intro k; cases k <;>rfl)
    have b : Work (({m with pending := x :: (frame xs ++ tail), temp := acc} : Memory).cfg .nodeBit)
        (({m with pending := frame xs ++ tail, temp := x :: acc} : Memory).cfg .next) 1 := by
      apply workStep <;> first | decide | rfl | (intro k; cases k <;>rfl)
    have h := (a.trans b).trans (ih (x :: acc))
    simp only [frame_cons, List.cons_append, List.reverse_cons, List.append_assoc, List.length_cons]
    apply h.mono
    omega

theorem copy_seed (m : Memory) (seed io : List Bool) :
    Work (({m with seed := seed.reverse, io := io, mirror := []} : Memory).cfg .copySeed)
      (({m with seed := seed.reverse, io := seed ++ io, mirror := []} : Memory).cfg .copyWidth)
      (2 * seed.length + 2) := by
  have a := consume₂
    (fun bits dst tmp => ({m with seed := bits, io := dst, mirror := tmp} : Memory).cfg .copySeed)
    (fun dst tmp => ({m with seed := [], io := dst, mirror := tmp} : Memory).cfg .restoreSeed)
    (fun b => [b]) (fun b => [b])
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl))
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl))
    seed.reverse io []
  simp only [List.reverse_reverse, List.length_reverse, List.append_nil, flatMap_bit] at a
  have b := consume
    (fun bits acc => ({m with seed := acc, io := seed ++ io, mirror := bits} : Memory).cfg .restoreSeed)
    (fun acc => ({m with seed := acc, io := seed ++ io, mirror := []} : Memory).cfg .copyWidth)
    (fun b => [b])
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl))
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl))
    seed []
  simp only [List.append_nil, flatMap_bit] at b
  exact (a.trans b).mono (by omega)

theorem copy_width (m : Memory) (width io : List Bool) :
    Work (({m with width := width.reverse, io := io, mirror := []} : Memory).cfg .copyWidth)
      (({m with width := width.reverse, io := width ++ io, mirror := []} : Memory).cfg .startQuery)
      (2 * width.length + 2) := by
  have a := consume₂
    (fun bits dst tmp => ({m with width := bits, io := dst, mirror := tmp} : Memory).cfg .copyWidth)
    (fun dst tmp => ({m with width := [], io := dst, mirror := tmp} : Memory).cfg .restoreWidth)
    (fun b => [b]) (fun b => [b])
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl))
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl))
    width.reverse io []
  simp only [List.reverse_reverse, List.length_reverse, List.append_nil, flatMap_bit] at a
  have b := consume
    (fun bits acc => ({m with width := acc, io := width ++ io, mirror := bits} : Memory).cfg .restoreWidth)
    (fun acc => ({m with width := acc, io := width ++ io, mirror := []} : Memory).cfg .startQuery)
    (fun b => [b])
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl))
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl))
    width []
  simp only [List.append_nil, flatMap_bit] at b
  exact (a.trans b).mono (by omega)

theorem pack_query (m : Memory) (word io : List Bool) :
    Work (({m with temp := word.reverse, io := io, num := []} : Memory).cfg .startQuery)
      (({m with temp := [], io := frame word ++ io, num := word} : Memory).cfg .ask)
      (word.length + 2) := by
  have a : Work (({m with temp := word.reverse, io := io, num := []} : Memory).cfg .startQuery)
      (({m with temp := word.reverse, io := false :: false :: io, num := []} : Memory).cfg .packQuery) 1 := by
    apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
  have b := consume₂
    (fun bits dst num => ({m with temp := bits, io := dst, num := num} : Memory).cfg .packQuery)
    (fun dst num => ({m with temp := [], io := dst, num := num} : Memory).cfg .ask)
    (fun b => [true, b]) (fun b => [b])
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl))
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl))
    word.reverse (false :: false :: io) []
  simp only [List.reverse_reverse, List.length_reverse, List.append_nil, flatMap_bit] at b
  simpa [frame, List.append_assoc, Nat.add_comm 1 (word.length + 1)] using a.trans b

theorem parse_divisor (m : Memory) (word acc : List Bool) :
    Work (({m with io := frame word, temp := acc} : Memory).cfg .resume)
      (({m with io := [], temp := word.reverse ++ acc} : Memory).cfg .restoreDivisor)
      (2 * (word.length + 1)) := by
  induction word generalizing acc with
  | nil =>
    have a : Work (({m with io := [false, false], temp := acc} : Memory).cfg .resume)
        (({m with io := [false], temp := acc} : Memory).cfg .divisorEnd) 1 := by
      apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
    have b : Work (({m with io := [false], temp := acc} : Memory).cfg .divisorEnd)
        (({m with io := [], temp := acc} : Memory).cfg .restoreDivisor) 1 := by
      apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
    exact a.trans b
  | cons x xs ih =>
    have a : Work (({m with io := true :: x :: frame xs, temp := acc} : Memory).cfg .resume)
        (({m with io := x :: frame xs, temp := acc} : Memory).cfg .divisorBit) 1 := by
      apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
    have b : Work (({m with io := x :: frame xs, temp := acc} : Memory).cfg .divisorBit)
        (({m with io := frame xs, temp := x :: acc} : Memory).cfg .resume) 1 := by
      apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
    have h := (a.trans b).trans (ih (x :: acc))
    simp only [frame_cons, List.reverse_cons, List.append_assoc, List.length_cons]
    apply h.mono
    omega

theorem restore_divisor (m : Memory) (word : List Bool) :
    Work (({m with temp := word.reverse, den := [], divisor := []} : Memory).cfg .restoreDivisor)
      (({m with temp := [], den := word, divisor := word} : Memory).cfg .copyOriginal)
      (word.length + 1) := by
  have h := consume₂
    (fun s den d => ({m with temp := s, den := den, divisor := d} : Memory).cfg .restoreDivisor)
    (fun den d => ({m with temp := [], den := den, divisor := d} : Memory).cfg .copyOriginal)
    (fun b => [b]) (fun b => [b])
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl))
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl))
    word.reverse [] []
  simpa only [List.reverse_reverse, List.length_reverse, List.append_nil,
    flatMap_bit] using h

theorem copy_original (m : Memory) (word : List Bool) :
    Work (({m with num := word, original := [], temp := []} : Memory).cfg .copyOriginal)
      (({m with num := word, original := word, temp := []} : Memory).cfg .divide)
      (2 * word.length + 2) := by
  have a := consume
    (fun src tmp => ({m with num := src, original := [], temp := tmp} : Memory).cfg .copyOriginal)
    (fun tmp => ({m with num := [], original := [], temp := tmp} : Memory).cfg .restoreOriginal)
    (fun b => [b])
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl))
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl))
    word []
  simp only [List.append_nil, flatMap_bit] at a
  have b := consume₂
    (fun tmp num old => ({m with num := num, original := old, temp := tmp} : Memory).cfg .restoreOriginal)
    (fun num old => ({m with num := num, original := old, temp := []} : Memory).cfg .divide)
    (fun b => [b]) (fun b => [b])
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl))
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl))
    word.reverse [] []
  simp only [List.reverse_reverse, List.length_reverse, List.append_nil, flatMap_bit] at b
  exact (a.trans b).mono (by omega)

theorem decide_divisor (m : Memory) (q d flag : List Bool) :
    Work (({m with num := q, divisor := d, den := flag} : Memory).cfg .afterDivide)
      (({m with num := q, divisor := d, den := flag.tail} : Memory).cfg
        (if flag = [] ∧ 2 ≤ d.length ∧ 2 ≤ q.length then .clearOriginal else .clearQuotient)) 1 := by
  cases flag with
  | cons b flag =>
    simp only [List.cons_ne_nil, false_and, if_false, List.tail_cons]
    apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
  | nil =>
    rcases d with _ | ⟨a, _ | ⟨b, d⟩⟩ <;> rcases q with _ | ⟨c, _ | ⟨e, q⟩⟩ <;>
      simp [List.length] <;>
      apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)


theorem queue_quotient (m : Memory) (word tail : List Bool) :
    Work (({m with num := word, temp := [], pending := tail} : Memory).cfg .reverseQuotient)
      (({m with num := [], temp := [], pending := frame word ++ tail} : Memory).cfg .reverseDivisor)
      (2 * word.length + 2) := by
  have a := consume
    (fun bits tmp => ({m with num := bits, temp := tmp, pending := tail} : Memory).cfg .reverseQuotient)
    (fun tmp => ({m with num := [], temp := tmp, pending := false :: false :: tail} : Memory).cfg .packQuotient)
    (fun b => [b])
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl))
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl))
    word []
  simp only [List.append_nil, flatMap_bit] at a
  have b := consume
    (fun tmp p => ({m with num := [], temp := tmp, pending := p} : Memory).cfg .packQuotient)
    (fun p => ({m with num := [], temp := [], pending := p} : Memory).cfg .reverseDivisor)
    (fun b => [true, b])
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl))
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl))
    word.reverse (false :: false :: tail)
  simp only [List.reverse_reverse, List.length_reverse] at b
  have h := (a.trans b).mono (show word.length + 1 + (word.length + 1) ≤ 2 * word.length + 2 by omega)
  simpa [frame, List.append_assoc] using h


theorem queue_divisor (m : Memory) (word tail : List Bool) :
    Work (({m with divisor := word, temp := [], pending := tail} : Memory).cfg .reverseDivisor)
      (({m with divisor := [], temp := [], pending := frame word ++ tail} : Memory).cfg .next)
      (2 * word.length + 2) := by
  have a := consume
    (fun bits tmp => ({m with divisor := bits, temp := tmp, pending := tail} : Memory).cfg .reverseDivisor)
    (fun tmp => ({m with divisor := [], temp := tmp, pending := false :: false :: tail} : Memory).cfg .packDivisor)
    (fun b => [b])
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl))
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl))
    word []
  simp only [List.append_nil, flatMap_bit] at a
  have b := consume
    (fun tmp p => ({m with divisor := [], temp := tmp, pending := p} : Memory).cfg .packDivisor)
    (fun p => ({m with divisor := [], temp := [], pending := p} : Memory).cfg .next)
    (fun b => [true, b])
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl))
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl))
    word.reverse (false :: false :: tail)
  simp only [List.reverse_reverse, List.length_reverse] at b
  have h := (a.trans b).mono (show word.length + 1 + (word.length + 1) ≤ 2 * word.length + 2 by omega)
  simpa [frame, List.append_assoc] using h

theorem clear_original (m : Memory) (word : List Bool) :
    Work (({m with original := word} : Memory).cfg .clearOriginal)
      (({m with original := []} : Memory).cfg .reverseQuotient) (word.length + 1) := by
  apply erase_path (fun bits => ({m with original := bits} : Memory).cfg .clearOriginal)
  · intros
    apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
  · apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)


theorem clear_quotient (m : Memory) (word : List Bool) :
    Work (({m with num := word} : Memory).cfg .clearQuotient)
      (({m with num := []} : Memory).cfg .clearDivisor) (word.length + 1) := by
  apply erase_path (fun bits => ({m with num := bits} : Memory).cfg .clearQuotient)
  · intros
    apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
  · apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)


theorem clear_divisor (m : Memory) (word : List Bool) :
    Work (({m with divisor := word} : Memory).cfg .clearDivisor)
      (({m with divisor := []} : Memory).cfg .clearFlag) (word.length + 1) := by
  apply erase_path (fun bits => ({m with divisor := bits} : Memory).cfg .clearDivisor)
  · intros
    apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
  · apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)


theorem clear_flag (m : Memory) (word : List Bool) :
    Work (({m with den := word} : Memory).cfg .clearFlag)
      (({m with den := []} : Memory).cfg .emit) (word.length + 1) := by
  apply erase_path (fun bits => ({m with den := bits} : Memory).cfg .clearFlag)
  · intros
    apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
  · apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)


theorem reverse_pairs (bits : List Bool) :
    bits.reverse.flatMap (fun b => [b, true]) =
      (bits.flatMap (fun b => [true, b])).reverse := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simp [List.reverse_cons, ih]

theorem emit_path (m : Memory) (word acc : List Bool) :
    Work (({m with original := word, out := acc} : Memory).cfg .emit)
      (({m with original := [], out := (frame word).reverse ++ acc} : Memory).cfg .next)
      (word.length + 1) := by
  have h := consume
    (fun bits dst => ({m with original := bits, out := dst} : Memory).cfg .emit)
    (fun dst => ({m with original := [], out := false :: false :: dst} : Memory).cfg .next)
    (fun b => [b, true])
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl))
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)) word acc
  simpa [frame, List.reverse_append, reverse_pairs] using h

end OMA.FactoringH2.Driver

namespace OMA.FactoringH2.Driver

open Mount (Query Runs embed atLabel encodeQuery)
open OMA.S_wpc_factoring_in_p (enc)

theorem Memory.io_update (m : Memory) (xs : List Bool) :
    Function.update m.tapes .io xs = ({m with io := xs} : Memory).tapes := by
  funext k
  cases k <;> rfl

theorem Memory.div_update (m : Memory) (x d : ℕ) :
    Mount.divResult x d m.tapes = ({ m with
      num := (x/d).bits
      den := if d = 0 ∨ x % d = 0 then [] else [true] } : Memory).tapes := by
  funext k
  cases k <;> rfl

theorem eval_mono (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) : p.eval x ≤ p.eval y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial k c =>
    simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left c (Nat.pow_le_pow_left h k)

def roundClock (charge divTime size : Polynomial ℕ) (L : ℕ) :=
  let M := size.eval (3 * L + 2)
  charge.eval (3 * L + 2) + divTime.eval (L + M) + 40 * (L + M + 1)

theorem round_spec (D : FactorQuotientSpec.Routine) (split : Query → ℕ)
    (charge divTime size : Polynomial ℕ) (hD : D.CorrectIn divTime)
    (hsize : ∀ q : Query, (enc (split q)).length ≤ size.eval (encodeQuery q).length)
    (L w n : ℕ) (seed : List Bool) (hw : w ≤ L)
    (hns : (enc n).length + seed.length ≤ L) :
    RoundSpec D split charge w n (roundClock charge divTime size L) seed := by
  have step (x : ℕ) (pending : List ℕ) (sent : List Bool) (hx : x ≤ n) :
      let d := split (x, w, seed)
      Runs D split charge (ready D w seed (x :: pending) sent)
        (if 2 ≤ d ∧ d < x ∧ d ∣ x then ready D w seed (d :: (x / d) :: pending) sent
          else ready D w seed pending (sent ++ enc x))
        (roundClock charge divTime size L) := by
    let d := split (x, w, seed)
    let tail := pending.flatMap enc
    let m : Memory :=
      { pending := tail
        seed := seed.reverse
        width := (enc w).reverse
        out := sent.reverse }
    let num := x.bits
    let den := d.bits
    let q := (x / d).bits
    let flag : List Bool := if d = 0 ∨ x % d = 0 then [] else [true]
    let prep := {m with temp := num.reverse}
    let received := {m with num := num}
    let beforeDiv := {received with original := num, divisor := den}
    let afterDiv := {beforeDiv with num := q, den := []}
    have a := lift_work D split charge (parse_node m num tail [])
    simp only [List.append_nil] at a
    have b := lift_work D split charge (copy_seed prep seed [])
    simp only [List.append_nil] at b
    have c := lift_work D split charge (copy_width {prep with io := seed} (enc w) seed)
    have e := lift_work D split charge (pack_query m num (enc w ++ seed))
    have ask := Mount.doOracle D split charge (x, w, seed)
      ({received with io := frame num ++ (enc w ++ seed)} : Memory).tapes
      (by change enc x ++ (enc w ++ seed) = (enc x ++ enc w) ++ seed; simp [List.append_assoc])
    rw [Memory.io_update] at ask
    have rx := lift_work D split charge (parse_divisor received den [])
    simp only [List.append_nil] at rx
    have cp := lift_work D split charge (restore_divisor received den)
    have save := lift_work D split charge (copy_original {m with den := den, divisor := den} num)
    have dv := Mount.doDivision D hD split charge x d
      ({beforeDiv with den := den} : Memory).tapes rfl rfl
    rw [Memory.div_update] at dv
    have choose := lift_work D split charge (decide_divisor beforeDiv q den flag)
    have hflag : flag.tail = [] := by dsimp [flag]; split <;> rfl
    rw [hflag] at choose
    have htest : (flag = [] ∧ 2 ≤ den.length ∧ 2 ≤ q.length) ↔
        (2 ≤ d ∧ d < x ∧ d ∣ x) := by
      rw [divisor_test]
      change (flag = [] ∧ 2 ≤ d.bits.length ∧ 2 ≤ (x/d).bits.length) ↔ _
      rw [bits_two_iff, bits_two_iff]
      by_cases h : d = 0 ∨ x % d = 0
      · simp only [flag, if_pos h, true_and]
        exact ⟨fun ⟨a,b⟩ => ⟨a,b,h.resolve_left (by omega)⟩, fun h => ⟨h.1,h.2.1⟩⟩
      · simp only [flag, if_neg h, List.cons_ne_nil, false_and, false_iff]
        exact fun h' => h (Or.inr h'.2.2)
    have henc := enc_length_mono hx
    have hnum : num.length ≤ L := by
      change x.bits.length ≤ L
      rw [Nat.size_eq_bits_len]
      rw [enc_length] at henc
      omega
    have hseed : seed.length ≤ L := by omega
    have hwidth : (enc w).length ≤ 2 * L + 2 := by
      have hs := Nat.size_le.mpr (Nat.lt_two_pow_self : w < 2 ^ w)
      rw [enc_length]
      omega
    have harg : (encodeQuery (x, w, seed)).length ≤ 3 * L + 2 := by
      simp only [encodeQuery, List.length_append]
      omega
    have hlen := (hsize (x, w, seed)).trans (eval_mono size harg)
    have hden : den.length ≤ size.eval (3*L+2) := by
      change d.bits.length ≤ _
      rw [Nat.size_eq_bits_len]
      change (enc d).length ≤ _ at hlen
      rw [enc_length] at hlen
      omega
    have hqnum : q.length ≤ num.length := by
      change (x/d).bits.length ≤ x.bits.length
      rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
      exact Nat.size_le_size (Nat.div_le_self _ _)
    have hq := hqnum.trans hnum
    have hcall := eval_mono charge harg
    have hdiv : divTime.eval (x.bits.length + d.bits.length) ≤
        divTime.eval (L + size.eval (3*L+2)) := eval_mono divTime (Nat.add_le_add hnum hden)
    have path := (((((((a.trans b).trans c).trans e).trans ask).trans rx).trans cp).trans save).trans dv
    have source_eq : ({m with pending := frame num ++ tail} : Memory).cfg .next =
        atLabel .next (readyTapes w seed (x :: pending) sent) := by
      apply congrArg (atLabel .next)
      funext k
      cases k <;> rfl
    rw [source_eq] at path
    change Runs D split charge (ready D w seed (x :: pending) sent)
      (if 2 ≤ d ∧ d < x ∧ d ∣ x then ready D w seed (d :: (x / d) :: pending) sent
        else ready D w seed pending (sent ++ enc x)) _
    by_cases hh : 2 ≤ d ∧ d < x ∧ d ∣ x
    · have htrue := htest.mpr hh
      rw [if_pos htrue] at choose
      rw [if_pos hh]
      have cl := lift_work D split charge (clear_original afterDiv num)
      have qr := lift_work D split charge (queue_quotient {m with divisor := den} q tail)
      have dr := lift_work D split charge (queue_divisor m den (frame q ++ tail))
      have r := (((path.trans choose).trans cl).trans qr).trans dr
      have end_eq : ({m with pending := frame den ++ (frame q ++ tail)} : Memory).cfg .next =
          atLabel .next (readyTapes w seed (d :: (x/d) :: pending) sent) := by
        apply congrArg (atLabel .next)
        funext k
        cases k <;> rfl
      rw [end_eq] at r
      apply r.mono
      dsimp only [roundClock]
      omega
    · have hfalse := mt htest.mp hh
      rw [if_neg hfalse] at choose
      rw [if_neg hh]
      have cq := lift_work D split charge (clear_quotient {beforeDiv with den := []} q)
      have cd := lift_work D split charge (clear_divisor {received with num := [], original := num} den)
      have cf := lift_work D split charge (clear_flag {m with original := num} [])
      have em := lift_work D split charge (emit_path m num sent.reverse)
      have r := ((((path.trans choose).trans cq).trans cd).trans cf).trans em
      have end_eq : ({m with out := (frame num).reverse ++ sent.reverse} : Memory).cfg .next =
          atLabel .next (readyTapes w seed pending (sent ++ enc x)) := by
        apply congrArg (atLabel .next)
        funext k
        cases k <;> first | rfl | simp [Memory.tapes, readyTapes, List.reverse_append, num, enc, frame]
      rw [end_eq] at r
      apply r.mono
      dsimp only [roundClock]
      simp only [List.length_nil]
      omega
  refine ⟨?_, ?_⟩
  · intro x pending sent hx h
    simpa only [divisor, if_pos h] using step x pending sent hx
  · intro x pending sent hx h
    simpa only [divisor, if_neg h] using step x pending sent hx

end OMA.FactoringH2.Driver

namespace OMA.FactoringH2.Driver

open Mount (state atLabel)
open OMA.S_wpc_factoring_in_p (enc)

theorem trim_root (seed rev counter : List Bool) :
    Work (boot .trimRoot seed rev counter [] [false, false])
      (boot .packRoot seed (rev.dropWhile (!·)) counter [] [false, false]) (rev.length + 1) := by
  induction rev with
  | nil =>
    apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
  | cons b rev ih =>
    cases b
    · have h : Work (boot .trimRoot seed (false :: rev) counter [] [false, false])
          (boot .trimRoot seed rev counter [] [false,false]) 1 := by
        apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
      simp only [List.dropWhile, Bool.not_false, List.length_cons]
      exact (h.trans ih).mono (by omega)
    · have h : Work (boot .trimRoot seed (true :: rev) counter [] [false, false])
          (boot .packRoot seed (true :: rev) counter [] [false, false]) 1 := by
        apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
      exact h.mono (by simp)

def startupTapes (io pending counter seed width : List Bool) : Stack → List Bool
  | .io => io
  | .pending => pending
  | .counter => counter
  | .seedRev => seed
  | .widthRev => width
  | _ => []

def startupState (l : Label) (io pending counter seed width : List Bool) :=
  atLabel l (startupTapes io pending counter seed width)

theorem pack_root (seed word counter : List Bool) :
    Work (boot .packRoot seed word.reverse counter [] [false, false])
      (startupState .saveSeed seed (frame word) counter [] []) (word.length + 1) := by
  have h := consume
    (fun rev dst => boot .packRoot seed rev counter [] dst)
    (fun dst => startupState .saveSeed seed dst counter [] [])
    (fun b => [true,b])
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl))
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl))
    word.reverse [false, false]
  simpa [frame] using h

theorem save_seed (seed pending counter : List Bool) :
    Work (startupState .saveSeed seed pending counter [] [])
      (startupState .startWidth [] pending counter seed.reverse []) (seed.length + 1) := by
  have h := consume
    (fun io rev => startupState .saveSeed io pending counter rev [])
    (fun rev => startupState .startWidth [] pending counter rev [])
    (fun b => [b])
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl))
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)) seed []
  simpa [List.flatMap_singleton] using h

theorem save_width (n k : ℕ) (seed : List Bool) :
    Work (startupState .startWidth [] (enc n) (k+1).bits seed.reverse [])
      (atLabel .next (readyTapes (2*k+2) seed [n] [])) ((k+1).bits.length + 2) := by
  have firstStep : Work (startupState .startWidth [] (enc n) (k+1).bits seed.reverse [])
      (startupState .saveWidth [] (enc n) (k+1).bits seed.reverse [false,true]) 1 := by
    apply workStep <;> first | decide | rfl | (intro j; cases j <;> rfl)
  have tail := consume
    (fun counter acc => startupState .saveWidth [] (enc n) counter seed.reverse acc)
    (fun acc => startupState .next [] (enc n) [] seed.reverse (false :: false :: acc))
    (fun b => [b,true])
    (by intros; apply workStep <;> first | decide | rfl | (intro j; cases j <;> rfl))
    (by intros; apply workStep <;> first | decide | rfl | (intro j; cases j <;> rfl))
    (k+1).bits [false,true]
  rw [reverse_pairs] at tail
  have hw : (2*k+2).bits = false :: (k+1).bits := by
    have he : 2*k+2 = Nat.bit false (k+1) := by simp [Nat.bit_val]; omega
    rw [he, Nat.bits_append_bit (k+1) false (by omega)]
  have hcfg :
      startupState .next [] (enc n) [] seed.reverse
        (false :: false :: (((k+1).bits.flatMap (fun b => [true,b])).reverse ++ [false,true])) =
      atLabel .next (readyTapes (2*k+2) seed [n] []) := by
    have hwenc : (enc (2*k+2)).reverse =
        false :: false :: (((k+1).bits.flatMap (fun b => [true,b])).reverse ++ [false,true]) := by
      simp [enc, hw, List.reverse_append]
    apply congrArg (atLabel .next)
    funext j
    cases j <;> simp [startupTapes, readyTapes, hwenc]
  rw [hcfg] at tail
  exact (firstStep.trans tail).mono (by omega)

theorem value_eq_fold (word : List Bool) :
    FactorDivisionBits.value word = word.foldr Nat.bit 0 := by
  induction word with
  | nil => rfl
  | cons b bits ih => simp [FactorDivisionBits.value, ih, Nat.bit_val]

theorem start_good (word seed : List Bool) (L : ℕ) (hL : (frame word ++ seed).length ≤ L) :
    Work (atLabel .start (Function.update (fun _ => []) .io (frame word ++ seed)))
      (atLabel .next (readyTapes (frame word).length seed [word.foldr Nat.bit 0] []))
      (20 * (L + 1)^2) := by
  let input := frame word ++ seed
  let n := word.foldr Nat.bit 0
  have hfirst : Work (atLabel .start (Function.update (fun _ => []) .io input))
      (boot .inputTag input [] [true] [] []) 1 := by
    apply workStep <;> first | decide | rfl | (intro j; cases j <;> rfl)
  have hlen : word.length ≤ L := by
    simp only [List.length_append, frame_width] at hL
    omega
  have hscan := scan_frame word seed [] L (by simpa using hlen)
  simp only [List.length_nil, Nat.zero_add, List.append_nil] at hscan
  have htrim := trim_root seed word.reverse (word.length+1).bits
  have hnorm : word.reverse.dropWhile (!·) = n.bits.reverse := by
    have h := congrArg List.reverse (FactorDivisionBits.trim_encode word)
    simpa [FactorDivisionBits.trim, FactorDivisionBits.encodeNat_eq_bits, value_eq_fold, n] using h
  rw [hnorm] at htrim
  have hpack := pack_root seed n.bits (word.length+1).bits
  have hseed := save_seed seed (enc n) (word.length+1).bits
  have hwidth := save_width n word.length seed
  have path := ((((hfirst.trans hscan).trans htrim).trans hpack).trans hseed).trans hwidth
  rw [← frame_width] at path
  apply path.mono
  have hn : n.bits.length ≤ word.length := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr (value_lt word)
  have hcounter := bits_length_le (word.length+1)
  simp only [List.length_reverse]
  have hseedLen : seed.length ≤ L := by simp only [List.length_append] at hL; omega
  have hscanTime := Nat.mul_le_mul_right (2*L+8) (Nat.add_le_add_right hlen 1)
  calc
    _ ≤ (L+1) * (2*L+8) + 4*L + 8 := by omega
    _ ≤ _ := by nlinarith [Nat.zero_le (L^2)]

theorem clean_bad (input rev counter : List Bool) :
    Work (boot .badInput input rev counter [] []) (state none (fun _ => []))
      (input.length + rev.length + counter.length + 3) := by
  have a : Work (boot .badInput input rev counter [] [])
      (boot .badCounter [] rev counter [] []) (input.length+1) := by
    apply erase_path (fun xs => boot .badInput xs rev counter [] [])
    · intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
    · apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
  have b : Work (boot .badCounter [] rev counter [] [])
      (boot .badTemp [] rev [] [] []) (counter.length+1) := by
    apply erase_path (fun xs => boot .badCounter [] rev xs [] [])
    · intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
    · apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
  have c : Work (boot .badTemp [] rev [] [] []) (state none (fun _ => [])) (rev.length+1) := by
    apply erase_path (fun xs => boot .badTemp [] xs [] [] [])
    · intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
    · apply workStep <;> decide
  exact ((a.trans b).trans c).mono (by omega)

theorem bad_scan (input seen : List Bool) (L : ℕ)
    (hbad : splitFrame input = none) (hL : input.length + seen.length ≤ L) :
    Work (boot .inputTag input seen (seen.length+1).bits [] [])
      (state none (fun _ => [])) ((input.length+1)*(2*L+8) + 3*L+6) := by
  induction input using splitFrame.induct generalizing seen with
  | case1 rest => simp [splitFrame] at hbad
  | case2 bit rest ih =>
    have hrest : splitFrame rest = none := by
      cases he : splitFrame rest <;> simp_all [splitFrame]
    let counter := (seen.length+1).bits
    have a : Work (boot .inputTag (true :: bit :: rest) seen counter [] [])
        (boot .inputBit (bit :: rest) seen counter [] []) 1 := by
      apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
    have b : Work (boot .inputBit (bit :: rest) seen counter [] [])
        (boot .increment rest (bit :: seen) counter [] []) 1 := by
      apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
    have hi := increment_path rest (bit :: seen) counter []
    have hc := increment_bits (seen.length+1)
    change increment counter = (seen.length+1+1).bits at hc
    simp only [List.reverse_nil, List.nil_append, hc] at hi
    have tail := ih (bit :: seen) hrest (by simp only [List.length_cons] at hL ⊢; omega)
    simp only [List.length_cons] at tail
    apply (((a.trans b).trans hi).trans tail).mono
    have hcL := bits_length_le (seen.length+1)
    change counter.length ≤ seen.length+1 at hcL
    simp only [List.length_cons, List.length_nil, Nat.add_mul, Nat.one_mul]
    simp only [List.length_cons] at hL
    omega
  | case3 input hn₁ hn₂ =>
    let counter := (seen.length+1).bits
    have hcount : counter.length ≤ seen.length+1 := bits_length_le _
    rcases input with _ | ⟨tag, _ | ⟨bit, rest⟩⟩
    · have a : Work (boot .inputTag [] seen counter [] [])
          (boot .badInput [] seen counter [] []) 1 := by
        apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
      apply (a.trans (clean_bad [] seen counter)).mono
      simp only [List.length_nil, Nat.zero_add, Nat.one_mul] at hL ⊢
      omega
    · cases tag
      · have a : Work (boot .inputTag [false] seen counter [] [])
            (boot .inputEnd [] seen counter [] []) 1 := by
          apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
        have b : Work (boot .inputEnd [] seen counter [] [])
            (boot .badInput [] seen counter [] []) 1 := by
          apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
        apply ((a.trans b).trans (clean_bad [] seen counter)).mono
        simp only [List.length_nil, List.length_cons, Nat.zero_add, Nat.add_mul, Nat.one_mul] at hL ⊢
        omega
      · have a : Work (boot .inputTag [true] seen counter [] [])
            (boot .inputBit [] seen counter [] []) 1 := by
          apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
        have b : Work (boot .inputBit [] seen counter [] [])
            (boot .badInput [] seen counter [] []) 1 := by
          apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
        apply ((a.trans b).trans (clean_bad [] seen counter)).mono
        simp only [List.length_nil, List.length_cons, Nat.zero_add, Nat.add_mul, Nat.one_mul] at hL ⊢
        omega
    · cases tag <;> cases bit
      · simp_all
      · have a : Work (boot .inputTag (false :: true :: rest) seen counter [] [])
            (boot .inputEnd (true :: rest) seen counter [] []) 1 := by
          apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
        have b : Work (boot .inputEnd (true :: rest) seen counter [] [])
            (boot .badInput rest seen counter [] []) 1 := by
          apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
        apply ((a.trans b).trans (clean_bad rest seen counter)).mono
        simp only [List.length_cons] at hL
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      · exact False.elim (hn₂ false rest rfl)
      · exact False.elim (hn₂ true rest rfl)

theorem start_bad (input : List Bool) (hbad : splitFrame input = none) :
    Work (atLabel .start (Function.update (fun _ => []) .io input))
      (state none (Function.update (fun _ => []) .io [])) (20 * (input.length+1)^2) := by
  have hfirst : Work (atLabel .start (Function.update (fun _ => []) .io input))
      (boot .inputTag input [] [true] [] []) 1 := by
    apply workStep <;> first | decide | rfl | (intro j; cases j <;> rfl)
  have tail := bad_scan input [] input.length hbad (by simp)
  have h : (fun _ : Stack => ([] : List Bool)) = Function.update (fun _ => []) .io [] := by
    funext k
    cases k <;> rfl
  rw [h] at tail
  apply (hfirst.trans tail).mono
  nlinarith

end OMA.FactoringH2.Driver

namespace OMA.FactoringH2.Driver

open Mount (state atLabel)
open OMA.S_wpc_factoring_in_p (enc)

def finalTapes (seed width out io : List Bool) : Stack → List Bool
  | .seedRev => seed
  | .widthRev => width
  | .outputRev => out
  | .io => io
  | _ => []

theorem finish_seed (seed width out : List Bool) :
    Work (atLabel .finishSeed (finalTapes seed width out []))
      (atLabel .finishWidth (finalTapes [] width out [])) (seed.length + 1) := by
  apply erase_path (fun s => atLabel .finishSeed (finalTapes s width out []))
  · intros
    apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
  · apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)

theorem finish_width (width out : List Bool) :
    Work (atLabel .finishWidth (finalTapes [] width out []))
      (atLabel .finishOutput (finalTapes [] [] out [])) (width.length + 1) := by
  apply erase_path (fun s => atLabel .finishWidth (finalTapes [] s out []))
  · intros
    apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
  · apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)

theorem finish_output (out acc : List Bool) :
    Work (atLabel .finishOutput (finalTapes [] [] out acc))
      (state none (finalTapes [] [] [] (out.reverse ++ acc))) (out.length + 1) := by
  have h := consume
    (fun bits v => atLabel .finishOutput (finalTapes [] [] bits v))
    (fun v => state none (finalTapes [] [] [] v))
    (fun b => [b])
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl))
    (by intros; apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)) out acc
  simpa [List.flatMap_singleton] using h

theorem finish_ready (w : ℕ) (seed out : List Bool) :
    Work (atLabel .next (readyTapes w seed [] out))
      (state none (Function.update (fun _ => []) .io out))
      (seed.length + (enc w).length + out.length + 4) := by
  have h₁ : Work (atLabel .next (readyTapes w seed [] out))
      (atLabel .finishSeed (finalTapes seed.reverse (enc w).reverse out.reverse [])) 1 := by
    apply workStep <;> first | decide | rfl | (intro k; cases k <;> rfl)
  have h₂ := finish_seed seed.reverse (enc w).reverse out.reverse
  have h₃ := finish_width (enc w).reverse out.reverse
  have h₄ := finish_output out.reverse []
  have h := ((h₁.trans h₂).trans h₃).trans h₄
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h
  have ht : finalTapes [] [] [] out = Function.update (fun _ => []) .io out := by
    funext k
    cases k <;> rfl
  rw [ht] at h
  exact h.mono (by omega)

end OMA.FactoringH2.Driver

namespace OMA.FactoringH2

open Turing Mount Driver
open OMA.S_wpc_factoring_in_p (enc)

noncomputable def totalClock (charge divTime size : Polynomial ℕ) : Polynomial ℕ :=
  let X := Polynomial.X
  let arg := 3 * X + 2
  let M := size.comp arg
  20 * (X + 1)^2 + (2 * X) * (charge.comp arg + divTime.comp (X+M) + 40 * (X+M+1))
    + (X^2+3*X+6)

theorem totalClock_eq (charge divTime size : Polynomial ℕ) (L : ℕ) :
    (totalClock charge divTime size).eval L =
      20 * (L+1)^2 + (2*L) * roundClock charge divTime size L + (L^2+3*L+6) := by
  simp [totalClock, roundClock, Polynomial.eval_comp]

theorem program_complete (split : Mount.Query → ℕ)
    (hs : Nonempty (TM2ComputableInPolyTime encodeQuery enc split)) :
    Nonempty (TM2ComputableInPolyTime id id (factorWords split)) := by
  obtain ⟨S⟩ := hs
  obtain ⟨c, hsize⟩ := FactorMachineBound.output_length_le S.tm
  let size : Polynomial ℕ := Polynomial.X + S.time * Polynomial.C c
  have hbound (x : Mount.Query) :
      (enc (split x)).length ≤ size.eval (encodeQuery x).length := by
    simpa [size] using hsize _ _ _ (S.outputsFun x)
  let D := FactorDivisionController.division
  let divTime := FactorDivisionTime.divisionClock
  apply FactorWordOracle.polytime_from_runs encodeQuery enc id id (machine D) split
    (factorWords split) ⟨S⟩
  intro charge
  refine ⟨totalClock charge divTime size, ?_⟩
  intro input
  rw [id, id, initial D, finalCfg D, totalClock_eq]
  let L := input.length
  cases hp : splitFrame input with
  | none =>
    have path := lift_work D split charge (start_bad input hp)
    simp only [factorWords, hp]
    exact path.mono (by omega)
  | some result =>
    obtain ⟨word, seed⟩ := result
    have hinput := splitFrame_sound hp
    let w := (frame word).length
    let n := word.foldr Nat.bit 0
    let out := factorWords split input
    have hL : w + seed.length = L := by
      dsimp [w, L]
      rw [hinput, List.length_append]
    have hword : word.length ≤ w := by dsimp [w]; rw [frame_width]; omega
    have hw : w ≤ L := by omega
    have hsizeN : n.size ≤ word.length := Nat.size_le.mpr (value_lt word)
    have hns : (enc n).length + seed.length ≤ L := by
      have hframe := frame_width word
      change w = _ at hframe
      rw [enc_length]
      omega
    have hn : n < 2 ^ w :=
      (value_lt word).trans_le (Nat.pow_le_pow_right (by decide) hword)
    have hstart := lift_work D split charge (start_good word seed L (by rw [← hinput]))
    rw [← hinput] at hstart
    have hr := round_spec D split charge divTime size FactorDivisionTime.division_correct
      hbound L w n seed hw hns
    have traverse := traverse_root D split charge w n _ seed hr hn
    have hout : out = (visit (divisor split w seed) w n).flatMap enc := by
      simp [out, factorWords, hp, w, n]
    rw [← hout] at traverse
    have finish := lift_work D split charge (finish_ready w seed out)
    have path := (hstart.trans traverse).trans finish
    have houtlen := factorWords_length split input
    change out.length ≤ L * L at houtlen
    have hwidth : (enc w).length ≤ 2 * L + 2 := by
      have h := Nat.size_le.mpr (Nat.lt_two_pow_self : w < 2 ^ w)
      rw [enc_length]
      omega
    have hfuel := Nat.mul_le_mul_right (roundClock charge divTime size L)
      (Nat.mul_le_mul_left 2 (show (enc n).length ≤ L from by omega))
    apply path.mono
    change _ ≤ 20 * (L + 1)^2 + (2*L) * roundClock charge divTime size L + (L^2 + 3*L + 6)
    nlinarith [Nat.zero_le ((L+1)^2)]

end OMA.FactoringH2

theorem OMA.solution : OMA.R_wpc_factoring_in_p_R1.H2 := by
  intro split hsplit
  exact ⟨OMA.FactoringH2.factorWords split, OMA.FactoringH2.program_complete split hsplit,
    OMA.FactoringH2.factorWords_spec split⟩
