import OMAStatements.S_mo_97578
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Undecidability of finitely generated max-plus polynomial congruences

We disprove algorithmic decidability of membership in finitely generated congruences of
multivariate polynomial algebras over the max-plus semiring `ℝ_max`:

1. Reduce the halting problem for `Nat.Partrec.Code` to termination of a single finite-state
   4-stack `TM2` machine (`Turing.PartrecToTM2.tr_eval`, `tr_supports`) and flatten compound
   statements into atomic stack steps.
2. Encode the four 4-symbol stacks in base `5` into a deterministic 5-counter machine.
3. Encode a finite-state 5-counter machine into a finitely generated congruence on
   `MvPolynomial (Fin n) MaxPlus` using idempotent addition and zero-guard variables absorbing all
   other counters, establishing soundness via a Myhill-Nerode monomial-support congruence.
-/

namespace Mo97578Proof

open OMA.S_mo_97578

/-! ### 1. Deterministic multi-step simulation -/

def stepIter {A : Type} (step : A → Option A) : ℕ → A → Option A
  | 0, a => some a
  | t + 1, a => (step a).bind (stepIter step t)

def Halts {A : Type} (step : A → Option A) (a : A) : Prop :=
  ∃ t : ℕ, stepIter step t a = none

lemma stepIter_add {A : Type} (step : A → Option A) :
    ∀ m t (a : A), stepIter step (m + t) a = (stepIter step m a).bind (stepIter step t)
  | 0, t, _ => by rw [Nat.zero_add]; rfl
  | m + 1, t, a => by
    rw [Nat.add_right_comm, stepIter, stepIter]
    cases step a with
    | none => rfl
    | some a' => exact stepIter_add step m t a'

lemma stepIter_none_mono {A : Type} (step : A → Option A) {m n : ℕ} {a : A}
    (h : stepIter step m a = none) (hmn : m ≤ n) : stepIter step n a = none := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [stepIter_add, h]; rfl

lemma halts_iff_of_sim {A B : Type} (stepA : A → Option A) (stepB : B → Option B) (enc : A → B)
    (hnone : ∀ a, stepA a = none → stepB (enc a) = none)
    (hsome : ∀ a a', stepA a = some a' → ∃ m > 0, stepIter stepB m (enc a) = some (enc a'))
    (a : A) : Halts stepA a ↔ Halts stepB (enc a) := by
  constructor
  · rintro ⟨t, ht⟩
    induction t generalizing a with
    | zero => simp [stepIter] at ht
    | succ t ih =>
      simp only [stepIter] at ht
      cases hs : stepA a with
      | none => exact ⟨1, by simp [stepIter, hnone a hs]⟩
      | some a' =>
        rw [hs] at ht; dsimp [Option.bind] at ht
        obtain ⟨m, _, hm⟩ := hsome a a' hs
        obtain ⟨T, hT⟩ := ih a' ht
        exact ⟨m + T, by rw [stepIter_add, hm]; exact hT⟩
  · rintro ⟨T, hT⟩
    induction T using Nat.strong_induction_on generalizing a with
    | h T ih =>
      cases hs : stepA a with
      | none => exact ⟨1, by simp [stepIter, hs]⟩
      | some a' =>
        obtain ⟨m, hmpos, hm⟩ := hsome a a' hs
        have hmle : m ≤ T := by
          by_contra hlt
          have := stepIter_none_mono stepB hT (Nat.le_of_lt (Nat.not_le.mp hlt))
          rw [hm] at this
          cases this
        have hrem : stepIter stepB (T - m) (enc a') = none := by
          have heq : m + (T - m) = T := Nat.add_sub_of_le hmle
          rw [← heq, stepIter_add, hm] at hT; exact hT
        obtain ⟨t, ht⟩ := ih (T - m) (Nat.sub_lt (Nat.lt_of_lt_of_le hmpos hmle) hmpos) a' hrem
        exact ⟨t + 1, by simp [stepIter, hs, ht]⟩

lemma stateTransition_eval_dom_iff_halts {A : Type} (step : A → Option A) (a : A) :
    (StateTransition.eval step a).Dom ↔ Halts step a := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨b, hb⟩
    rw [StateTransition.mem_eval] at hb
    rcases hb with ⟨hreach, hnone⟩
    induction hreach using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨1, by simp [stepIter, hnone]⟩
    | @head x y hxy _ ih =>
      obtain ⟨t, ht⟩ := ih
      have hstep : step x = some y := hxy
      exact ⟨t + 1, by simp [stepIter, hstep, ht]⟩
  · rintro ⟨t, ht⟩
    induction t generalizing a with
    | zero => simp [stepIter] at ht
    | succ t ih =>
      simp only [stepIter] at ht
      cases hs : step a with
      | none =>
        exact ⟨a, StateTransition.mem_eval.mpr ⟨Relation.ReflTransGen.refl, hs⟩⟩
      | some a' =>
        rw [hs] at ht; dsimp [Option.bind] at ht
        obtain ⟨b, hb⟩ := ih a' ht
        rw [StateTransition.mem_eval] at hb
        exact ⟨b, StateTransition.mem_eval.mpr ⟨Relation.ReflTransGen.head hs hb.1, hb.2⟩⟩

/-! ### 2. Undecidable TM2 halting instance and flattening to atomic 4-stack operations -/

section StackFlatten

open Turing Turing.PartrecToTM2

def kEquiv : K' ≃ Fin 4 where
  toFun | .main => 0 | .rev => 1 | .aux => 2 | .stack => 3
  invFun | ⟨0, _⟩ => .main | ⟨1, _⟩ => .rev | ⟨2, _⟩ => .aux | ⟨3, _⟩ => .stack
  left_inv k := by cases k <;> rfl
  right_inv i := by fin_cases i <;> rfl

def gEquiv : Γ' ≃ Fin 4 where
  toFun | .consₗ => 0 | .cons => 1 | .bit0 => 2 | .bit1 => 3
  invFun | ⟨0, _⟩ => .consₗ | ⟨1, _⟩ => .cons | ⟨2, _⟩ => .bit0 | ⟨3, _⟩ => .bit1
  left_inv g := by cases g <;> rfl
  right_inv i := by fin_cases i <;> rfl

inductive StackOp (Q : Type) where
  | halt
  | jump (next : Q)
  | push (k : Fin 4) (a : Fin 4) (next : Q)
  | pop (k : Fin 4) (onEmpty : Q) (onSym : Fin 4 → Q)

def stackStep {Q : Type} (op : Q → StackOp Q) :
    Q × (Fin 4 → List (Fin 4)) → Option (Q × (Fin 4 → List (Fin 4)))
  | (q, stk) =>
    match op q with
    | .halt => none
    | .jump q' => some (q', stk)
    | .push k a q' => some (q', Function.update stk k (a :: stk k))
    | .pop k qe qs =>
      match stk k with
      | [] => some (qe, stk)
      | a :: rest => some (qs a, Function.update stk k rest)

def stmtNodes : Stmt' → ℕ
  | .push _ _ q => 1 + stmtNodes q
  | .peek _ _ q => 1 + stmtNodes q
  | .pop _ _ q => 1 + stmtNodes q
  | .load _ q => 1 + stmtNodes q
  | .branch _ qt qf => 1 + stmtNodes qt + stmtNodes qf
  | .goto _ => 1
  | .halt => 1

lemma stmtNodes_pos (st : Stmt') : 0 < stmtNodes st := by
  cases st <;> simp [stmtNodes]

def evalNode {R : Type} (haltQ : R) (gotoQ : Λ' → Option Γ' → R)
    (mkPushBack : Fin 4 → Fin 4 → R → R) :
    ∀ (st : Stmt'), (Fin (stmtNodes st) → Option Γ' → R) →
      Fin (stmtNodes st) → Option Γ' → StackOp R
  | .halt, _, _, _ => .jump haltQ
  | .goto f, _, _, s => .jump (gotoQ (f s) s)
  | .load f q, emb, i, s =>
    if h : i.1 = 0 then
      .jump (emb ⟨1, by have := stmtNodes_pos q; simp [stmtNodes]; omega⟩ (f s))
    else
      evalNode haltQ gotoQ mkPushBack q
        (fun j => emb ⟨1 + j.1, by simp [stmtNodes]⟩)
        ⟨i.1 - 1, by have := i.2; simp [stmtNodes] at this; omega⟩ s
  | .branch f qt qf, emb, i, s =>
    if h : i.1 = 0 then
      if f s then
        .jump (emb ⟨1, by have := stmtNodes_pos qt; simp [stmtNodes]; omega⟩ s)
      else
        .jump (emb ⟨1 + stmtNodes qt, by have := stmtNodes_pos qf; simp [stmtNodes]; omega⟩ s)
    else if h2 : i.1 - 1 < stmtNodes qt then
      evalNode haltQ gotoQ mkPushBack qt
        (fun j => emb ⟨1 + j.1, by have := j.2; simp [stmtNodes]; omega⟩)
        ⟨i.1 - 1, h2⟩ s
    else
      evalNode haltQ gotoQ mkPushBack qf
        (fun j => emb ⟨1 + stmtNodes qt + j.1, by simp [stmtNodes]⟩)
        ⟨i.1 - 1 - stmtNodes qt, by have := i.2; simp [stmtNodes] at this; omega⟩ s
  | .push k f q, emb, i, s =>
    if h : i.1 = 0 then
      .push (kEquiv k) (gEquiv (f s))
        (emb ⟨1, by have := stmtNodes_pos q; simp [stmtNodes]; omega⟩ s)
    else
      evalNode haltQ gotoQ mkPushBack q
        (fun j => emb ⟨1 + j.1, by simp [stmtNodes]⟩)
        ⟨i.1 - 1, by have := i.2; simp [stmtNodes] at this; omega⟩ s
  | .pop k f q, emb, i, s =>
    if h : i.1 = 0 then
      let nxt : Option Γ' → R :=
        emb ⟨1, by have := stmtNodes_pos q; simp [stmtNodes]; omega⟩
      .pop (kEquiv k) (nxt (f s none)) (fun a => nxt (f s (some (gEquiv.symm a))))
    else
      evalNode haltQ gotoQ mkPushBack q
        (fun j => emb ⟨1 + j.1, by simp [stmtNodes]⟩)
        ⟨i.1 - 1, by have := i.2; simp [stmtNodes] at this; omega⟩ s
  | .peek k f q, emb, i, s =>
    if h : i.1 = 0 then
      let nxt : Option Γ' → R :=
        emb ⟨1, by have := stmtNodes_pos q; simp [stmtNodes]; omega⟩
      .pop (kEquiv k) (nxt (f s none))
        (fun a => mkPushBack (kEquiv k) a (nxt (f s (some (gEquiv.symm a)))))
    else
      evalNode haltQ gotoQ mkPushBack q
        (fun j => emb ⟨1 + j.1, by simp [stmtNodes]⟩)
        ⟨i.1 - 1, by have := i.2; simp [stmtNodes] at this; omega⟩ s

lemma evalNode_congr {R : Type} (op : R → StackOp R) (haltQ : R) (gotoQ : Λ' → Option Γ' → R)
    (mkPushBack : Fin 4 → Fin 4 → R → R)
    (trStk : (K' → List Γ') → (Fin 4 → List (Fin 4)))
    (htr_def : ∀ S k, trStk S k = (S (kEquiv.symm k)).map gEquiv)
    (cfgQ : Option Λ' → Option Γ' → R)
    (hcfg_none : ∀ s, cfgQ none s = haltQ)
    {Sset : Finset Λ'}
    (hcfg_mem : ∀ l ∈ Sset, ∀ s, cfgQ (some l) s = gotoQ l s) :
    ∀ (st : Stmt'), TM2.SupportsStmt Sset st →
      ∀ (emb : Fin (stmtNodes st) → Option Γ' → R),
      (∀ k a i s, op (mkPushBack k a (emb i s)) = .push k a (emb i s)) →
      (∀ i s, op (emb i s) = evalNode haltQ gotoQ mkPushBack st emb i s) →
      ∀ (s : Option Γ') (S : K' → List Γ'),
      let res := TM2.stepAux st s S
      ∃ m > 0, stepIter (stackStep op) m
        (emb ⟨0, stmtNodes_pos st⟩ s, trStk S) =
        some (cfgQ res.l res.var, trStk res.stk) := by
  have htr_push : ∀ (S : K' → List Γ') (k : K') (g : Γ'),
      Function.update (trStk S) (kEquiv k) (gEquiv g :: trStk S (kEquiv k)) =
        trStk (Function.update S k (g :: S k)) := by
    intro S k g
    ext j
    by_cases hj : j = kEquiv k
    · subst hj; simp [htr_def]
    · have hk : kEquiv.symm j ≠ k := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
      simp [Function.update_of_ne hj, htr_def, Function.update_of_ne hk]
  have htr_pop : ∀ (S : K' → List Γ') (k : K') (rest : List Γ'),
      Function.update (trStk S) (kEquiv k) (rest.map gEquiv) =
        trStk (Function.update S k rest) := by
    intro S k rest
    ext j
    by_cases hj : j = kEquiv k
    · subst hj; simp [htr_def]
    · have hk : kEquiv.symm j ≠ k := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
      simp [Function.update_of_ne hj, htr_def, Function.update_of_ne hk]
  intro st
  induction st with
  | halt =>
    intro _ emb _ hop s S
    refine ⟨1, Nat.one_pos, ?_⟩
    simp [stepIter, stackStep, hop, evalNode, TM2.stepAux, hcfg_none]
  | goto f =>
    intro hsupp emb hpb hop s S
    refine ⟨1, Nat.one_pos, ?_⟩
    have hf : f s ∈ Sset := hsupp s
    simp [stepIter, stackStep, hop, evalNode, TM2.stepAux, hcfg_mem (f s) hf]
  | load f q ih =>
    intro hsupp emb hpb hop s S
    let emb' : Fin (stmtNodes q) → Option Γ' → R :=
      fun j => emb ⟨1 + j.1, by simp [stmtNodes]⟩
    have hop' : ∀ j s', op (emb' j s') = evalNode haltQ gotoQ mkPushBack q emb' j s' := by
      intro j s'
      simpa [emb', evalNode] using hop ⟨1 + j.1, by simp [stmtNodes]⟩ s'
    obtain ⟨m, hm, hrun⟩ := ih hsupp emb' (fun k a j s' => hpb k a _ s') hop' (f s) S
    refine ⟨m + 1, Nat.succ_pos m, ?_⟩
    simp only [stepIter, stackStep, hop, evalNode, ↓reduceDIte, TM2.stepAux]
    exact hrun
  | branch f qt qf iht ihf =>
    intro hsupp emb hpb hop s S
    simp only [TM2.SupportsStmt] at hsupp
    cases hfs : f s with
    | false =>
      let emb' : Fin (stmtNodes qf) → Option Γ' → R :=
        fun j => emb ⟨1 + stmtNodes qt + j.1, by simp [stmtNodes]⟩
      have hop' : ∀ j s', op (emb' j s') = evalNode haltQ gotoQ mkPushBack qf emb' j s' := by
        intro j s'
        have h1 : ¬ (1 + stmtNodes qt + j.1 = 0) := by omega
        have h2 : ¬ ((1 + stmtNodes qt + j.1) - 1 < stmtNodes qt) := by omega
        have h3 : (1 + stmtNodes qt + j.1) - 1 - stmtNodes qt = j.1 := by omega
        simpa [emb', evalNode, h1, h2, h3] using
          hop ⟨1 + stmtNodes qt + j.1, by simp [stmtNodes]⟩ s'
      obtain ⟨m, _, hrun⟩ := ihf hsupp.2 emb' (fun k a j s' => hpb k a _ s') hop' s S
      refine ⟨m + 1, Nat.succ_pos m, ?_⟩
      simp only [stepIter, stackStep, hop, evalNode, ↓reduceDIte, hfs, Bool.false_eq_true,
        ↓reduceIte, TM2.stepAux, cond_false]
      simpa [emb'] using hrun
    | true =>
      let emb' : Fin (stmtNodes qt) → Option Γ' → R :=
        fun j => emb ⟨1 + j.1, by have := j.2; simp [stmtNodes]; omega⟩
      have hop' : ∀ j s', op (emb' j s') = evalNode haltQ gotoQ mkPushBack qt emb' j s' := by
        intro j s'
        have h1 : ¬ (1 + j.1 = 0) := by omega
        have h2 : (1 + j.1) - 1 < stmtNodes qt := by simp
        simpa [emb', evalNode, h1, h2] using
          hop ⟨1 + j.1, by have := j.2; simp [stmtNodes]; omega⟩ s'
      obtain ⟨m, _, hrun⟩ := iht hsupp.1 emb' (fun k a j s' => hpb k a _ s') hop' s S
      refine ⟨m + 1, Nat.succ_pos m, ?_⟩
      simp only [stepIter, stackStep, hop, evalNode, ↓reduceDIte, hfs, ↓reduceIte,
        TM2.stepAux, cond_true]
      exact hrun
  | push k f q ih =>
    intro hsupp emb hpb hop s S
    let emb' : Fin (stmtNodes q) → Option Γ' → R :=
      fun j => emb ⟨1 + j.1, by simp [stmtNodes]⟩
    have hop' : ∀ j s', op (emb' j s') = evalNode haltQ gotoQ mkPushBack q emb' j s' := by
      intro j s'
      simpa [emb', evalNode] using hop ⟨1 + j.1, by simp [stmtNodes]⟩ s'
    obtain ⟨m, _, hrun⟩ := ih hsupp emb' (fun k a j s' => hpb k a _ s') hop' s (Function.update S k (f s :: S k))
    refine ⟨m + 1, Nat.succ_pos m, ?_⟩
    simp only [stepIter, stackStep, hop, evalNode, ↓reduceDIte, TM2.stepAux,
      htr_push]
    exact hrun
  | pop k f q ih =>
    intro hsupp emb hpb hop s S
    let emb' : Fin (stmtNodes q) → Option Γ' → R :=
      fun j => emb ⟨1 + j.1, by simp [stmtNodes]⟩
    have hop' : ∀ j s', op (emb' j s') = evalNode haltQ gotoQ mkPushBack q emb' j s' := by
      intro j s'
      simpa [emb', evalNode] using hop ⟨1 + j.1, by simp [stmtNodes]⟩ s'
    have hstk : trStk S (kEquiv k) = (S k).map gEquiv := by simp [htr_def]
    cases hsk : S k with
    | nil =>
      have hupd : Function.update S k [] = S := by
        ext j; by_cases h : j = k
        · subst h; simp [hsk]
        · simp [Function.update_of_ne h]
      obtain ⟨m, _, hrun⟩ := ih hsupp emb' (fun k a j s' => hpb k a _ s') hop' (f s none) S
      refine ⟨m + 1, Nat.succ_pos m, ?_⟩
      simp only [stepIter, stackStep, hop, evalNode, ↓reduceDIte, hstk, hsk, List.map_nil,
        TM2.stepAux, List.head?_nil, List.tail_nil, hupd]
      exact hrun
    | cons g rest =>
      obtain ⟨m, _, hrun⟩ := ih hsupp emb' (fun k a j s' => hpb k a _ s') hop' (f s (some g)) (Function.update S k rest)
      refine ⟨m + 1, Nat.succ_pos m, ?_⟩
      simp only [stepIter, stackStep, hop, evalNode, ↓reduceDIte, hstk, hsk, List.map_cons,
        Equiv.symm_apply_apply, TM2.stepAux, List.head?_cons, List.tail_cons,
        htr_pop]
      exact hrun
  | peek k f q ih =>
    intro hsupp emb hpb hop s S
    let emb' : Fin (stmtNodes q) → Option Γ' → R :=
      fun j => emb ⟨1 + j.1, by simp [stmtNodes]⟩
    have hop' : ∀ j s', op (emb' j s') = evalNode haltQ gotoQ mkPushBack q emb' j s' := by
      intro j s'
      simpa [emb', evalNode] using hop ⟨1 + j.1, by simp [stmtNodes]⟩ s'
    have hstk : trStk S (kEquiv k) = (S k).map gEquiv := by simp [htr_def]
    cases hsk : S k with
    | nil =>
      obtain ⟨m, _, hrun⟩ := ih hsupp emb' (fun k a j s' => hpb k a _ s') hop' (f s none) S
      refine ⟨m + 1, Nat.succ_pos m, ?_⟩
      simp only [stepIter, stackStep, hop, evalNode, ↓reduceDIte, hstk, hsk, List.map_nil,
        TM2.stepAux, List.head?_nil]
      exact hrun
    | cons g rest =>
      obtain ⟨m, _, hrun⟩ := ih hsupp emb' (fun k a j s' => hpb k a _ s') hop' (f s (some g)) S
      have hrestore :
          Function.update (Function.update (trStk S) (kEquiv k) (rest.map gEquiv)) (kEquiv k)
            (gEquiv g :: Function.update (trStk S) (kEquiv k) (rest.map gEquiv) (kEquiv k)) =
          trStk S := by
        simp only [Function.update_self, Function.update_idem]
        ext j
        by_cases hj : j = kEquiv k
        · subst hj; simp [hstk, hsk]
        · simp [Function.update_of_ne hj]
      refine ⟨m + 2, by omega, ?_⟩
      simp only [stepIter, stackStep, hop, evalNode, ↓reduceDIte, hstk, hsk, List.map_cons,
        Equiv.symm_apply_apply, Option.bind, hpb, hrestore, TM2.stepAux,
        List.head?_cons]
      exact hrun

def encodeStack : List (Fin 4) → ℕ
  | [] => 0
  | a :: rest => (a.1 + 1) + 5 * encodeStack rest

def encInput : ℕ → ℕ
  | 0 => 2
  | n + 1 =>
    let m := n + 1
    if m = 1 then 14
    else (if m % 2 = 1 then 4 else 3) + 5 * encInput (m / 2)

lemma encodeStack_trPosNum : ∀ p : PosNum,
    encodeStack ((trPosNum p ++ [Γ'.cons]).map gEquiv) = encInput (p : ℕ)
  | .one => by simp [trPosNum, encodeStack, gEquiv]; rw [show (1 : ℕ) = 0 + 1 from rfl, encInput]; simp
  | .bit0 p => by
    have hp : 0 < (p : ℕ) := PosNum.cast_pos p
    have hval : ((PosNum.bit0 p : PosNum) : ℕ) = 2 * (p : ℕ) := by
      simp [two_mul]
    obtain ⟨k, hk⟩ : ∃ k, 2 * (p : ℕ) = k + 1 := ⟨2 * (p : ℕ) - 1, by omega⟩
    have hk0 : k ≠ 0 := by omega
    have hmod : (k + 1) % 2 = 0 := by omega
    have hdiv : (k + 1) / 2 = (p : ℕ) := by omega
    change 3 + 5 * encodeStack ((trPosNum p ++ [Γ'.cons]).map gEquiv) = encInput (PosNum.bit0 p)
    rw [encodeStack_trPosNum p, hval, hk, encInput]
    simp [hk0, hmod, hdiv]
  | .bit1 p => by
    have hp : 0 < (p : ℕ) := PosNum.cast_pos p
    have hval : ((PosNum.bit1 p : PosNum) : ℕ) = 2 * (p : ℕ) + 1 := by
      simp [two_mul]
    obtain ⟨k, hk⟩ : ∃ k, 2 * (p : ℕ) + 1 = k + 1 := ⟨2 * (p : ℕ), rfl⟩
    have hk0 : k ≠ 0 := by omega
    have hmod : (k + 1) % 2 = 1 := by omega
    have hdiv : (k + 1) / 2 = (p : ℕ) := by omega
    change 4 + 5 * encodeStack ((trPosNum p ++ [Γ'.cons]).map gEquiv) = encInput (PosNum.bit1 p)
    rw [encodeStack_trPosNum p, hval, hk, encInput]
    simp [hk0, hmod, hdiv]

lemma encodeStack_trList_singleton (n : ℕ) :
    encodeStack ((trList [n]).map gEquiv) = encInput n := by
  simp only [trList, trNat]
  cases hn : (n : Num) with
  | zero =>
    have : n = 0 := by simpa using congrArg (fun x : Num => (x : ℕ)) hn
    subst this
    simp [trNum, encodeStack, gEquiv, encInput]
  | pos p =>
    have : (p : ℕ) = n := by
      have := congrArg (fun x : Num => (x : ℕ)) hn
      simpa using this.symm
    rw [← this]
    exact encodeStack_trPosNum p

lemma encInput_computable : Computable encInput := by
  have stepPrim : Primrec (fun l : List ℕ =>
      some (if l.length = 0 then 2
        else if l.length = 1 then 14
        else (if l.length % 2 = 1 then 4 else 3) + 5 * (l[l.length / 2]?).getD 0)) := by
    have hlen : Primrec (fun l : List ℕ => l.length) := Primrec.list_length
    have hrec_val : Primrec (fun l : List ℕ => (l[l.length / 2]?).getD 0) :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp Primrec.id (Primrec.nat_div.comp hlen (Primrec.const 2)))
        (Primrec.const 0)
    have hbranch : Primrec (fun l : List ℕ =>
        (if l.length % 2 = 1 then 4 else 3) + 5 * (l[l.length / 2]?).getD 0) :=
      Primrec.nat_add.comp
        (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hlen (Primrec.const 2))
          (Primrec.const 1)) (Primrec.const 4) (Primrec.const 3))
        (Primrec.nat_mul.comp (Primrec.const 5) hrec_val)
    have hbody : Primrec (fun l : List ℕ =>
        if l.length = 0 then 2 else if l.length = 1 then 14
        else (if l.length % 2 = 1 then 4 else 3) + 5 * (l[l.length / 2]?).getD 0) :=
      Primrec.ite (Primrec.eq.comp hlen (Primrec.const 0)) (Primrec.const 2)
        (Primrec.ite (Primrec.eq.comp hlen (Primrec.const 1)) (Primrec.const 14) hbranch)
    exact Primrec.option_some.comp hbody
  have hg2 : Primrec₂ (fun (_ : Unit) (l : List ℕ) =>
      some (if l.length = 0 then 2
        else if l.length = 1 then 14
        else (if l.length % 2 = 1 then 4 else 3) + 5 * (l[l.length / 2]?).getD 0)) :=
    stepPrim.comp Primrec.snd
  have hprim2 : Primrec₂ (fun (_ : Unit) (n : ℕ) => encInput n) := by
    refine Primrec.nat_strong_rec (fun (_ : Unit) n => encInput n) hg2 fun _ n => ?_
    cases n with
    | zero => simp [encInput]
    | succ k =>
      by_cases hk : k = 0
      · subst hk; simp [encInput]
      · have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
        simp [encInput, hk, hlt]
  exact (hprim2.comp (Primrec.const ()) Primrec.id).to_comp

lemma supportsStmt_stepAux {Sset : Finset Λ'} :
    ∀ (st : Stmt'), TM2.SupportsStmt Sset st → ∀ s S l',
      (TM2.stepAux st s S).l = some l' → l' ∈ Sset
  | .halt, _, _, _, _, h => by simp [TM2.stepAux] at h
  | .goto f, hs, s, _, _, h => by simp [TM2.stepAux] at h; rw [← h]; exact hs s
  | .load f q, hs, s, S, l', h => supportsStmt_stepAux q hs (f s) S l' h
  | .push _ _ q, hs, s, S, l', h => supportsStmt_stepAux q hs s _ l' h
  | .peek _ _ q, hs, s, S, l', h => supportsStmt_stepAux q hs _ S l' h
  | .pop _ _ q, hs, s, S, l', h => supportsStmt_stepAux q hs _ _ l' h
  | .branch f qt qf, hs, s, S, l', h => by
    cases hfs : f s <;> simp [TM2.stepAux, hfs] at h
    · exact supportsStmt_stepAux qf hs.2 s S l' h
    · exact supportsStmt_stepAux qt hs.1 s S l' h

lemma exists_undecidable_stack_machine :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (op : Q → StackOp Q) (q₀ : Q),
      ∀ c : Nat.Partrec.Code,
        (c.eval 0).Dom ↔
          Halts (stackStep op)
            (q₀, fun k => if k = 0 then (trList [Encodable.encode c]).map gEquiv else []) := by
  classical
  let f : List.Vector ℕ 1 →. ℕ := fun v =>
    (Part.ofOption (Encodable.decode (α := Nat.Partrec.Code) v.head)).bind fun c => c.eval 0
  have hf_part : Partrec f :=
    Partrec.bind
      (Computable.ofOption (Computable.decode.comp Primrec.vector_head.to_comp))
      (Nat.Partrec.Code.eval_part.comp Computable.snd (Computable.const 0))
  obtain ⟨c₀, hc₀⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.of_part hf_part)
  let Sset : Finset Λ' := codeSupp c₀ Cont'.halt
  have hsupp : @TM2.Supports _ _ _ _ ⟨trNormal c₀ Cont'.halt⟩ tr Sset :=
    tr_supports c₀ Cont'.halt
  let Base : Type := Σ l : {x // x ∈ Sset}, Fin (stmtNodes (tr l.1)) × Option Γ'
  let Q : Type := Unit ⊕ Base ⊕ (Fin 4 × Fin 4 × Base)
  let haltQ : Q := Sum.inl ()
  let q₀_mem : trNormal c₀ Cont'.halt ∈ Sset := hsupp.1
  let gotoQ : Λ' → Option Γ' → Q := fun l s =>
    if hl : l ∈ Sset then
      Sum.inr (Sum.inl ⟨⟨l, hl⟩, ⟨0, stmtNodes_pos (tr l)⟩, s⟩)
    else haltQ
  let mkPB : Fin 4 → Fin 4 → Q → Q := fun k a r =>
    match r with
    | Sum.inr (Sum.inl b) => Sum.inr (Sum.inr (k, a, b))
    | _ => haltQ
  let embOf (l : {x // x ∈ Sset}) : Fin (stmtNodes (tr l.1)) → Option Γ' → Q :=
    fun i s => Sum.inr (Sum.inl ⟨l, i, s⟩)
  let op : Q → StackOp Q
    | Sum.inl () => .halt
    | Sum.inr (Sum.inl ⟨l, i, s⟩) => evalNode haltQ gotoQ mkPB (tr l.1) (embOf l) i s
    | Sum.inr (Sum.inr (k, a, b)) => .push k a (Sum.inr (Sum.inl b))
  refine ⟨Q, inferInstance, inferInstance, op,
    gotoQ (trNormal c₀ Cont'.halt) none, ?_⟩
  intro c
  let n := Encodable.encode c
  have hdom : (c.eval 0).Dom ↔
      (StateTransition.eval (TM2.step tr) (init c₀ [n])).Dom := by
    have h1 : (c₀.eval [n]).Dom ↔ (f ⟨[n], rfl⟩).Dom := by
      have := congrArg Part.Dom (hc₀ ⟨[n], rfl⟩)
      simpa using this
    have h2 : (StateTransition.eval (TM2.step tr) (init c₀ [n])).Dom ↔ (c₀.eval [n]).Dom := by
      have := congrArg Part.Dom (tr_eval c₀ [n])
      simpa using this
    have h3 : (f ⟨[n], rfl⟩).Dom ↔ (c.eval 0).Dom := by
      have hhead : List.Vector.head (⟨[n], rfl⟩ : List.Vector ℕ 1) = n := rfl
      rw [show f ⟨[n], rfl⟩ = c.eval 0 by simp [f, hhead, n]]
    exact (h2.trans (h1.trans h3)).symm
  rw [hdom, stateTransition_eval_dom_iff_halts (TM2.step tr) (init c₀ [n])]
  let GoodCfg : Type := { cfg : Cfg' // ∀ l, cfg.l = some l → l ∈ Sset }
  let stepG : GoodCfg → Option GoodCfg := fun ⟨cfg, hcfg⟩ =>
    match hl : cfg.l with
    | none => none
    | some l =>
      have hlS : l ∈ Sset := hcfg l hl
      let cfg' := TM2.stepAux (tr l) cfg.var cfg.stk
      have hcfg' : ∀ l', cfg'.l = some l' → l' ∈ Sset :=
        supportsStmt_stepAux (tr l) (hsupp.2 l hlS) cfg.var cfg.stk
      some ⟨cfg', hcfg'⟩
  let initG : GoodCfg := ⟨init c₀ [n], by
    intro l hl; simp [init] at hl; rwa [← hl]⟩
  have hG : Halts (TM2.step tr) (init c₀ [n]) ↔ Halts stepG initG := by
    symm
    refine halts_iff_of_sim stepG (TM2.step tr) Subtype.val ?_ ?_ initG
    · rintro ⟨⟨l, v, S⟩, h⟩ hn
      cases l <;> simp [stepG, TM2.step] at hn ⊢
    · rintro ⟨⟨l, v, S⟩, h⟩ ⟨cfg', h'⟩ hs
      cases l with
      | none => simp [stepG] at hs
      | some l =>
        have hceq : TM2.stepAux (tr l) v S = cfg' :=
          congrArg Subtype.val (Option.some.inj hs)
        exact ⟨1, Nat.one_pos, by simp [stepIter, TM2.step, hceq]⟩
  rw [hG]
  let trStk : (K' → List Γ') → (Fin 4 → List (Fin 4)) :=
    fun S k => (S (kEquiv.symm k)).map gEquiv
  let cfgQ : Option Λ' → Option Γ' → Q
    | none, _ => haltQ
    | some l, s => gotoQ l s
  let encG : GoodCfg → Q × (Fin 4 → List (Fin 4)) :=
    fun ⟨cfg, _⟩ => (cfgQ cfg.l cfg.var, trStk cfg.stk)
  have hsim : Halts stepG initG ↔ Halts (stackStep op) (encG initG) := by
    refine halts_iff_of_sim stepG (stackStep op) encG ?_ ?_ initG
    · rintro ⟨⟨l, v, S⟩, _⟩ hn
      cases l <;> simp [stepG] at hn
      rfl
    · rintro ⟨⟨l, v, S⟩, h⟩ ⟨cfg', h'⟩ hs
      cases l with
      | none => simp [stepG] at hs
      | some l =>
        have hlS : l ∈ Sset := h l rfl
        have hceq : TM2.stepAux (tr l) v S = cfg' :=
          congrArg Subtype.val (Option.some.inj hs)
        subst hceq
        have hstart : encG ⟨⟨some l, v, S⟩, h⟩ =
            (embOf ⟨l, hlS⟩ ⟨0, stmtNodes_pos (tr l)⟩ v, trStk S) := by
          simp [encG, cfgQ, gotoQ, hlS, embOf]
        rw [hstart]
        -- Note mkPB only fires on `embOf ⟨l, hlS⟩ i s`, which is `Sum.inr (Sum.inl _)`!
        exact evalNode_congr op haltQ gotoQ mkPB trStk (fun _ _ => rfl) cfgQ
          (fun _ => rfl) (fun _ _ _ => rfl) (tr l) (hsupp.2 l hlS)
          (embOf ⟨l, hlS⟩) (fun _ _ _ _ => rfl) (fun _ _ => rfl) v S
  rw [hsim]
  have hinit : encG initG =
      (gotoQ (trNormal c₀ Cont'.halt) none,
        fun k => if k = 0 then (trList [n]).map gEquiv else []) := by
    refine Prod.ext rfl ?_
    ext k
    fin_cases k <;> rfl
  rw [hinit]

end StackFlatten

/-! ### 3. Compiling atomic 4-stack machines to 5-counter machines -/

section CounterCompile

inductive CntState (Q : Type) where
  | main (q : Q)
  | pushMul (k : Fin 4) (a : Fin 4) (next : Q)
  | pushBack (k : Fin 4) (a : Fin 4) (next : Q)
  | popDiv (k : Fin 4) (onEmpty : Q) (onSym : Fin 4 → Q)
  | popEmpty (onEmpty : Q)
  | popBack (k : Fin 4) (next : Q)
  deriving DecidableEq

instance instFintypeCntState (Q : Type) [Fintype Q] [DecidableEq Q] : Fintype (CntState Q) :=
  Fintype.ofEquiv
    (Q ⊕ (Fin 4 × Fin 4 × Q) ⊕ (Fin 4 × Fin 4 × Q) ⊕ (Fin 4 × Q × (Fin 4 → Q)) ⊕
      Q ⊕ (Fin 4 × Q))
    { toFun
        | .inl q => .main q
        | .inr (.inl (k, a, q)) => .pushMul k a q
        | .inr (.inr (.inl (k, a, q))) => .pushBack k a q
        | .inr (.inr (.inr (.inl (k, qe, qs)))) => .popDiv k qe qs
        | .inr (.inr (.inr (.inr (.inl qe)))) => .popEmpty qe
        | .inr (.inr (.inr (.inr (.inr (k, q))))) => .popBack k q
      invFun
        | .main q => .inl q
        | .pushMul k a q => .inr (.inl (k, a, q))
        | .pushBack k a q => .inr (.inr (.inl (k, a, q)))
        | .popDiv k qe qs => .inr (.inr (.inr (.inl (k, qe, qs))))
        | .popEmpty qe => .inr (.inr (.inr (.inr (.inl qe))))
        | .popBack k q => .inr (.inr (.inr (.inr (.inr (k, q)))))
      left_inv x := by rcases x with q | ⟨k, a, q⟩ | ⟨k, a, q⟩ | ⟨k, qe, qs⟩ | qe | ⟨k, q⟩ <;> rfl
      right_inv x := by cases x <;> rfl }

def cIdx (k : Fin 4) : Fin 5 := ⟨k.1, by omega⟩
def tmpIdx : Fin 5 := 4

lemma cIdx_ne_tmp (k : Fin 4) : cIdx k ≠ tmpIdx := by
  intro h; have := congrArg Fin.val h; simp [cIdx, tmpIdx] at this; omega

def addReg (v : Fin 5 → ℕ) (r : Fin 5) (d : ℕ) : Fin 5 → ℕ :=
  Function.update v r (v r + d)

def subReg (v : Fin 5 → ℕ) (r : Fin 5) (d : ℕ) : Fin 5 → ℕ :=
  Function.update v r (v r - d)

def cntStep {Q : Type} (op : Q → StackOp Q) :
    CntState Q × (Fin 5 → ℕ) → Option (CntState Q × (Fin 5 → ℕ))
  | (.main q, v) =>
    match op q with
    | .halt => none
    | .jump q' => some (.main q', v)
    | .push k a q' => some (.pushMul k a q', v)
    | .pop k qe qs => some (.popDiv k qe qs, v)
  | (.pushMul k a q', v) =>
    if v (cIdx k) = 0 then some (.pushBack k a q', v)
    else some (.pushMul k a q', addReg (subReg v (cIdx k) 1) tmpIdx 5)
  | (.pushBack k a q', v) =>
    if v tmpIdx = 0 then some (.main q', addReg v (cIdx k) (a.1 + 1))
    else some (.pushBack k a q', addReg (subReg v tmpIdx 1) (cIdx k) 1)
  | (.popDiv k qe qs, v) =>
    if v (cIdx k) = 0 then some (.popEmpty qe, v)
    else if v (cIdx k) = 1 then some (.popBack k (qs 0), subReg v (cIdx k) 1)
    else if v (cIdx k) = 2 then some (.popBack k (qs 1), subReg v (cIdx k) 2)
    else if v (cIdx k) = 3 then some (.popBack k (qs 2), subReg v (cIdx k) 3)
    else if v (cIdx k) = 4 then some (.popBack k (qs 3), subReg v (cIdx k) 4)
    else some (.popDiv k qe qs, addReg (subReg v (cIdx k) 5) tmpIdx 1)
  | (.popEmpty qe, v) =>
    if v tmpIdx = 0 then some (.main qe, v) else some (.popEmpty qe, v)
  | (.popBack k q', v) =>
    if v tmpIdx = 0 then some (.main q', v)
    else some (.popBack k q', addReg (subReg v tmpIdx 1) (cIdx k) 1)

structure CntRule (P : Type) where
  src : P
  subK : Fin 5
  subAmt : ℕ
  dst : P
  addK : Fin 5
  addAmt : ℕ
  guard : Option (Fin 5)

def rulesFor {Q : Type} (op : Q → StackOp Q) : CntState Q → List (CntRule (CntState Q))
  | .main q =>
    match op q with
    | .halt => []
    | .jump q' => [⟨.main q, 0, 0, .main q', 0, 0, none⟩]
    | .push k a q' => [⟨.main q, 0, 0, .pushMul k a q', 0, 0, none⟩]
    | .pop k qe qs => [⟨.main q, 0, 0, .popDiv k qe qs, 0, 0, none⟩]
  | .pushMul k a q' =>
    [ ⟨.pushMul k a q', 0, 0, .pushBack k a q', 0, 0, some (cIdx k)⟩,
      ⟨.pushMul k a q', cIdx k, 1, .pushMul k a q', tmpIdx, 5, none⟩ ]
  | .pushBack k a q' =>
    [ ⟨.pushBack k a q', 0, 0, .main q', cIdx k, a.1 + 1, some tmpIdx⟩,
      ⟨.pushBack k a q', tmpIdx, 1, .pushBack k a q', cIdx k, 1, none⟩ ]
  | .popDiv k qe qs =>
    [ ⟨.popDiv k qe qs, 0, 0, .popEmpty qe, 0, 0, some (cIdx k)⟩,
      ⟨.popDiv k qe qs, cIdx k, 1, .popBack k (qs 0), 0, 0, some (cIdx k)⟩,
      ⟨.popDiv k qe qs, cIdx k, 2, .popBack k (qs 1), 0, 0, some (cIdx k)⟩,
      ⟨.popDiv k qe qs, cIdx k, 3, .popBack k (qs 2), 0, 0, some (cIdx k)⟩,
      ⟨.popDiv k qe qs, cIdx k, 4, .popBack k (qs 3), 0, 0, some (cIdx k)⟩,
      ⟨.popDiv k qe qs, cIdx k, 5, .popDiv k qe qs, tmpIdx, 1, none⟩ ]
  | .popEmpty qe =>
    [ ⟨.popEmpty qe, 0, 0, .main qe, 0, 0, some tmpIdx⟩ ]
  | .popBack k q' =>
    [ ⟨.popBack k q', 0, 0, .main q', 0, 0, some tmpIdx⟩,
      ⟨.popBack k q', tmpIdx, 1, .popBack k q', cIdx k, 1, none⟩ ]

def isHaltState {Q : Type} (op : Q → StackOp Q) : CntState Q → Bool
  | .main q => match op q with | .halt => true | _ => false
  | _ => false

def RuleSound {P : Type} (step : P × (Fin 5 → ℕ) → Option (P × (Fin 5 → ℕ)))
    (r : CntRule P) : Prop :=
  ∀ v' : Fin 5 → ℕ, r.addAmt ≤ v' r.addK →
    (∀ g, r.guard = some g → subReg v' r.addK r.addAmt g = 0) →
    step (r.src, addReg (subReg v' r.addK r.addAmt) r.subK r.subAmt) = some (r.dst, v')

lemma addReg_zero (v : Fin 5 → ℕ) (r : Fin 5) : addReg v r 0 = v := by
  ext i; by_cases h : i = r <;> simp [addReg, h]

lemma subReg_zero (v : Fin 5 → ℕ) (r : Fin 5) : subReg v r 0 = v := by
  ext i; by_cases h : i = r <;> simp [subReg, h]

lemma addReg_subReg_cancel (v : Fin 5 → ℕ) (r : Fin 5) (d : ℕ) (h : d ≤ v r) :
    addReg (subReg v r d) r d = v := by
  ext i; by_cases hi : i = r
  · subst hi; simp [addReg, subReg]; omega
  · simp [addReg, subReg, hi]

lemma subReg_addReg_cancel (v : Fin 5 → ℕ) (r : Fin 5) (d : ℕ) :
    subReg (addReg v r d) r d = v := by
  ext i; by_cases hi : i = r
  · subst hi; simp [addReg, subReg]
  · simp [addReg, subReg, hi]

lemma swap_reg_cancel (v' : Fin 5 → ℕ) (r₁ r₂ : Fin 5) (d₁ d₂ : ℕ)
    (hd₂ : d₂ ≤ v' r₂) :
    addReg (subReg (addReg (subReg v' r₂ d₂) r₁ d₁) r₁ d₁) r₂ d₂ = v' := by
  rw [subReg_addReg_cancel, addReg_subReg_cancel v' r₂ d₂ hd₂]

lemma rulesFor_sound {Q : Type} (op : Q → StackOp Q) (p : CntState Q)
    (r : CntRule (CntState Q)) (hr : r ∈ rulesFor op p) :
    RuleSound (cntStep op) r := by
  cases p with
  | main q =>
    cases hq : op q <;> simp [rulesFor, hq] at hr <;> subst hr <;>
      intro v' _ _ <;> dsimp only <;> simp [addReg_zero, subReg_zero, cntStep, hq]
  | pushMul k a q' =>
    simp only [rulesFor, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · intro v' _ hg
      have h0 : v' (cIdx k) = 0 := by simpa [subReg_zero] using hg (cIdx k) rfl
      simp [subReg_zero, addReg_zero, cntStep, h0]
    · intro v' hv' _
      have hpos : addReg (subReg v' tmpIdx 5) (cIdx k) 1 (cIdx k) ≠ 0 := by simp [addReg]
      simp [cntStep, hpos, swap_reg_cancel v' (cIdx k) tmpIdx 1 5 hv']
  | pushBack k a q' =>
    simp only [rulesFor, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · intro v' hv' hg
      have h0 : subReg v' (cIdx k) (a.1 + 1) tmpIdx = 0 := hg tmpIdx rfl
      simp [addReg_zero, cntStep, h0, addReg_subReg_cancel v' (cIdx k) (a.1 + 1) hv']
    · intro v' hv' _
      have hpos : addReg (subReg v' (cIdx k) 1) tmpIdx 1 tmpIdx ≠ 0 := by simp [addReg]
      simp [cntStep, hpos, swap_reg_cancel v' tmpIdx (cIdx k) 1 1 hv']
  | popDiv k qe qs =>
    simp only [rulesFor, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · intro v' _ hg
      have h0 : v' (cIdx k) = 0 := by simpa [subReg_zero] using hg (cIdx k) rfl
      simp [subReg_zero, addReg_zero, cntStep, h0]
    · intro v' _ hg
      have h0 : v' (cIdx k) = 0 := by simpa [subReg_zero] using hg (cIdx k) rfl
      have hval : addReg v' (cIdx k) 1 (cIdx k) = 1 := by simp [addReg, h0]
      simp [subReg_zero, cntStep, hval, subReg_addReg_cancel]
    · intro v' _ hg
      have h0 : v' (cIdx k) = 0 := by simpa [subReg_zero] using hg (cIdx k) rfl
      have hval : addReg v' (cIdx k) 2 (cIdx k) = 2 := by simp [addReg, h0]
      simp [subReg_zero, cntStep, hval, subReg_addReg_cancel]
    · intro v' _ hg
      have h0 : v' (cIdx k) = 0 := by simpa [subReg_zero] using hg (cIdx k) rfl
      have hval : addReg v' (cIdx k) 3 (cIdx k) = 3 := by simp [addReg, h0]
      simp [subReg_zero, cntStep, hval, subReg_addReg_cancel]
    · intro v' _ hg
      have h0 : v' (cIdx k) = 0 := by simpa [subReg_zero] using hg (cIdx k) rfl
      have hval : addReg v' (cIdx k) 4 (cIdx k) = 4 := by simp [addReg, h0]
      simp [subReg_zero, cntStep, hval, subReg_addReg_cancel]
    · intro v' hv' _
      have hge : 5 ≤ addReg (subReg v' tmpIdx 1) (cIdx k) 5 (cIdx k) := by simp [addReg]
      have h0 : addReg (subReg v' tmpIdx 1) (cIdx k) 5 (cIdx k) ≠ 0 := by omega
      have h1 : addReg (subReg v' tmpIdx 1) (cIdx k) 5 (cIdx k) ≠ 1 := by omega
      have h2 : addReg (subReg v' tmpIdx 1) (cIdx k) 5 (cIdx k) ≠ 2 := by omega
      have h3 : addReg (subReg v' tmpIdx 1) (cIdx k) 5 (cIdx k) ≠ 3 := by omega
      have h4 : addReg (subReg v' tmpIdx 1) (cIdx k) 5 (cIdx k) ≠ 4 := by omega
      simp [cntStep, h0, h1, h2, h3, h4, swap_reg_cancel v' (cIdx k) tmpIdx 5 1 hv']
  | popEmpty qe =>
    simp only [rulesFor, List.mem_singleton] at hr; subst hr
    intro v' _ hg
    have h0 : v' tmpIdx = 0 := by simpa [subReg_zero] using hg tmpIdx rfl
    simp [subReg_zero, addReg_zero, cntStep, h0]
  | popBack k q' =>
    simp only [rulesFor, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · intro v' _ hg
      have h0 : v' tmpIdx = 0 := by simpa [subReg_zero] using hg tmpIdx rfl
      simp [subReg_zero, addReg_zero, cntStep, h0]
    · intro v' hv' _
      have hpos : addReg (subReg v' (cIdx k) 1) tmpIdx 1 tmpIdx ≠ 0 := by simp [addReg]
      simp [cntStep, hpos, swap_reg_cancel v' tmpIdx (cIdx k) 1 1 hv']

lemma rulesFor_complete {Q : Type} (op : Q → StackOp Q) (p : CntState Q) (v : Fin 5 → ℕ)
    (p' : CntState Q) (v' : Fin 5 → ℕ) (hs : cntStep op (p, v) = some (p', v'))
    (hdiff : p ≠ p' ∨ v ≠ v') :
    ∃ r ∈ rulesFor op p, r.src = p ∧ r.dst = p' ∧ r.subAmt ≤ v r.subK ∧
      let v₀ := subReg v r.subK r.subAmt
      (∀ g, r.guard = some g → v₀ g = 0) ∧ v' = addReg v₀ r.addK r.addAmt := by
  cases p with
  | main q =>
    cases hq : op q with
    | halt => simp [cntStep, hq] at hs
    | jump q1 =>
      simp [cntStep, hq] at hs; rcases hs with ⟨rfl, rfl⟩
      exact ⟨⟨.main q, 0, 0, .main q1, 0, 0, none⟩, by simp [rulesFor, hq], rfl, rfl,
        Nat.zero_le _, by simp, by simp [subReg_zero, addReg_zero]⟩
    | push k a q1 =>
      simp [cntStep, hq] at hs; rcases hs with ⟨rfl, rfl⟩
      exact ⟨⟨.main q, 0, 0, .pushMul k a q1, 0, 0, none⟩, by simp [rulesFor, hq], rfl, rfl,
        Nat.zero_le _, by simp, by simp [subReg_zero, addReg_zero]⟩
    | pop k qe qs =>
      simp [cntStep, hq] at hs; rcases hs with ⟨rfl, rfl⟩
      exact ⟨⟨.main q, 0, 0, .popDiv k qe qs, 0, 0, none⟩, by simp [rulesFor, hq], rfl, rfl,
        Nat.zero_le _, by simp, by simp [subReg_zero, addReg_zero]⟩
  | pushMul k a q' =>
    by_cases h0 : v (cIdx k) = 0
    · simp [cntStep, h0] at hs; rcases hs with ⟨rfl, rfl⟩
      refine ⟨⟨.pushMul k a q', 0, 0, .pushBack k a q', 0, 0, some (cIdx k)⟩,
        by simp [rulesFor], rfl, rfl, Nat.zero_le _, ?_, by simp [subReg_zero, addReg_zero]⟩
      intro g hg; simp at hg; subst hg; simp [subReg_zero, h0]
    · simp [cntStep, h0] at hs; rcases hs with ⟨rfl, rfl⟩
      exact ⟨⟨.pushMul k a q', cIdx k, 1, .pushMul k a q', tmpIdx, 5, none⟩,
        by simp [rulesFor], rfl, rfl, Nat.pos_of_ne_zero h0, by simp, rfl⟩
  | pushBack k a q' =>
    by_cases h0 : v tmpIdx = 0
    · simp [cntStep, h0] at hs; rcases hs with ⟨rfl, rfl⟩
      refine ⟨⟨.pushBack k a q', 0, 0, .main q', cIdx k, a.1 + 1, some tmpIdx⟩,
        by simp [rulesFor], rfl, rfl, Nat.zero_le _, ?_, by simp [subReg_zero]⟩
      intro g hg; simp at hg; subst hg; simp [subReg_zero, h0]
    · simp [cntStep, h0] at hs; rcases hs with ⟨rfl, rfl⟩
      exact ⟨⟨.pushBack k a q', tmpIdx, 1, .pushBack k a q', cIdx k, 1, none⟩,
        by simp [rulesFor], rfl, rfl, Nat.pos_of_ne_zero h0, by simp, rfl⟩
  | popDiv k qe qs =>
    by_cases h0 : v (cIdx k) = 0
    · simp [cntStep, h0] at hs; rcases hs with ⟨rfl, rfl⟩
      refine ⟨⟨.popDiv k qe qs, 0, 0, .popEmpty qe, 0, 0, some (cIdx k)⟩,
        by simp [rulesFor], rfl, rfl, Nat.zero_le _, ?_, by simp [subReg_zero, addReg_zero]⟩
      intro g hg; simp at hg; subst hg; simp [subReg_zero, h0]
    · by_cases h1 : v (cIdx k) = 1
      · simp [cntStep, h1] at hs; rcases hs with ⟨rfl, rfl⟩
        refine ⟨⟨.popDiv k qe qs, cIdx k, 1, .popBack k (qs 0), 0, 0, some (cIdx k)⟩,
          by simp [rulesFor], rfl, rfl, by dsimp only; omega, ?_, by simp [addReg_zero]⟩
        intro g hg; simp at hg; subst hg; simp [subReg, h1]
      · by_cases h2 : v (cIdx k) = 2
        · simp [cntStep, h2] at hs; rcases hs with ⟨rfl, rfl⟩
          refine ⟨⟨.popDiv k qe qs, cIdx k, 2, .popBack k (qs 1), 0, 0, some (cIdx k)⟩,
            by simp [rulesFor], rfl, rfl, by dsimp only; omega, ?_, by simp [addReg_zero]⟩
          intro g hg; simp at hg; subst hg; simp [subReg, h2]
        · by_cases h3 : v (cIdx k) = 3
          · simp [cntStep, h3] at hs; rcases hs with ⟨rfl, rfl⟩
            refine ⟨⟨.popDiv k qe qs, cIdx k, 3, .popBack k (qs 2), 0, 0, some (cIdx k)⟩,
              by simp [rulesFor], rfl, rfl, by dsimp only; omega, ?_, by simp [addReg_zero]⟩
            intro g hg; simp at hg; subst hg; simp [subReg, h3]
          · by_cases h4 : v (cIdx k) = 4
            · simp [cntStep, h4] at hs; rcases hs with ⟨rfl, rfl⟩
              refine ⟨⟨.popDiv k qe qs, cIdx k, 4, .popBack k (qs 3), 0, 0, some (cIdx k)⟩,
                by simp [rulesFor], rfl, rfl, by dsimp only; omega, ?_, by simp [addReg_zero]⟩
              intro g hg; simp at hg; subst hg; simp [subReg, h4]
            · simp [cntStep, h0, h1, h2, h3, h4] at hs; rcases hs with ⟨rfl, rfl⟩
              exact ⟨⟨.popDiv k qe qs, cIdx k, 5, .popDiv k qe qs, tmpIdx, 1, none⟩,
                by simp [rulesFor], rfl, rfl, by dsimp only; omega, by simp, rfl⟩
  | popEmpty qe =>
    by_cases h0 : v tmpIdx = 0
    · simp [cntStep, h0] at hs; rcases hs with ⟨rfl, rfl⟩
      refine ⟨⟨.popEmpty qe, 0, 0, .main qe, 0, 0, some tmpIdx⟩,
        by simp [rulesFor], rfl, rfl, Nat.zero_le _, ?_, by simp [subReg_zero, addReg_zero]⟩
      intro g hg; simp at hg; subst hg; simp [subReg_zero, h0]
    · simp [cntStep, h0] at hs; rcases hs with ⟨rfl, rfl⟩; simp at hdiff
  | popBack k q' =>
    by_cases h0 : v tmpIdx = 0
    · simp [cntStep, h0] at hs; rcases hs with ⟨rfl, rfl⟩
      refine ⟨⟨.popBack k q', 0, 0, .main q', 0, 0, some tmpIdx⟩,
        by simp [rulesFor], rfl, rfl, Nat.zero_le _, ?_, by simp [subReg_zero, addReg_zero]⟩
      intro g hg; simp at hg; subst hg; simp [subReg_zero, h0]
    · simp [cntStep, h0] at hs; rcases hs with ⟨rfl, rfl⟩
      exact ⟨⟨.popBack k q', tmpIdx, 1, .popBack k q', cIdx k, 1, none⟩,
        by simp [rulesFor], rfl, rfl, Nat.pos_of_ne_zero h0, by simp, rfl⟩

def encStacks (stk : Fin 4 → List (Fin 4)) : Fin 5 → ℕ
  | ⟨0, _⟩ => encodeStack (stk 0)
  | ⟨1, _⟩ => encodeStack (stk 1)
  | ⟨2, _⟩ => encodeStack (stk 2)
  | ⟨3, _⟩ => encodeStack (stk 3)
  | ⟨4, _⟩ => 0

lemma encStacks_cIdx (stk : Fin 4 → List (Fin 4)) (k : Fin 4) :
    encStacks stk (cIdx k) = encodeStack (stk k) := by
  fin_cases k <;> rfl

lemma encStacks_tmp (stk : Fin 4 → List (Fin 4)) : encStacks stk tmpIdx = 0 := rfl

lemma pushMul_loop {Q : Type} (op : Q → StackOp Q) (k : Fin 4) (a : Fin 4) (q' : Q) :
    ∀ (m : ℕ) (v : Fin 5 → ℕ), v (cIdx k) = m →
      stepIter (cntStep op) (m + 1) (.pushMul k a q', v) =
        some (.pushBack k a q', addReg (subReg v (cIdx k) m) tmpIdx (5 * m))
  | 0, v, hv => by
    simp [stepIter, cntStep, hv, subReg_zero, addReg_zero]
  | m + 1, v, hv => by
    have hne := cIdx_ne_tmp k
    have hpos : v (cIdx k) ≠ 0 := by omega
    let v₁ := addReg (subReg v (cIdx k) 1) tmpIdx 5
    have hv₁ : v₁ (cIdx k) = m := by simp [v₁, addReg, subReg, hne, hv]
    rw [show m + 1 + 1 = 1 + (m + 1) by omega, stepIter_add]
    simp only [stepIter, cntStep, hpos, ↓reduceIte, Option.bind]
    exact (pushMul_loop op k a q' m v₁ hv₁).trans (by
      congr 2
      ext i
      by_cases hi1 : i = cIdx k
      · subst hi1; simp [v₁, addReg, subReg, hne, hv]
      · by_cases hi2 : i = tmpIdx
        · subst hi2; simp [v₁, addReg, subReg, hne.symm]; omega
        · simp [v₁, addReg, subReg, hi1, hi2])

lemma moveTmp_pushBack {Q : Type} (op : Q → StackOp Q) (k : Fin 4) (a : Fin 4) (q' : Q) :
    ∀ (m : ℕ) (v : Fin 5 → ℕ), v tmpIdx = m →
      stepIter (cntStep op) (m + 1) (.pushBack k a q', v) =
        some (.main q', addReg (subReg v tmpIdx m) (cIdx k) (m + (a.1 + 1)))
  | 0, v, hv => by
    simp [stepIter, cntStep, hv, subReg_zero]
  | m + 1, v, hv => by
    have hne := cIdx_ne_tmp k
    have hpos : v tmpIdx ≠ 0 := by omega
    let v₁ := addReg (subReg v tmpIdx 1) (cIdx k) 1
    have hv₁ : v₁ tmpIdx = m := by simp [v₁, addReg, subReg, hne.symm, hv]
    rw [show m + 1 + 1 = 1 + (m + 1) by omega, stepIter_add]
    simp only [stepIter, cntStep, hpos, ↓reduceIte, Option.bind]
    refine (moveTmp_pushBack op k a q' m v₁ hv₁).trans ?_
    congr 2
    ext i
    by_cases hi1 : i = cIdx k
    · subst hi1; simp [v₁, addReg, subReg, hne]; omega
    · by_cases hi2 : i = tmpIdx
      · subst hi2; simp [v₁, addReg, subReg, hne.symm, hv]
      · simp [v₁, addReg, subReg, hi1, hi2]

lemma popDiv_loop {Q : Type} (op : Q → StackOp Q) (k : Fin 4) (qe : Q) (qs : Fin 4 → Q) :
    ∀ (m : ℕ) (r : ℕ) (v : Fin 5 → ℕ), v (cIdx k) = r + 5 * m →
      stepIter (cntStep op) m (.popDiv k qe qs, v) =
        some (.popDiv k qe qs, addReg (subReg v (cIdx k) (5 * m)) tmpIdx m)
  | 0, _, v, _ => by simp [stepIter, subReg_zero, addReg_zero]
  | m + 1, r, v, hv => by
    have hne := cIdx_ne_tmp k
    have h0 : v (cIdx k) ≠ 0 := by omega
    have h1 : v (cIdx k) ≠ 1 := by omega
    have h2 : v (cIdx k) ≠ 2 := by omega
    have h3 : v (cIdx k) ≠ 3 := by omega
    have h4 : v (cIdx k) ≠ 4 := by omega
    let v₁ := addReg (subReg v (cIdx k) 5) tmpIdx 1
    have hv₁ : v₁ (cIdx k) = r + 5 * m := by simp [v₁, addReg, subReg, hne, hv]; omega
    rw [show m + 1 = 1 + m by omega, stepIter_add]
    simp only [stepIter, cntStep, h0, h1, h2, h3, h4, ↓reduceIte, Option.bind]
    rw [popDiv_loop op k qe qs m r v₁ hv₁]
    congr 2
    ext i
    by_cases hi1 : i = cIdx k
    · subst hi1; simp [v₁, addReg, subReg, hne, hv]; omega
    · by_cases hi2 : i = tmpIdx
      · subst hi2; simp [v₁, addReg, subReg, hne.symm]; omega
      · simp [v₁, addReg, subReg, hi1, hi2]

lemma moveTmp_popBack {Q : Type} (op : Q → StackOp Q) (k : Fin 4) (q' : Q) :
    ∀ (m : ℕ) (v : Fin 5 → ℕ), v tmpIdx = m →
      stepIter (cntStep op) (m + 1) (.popBack k q', v) =
        some (.main q', addReg (subReg v tmpIdx m) (cIdx k) m)
  | 0, v, hv => by simp [stepIter, cntStep, hv, subReg_zero, addReg_zero]
  | m + 1, v, hv => by
    have hne := cIdx_ne_tmp k
    have hpos : v tmpIdx ≠ 0 := by omega
    let v₁ := addReg (subReg v tmpIdx 1) (cIdx k) 1
    have hv₁ : v₁ tmpIdx = m := by simp [v₁, addReg, subReg, hne.symm, hv]
    rw [show m + 1 + 1 = 1 + (m + 1) by omega, stepIter_add]
    simp only [stepIter, cntStep, hpos, ↓reduceIte, Option.bind]
    refine (moveTmp_popBack op k q' m v₁ hv₁).trans ?_
    congr 2
    ext i
    by_cases hi1 : i = cIdx k
    · subst hi1; simp [v₁, addReg, subReg, hne]; omega
    · by_cases hi2 : i = tmpIdx
      · subst hi2; simp [v₁, addReg, subReg, hne.symm, hv]
      · simp [v₁, addReg, subReg, hi1, hi2]

lemma stack_halts_iff_cnt_halts {Q : Type} (op : Q → StackOp Q)
    (q : Q) (stk : Fin 4 → List (Fin 4)) :
    Halts (stackStep op) (q, stk) ↔ Halts (cntStep op) (.main q, encStacks stk) := by
  refine halts_iff_of_sim (stackStep op) (cntStep op) (fun x => (.main x.1, encStacks x.2))
    ?_ ?_ (q, stk)
  · rintro ⟨q, s⟩ hn
    cases hq : op q with
    | halt => simp [cntStep, hq]
    | jump _ => simp [stackStep, hq] at hn
    | push _ _ _ => simp [stackStep, hq] at hn
    | pop k _ _ => cases hsk : s k <;> simp [stackStep, hq, hsk] at hn
  · rintro ⟨q, s⟩ ⟨q', s'⟩ hs
    cases hq : op q with
    | halt => simp [stackStep, hq] at hs
    | jump q1 =>
      simp [stackStep, hq] at hs; rcases hs with ⟨rfl, rfl⟩
      exact ⟨1, Nat.one_pos, by simp [stepIter, cntStep, hq]⟩
    | push k a q1 =>
      simp [stackStep, hq] at hs; rcases hs with ⟨rfl, rfl⟩
      let m := encodeStack (s k)
      have hne := cIdx_ne_tmp k
      refine ⟨1 + (m + 1) + (5 * m + 1), by omega, ?_⟩
      rw [stepIter_add, stepIter_add]
      have hs1 : stepIter (cntStep op) 1 (.main q, encStacks s) =
          some (.pushMul k a q1, encStacks s) := by simp [stepIter, cntStep, hq]
      rw [hs1]; dsimp only [Option.bind]
      rw [pushMul_loop op k a q1 m (encStacks s) (encStacks_cIdx s k)]; dsimp only [Option.bind]
      let v₂ := addReg (subReg (encStacks s) (cIdx k) m) tmpIdx (5 * m)
      have hv₂ : v₂ tmpIdx = 5 * m := by simp [v₂, addReg, subReg, hne.symm, encStacks_tmp]
      rw [moveTmp_pushBack op k a q1 (5 * m) v₂ hv₂]
      congr 2
      ext i
      fin_cases i <;> fin_cases k <;>
        simp [v₂, addReg, subReg, cIdx, tmpIdx, encStacks, encodeStack, m, Nat.add_comm]
    | pop k qe qs =>
      simp only [stackStep, hq] at hs
      cases hsk : s k with
      | nil =>
        rw [hsk] at hs; simp at hs; rcases hs with ⟨rfl, rfl⟩
        refine ⟨3, by omega, ?_⟩
        have h0 : encStacks s (cIdx k) = 0 := by simp [encStacks_cIdx, hsk, encodeStack]
        dsimp only [stepIter, Option.bind]
        simp [cntStep, hq, h0, encStacks_tmp]
      | cons a rest =>
        rw [hsk] at hs; simp at hs; rcases hs with ⟨rfl, rfl⟩
        let m := encodeStack rest
        have hne := cIdx_ne_tmp k
        have hval : encStacks s (cIdx k) = (a.1 + 1) + 5 * m := by
          simp [encStacks_cIdx, hsk, encodeStack, m]
        refine ⟨1 + m + 1 + (m + 1), by omega, ?_⟩
        rw [stepIter_add, stepIter_add, stepIter_add]
        have hs1 : stepIter (cntStep op) 1 (.main q, encStacks s) =
            some (.popDiv k qe qs, encStacks s) := by simp [stepIter, cntStep, hq]
        rw [hs1]; dsimp [Option.bind]; rw [popDiv_loop op k qe qs m (a.1 + 1) (encStacks s) hval]; dsimp [Option.bind]
        let v₂ := addReg (subReg (encStacks s) (cIdx k) (5 * m)) tmpIdx m
        have hv₂k : v₂ (cIdx k) = a.1 + 1 := by simp [v₂, addReg, subReg, hne, hval]
        have hs3 : stepIter (cntStep op) 1 (.popDiv k qe qs, v₂) =
            some (.popBack k (qs a), subReg v₂ (cIdx k) (a.1 + 1)) := by
          fin_cases a <;> simp [stepIter, cntStep, hv₂k]
        rw [hs3]; dsimp [Option.bind]
        let v₃ := subReg v₂ (cIdx k) (a.1 + 1)
        have hv₃t : v₃ tmpIdx = m := by
          simp [v₃, v₂, addReg, subReg, hne.symm, encStacks_tmp]
        rw [moveTmp_popBack op k (qs a) m v₃ hv₃t]
        congr 2
        ext i
        fin_cases k
        · have h0 : encodeStack (s 0) = (a.1 + 1) + 5 * m := hval
          fin_cases i <;> simp [v₃, v₂, addReg, subReg, cIdx, tmpIdx, encStacks, h0, m]
        · have h0 : encodeStack (s 1) = (a.1 + 1) + 5 * m := hval
          fin_cases i <;> simp [v₃, v₂, addReg, subReg, cIdx, tmpIdx, encStacks, h0, m]
        · have h0 : encodeStack (s 2) = (a.1 + 1) + 5 * m := hval
          fin_cases i <;> simp [v₃, v₂, addReg, subReg, cIdx, tmpIdx, encStacks, h0, m]
        · have h0 : encodeStack (s 3) = (a.1 + 1) + 5 * m := hval
          fin_cases i <;> simp [v₃, v₂, addReg, subReg, cIdx, tmpIdx, encStacks, h0, m]

end CounterCompile

/-! ### 4. Max-plus polynomial congruence encoding of 5-counter machines -/

section MaxPlusEncoding

lemma maxPlus_add_idem (x : MaxPlus) : x + x = x := by
  change Tropical.trop (min (Tropical.untrop x) (Tropical.untrop x)) = x
  simp

lemma mvPoly_add_idem {n : ℕ} (f : MvPolynomial (Fin n) MaxPlus) : f + f = f := by
  ext d
  rw [MvPolynomial.coeff_add, maxPlus_add_idem]

lemma maxPlus_add_eq_zero_iff (x y : MaxPlus) : x + y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hu : min (Tropical.untrop x) (Tropical.untrop y) = ⊤ :=
      congrArg Tropical.untrop h
    rw [min_eq_top] at hu
    exact ⟨Tropical.untrop_injective hu.1, Tropical.untrop_injective hu.2⟩
  · rintro ⟨rfl, rfl⟩; simp

lemma maxPlus_no_zero_div (x y : MaxPlus) : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    have hu : Tropical.untrop x + Tropical.untrop y = ⊤ := congrArg Tropical.untrop h
    rw [WithTop.add_eq_top] at hu
    exact hu.imp (fun hx => Tropical.untrop_injective hx) (fun hy => Tropical.untrop_injective hy)
  · rintro (rfl | rfl) <;> simp

lemma finset_sum_maxPlus_ne_zero {ι : Type} (s : Finset ι) (f : ι → MaxPlus) :
    ∑ i ∈ s, f i ≠ 0 ↔ ∃ i ∈ s, f i ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ne_eq, maxPlus_add_eq_zero_iff, not_and_or, ← ne_eq, ← ne_eq, ih]
    simp

lemma support_add_maxPlus {n : ℕ} (f g : MvPolynomial (Fin n) MaxPlus) :
    (f + g).support = f.support ∪ g.support := by
  ext d
  simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add, Finset.mem_union, Ne,
    maxPlus_add_eq_zero_iff, not_and_or]

lemma mem_support_mul_maxPlus {n : ℕ} (f g : MvPolynomial (Fin n) MaxPlus) (d : Fin n →₀ ℕ) :
    d ∈ (f * g).support ↔ ∃ d₁ ∈ f.support, ∃ d₂ ∈ g.support, d₁ + d₂ = d := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul, finset_sum_maxPlus_ne_zero]
  constructor
  · rintro ⟨⟨d₁, d₂⟩, hmem, hne⟩
    rw [Finset.mem_antidiagonal] at hmem
    have h := (not_iff_not.mpr (maxPlus_no_zero_div _ _)).mp hne
    rw [not_or] at h
    exact ⟨d₁, MvPolynomial.mem_support_iff.mpr h.1, d₂, MvPolynomial.mem_support_iff.mpr h.2, hmem⟩
  · rintro ⟨d₁, hd₁, d₂, hd₂, rfl⟩
    refine ⟨(d₁, d₂), Finset.mem_antidiagonal.mpr rfl, ?_⟩
    rw [Ne, maxPlus_no_zero_div, not_or]
    exact ⟨MvPolynomial.mem_support_iff.mp hd₁, MvPolynomial.mem_support_iff.mp hd₂⟩

def supportCon (n : ℕ) (Good : (Fin n →₀ ℕ) → Prop) :
    RingCon (MvPolynomial (Fin n) MaxPlus) where
  r f g := ∀ m : Fin n →₀ ℕ,
    (∀ d ∈ f.support, Good (m + d)) ↔ (∀ d ∈ g.support, Good (m + d))
  iseqv :=
    { refl := fun _ _ => Iff.rfl
      symm := fun h m => (h m).symm
      trans := fun h₁ h₂ m => (h₁ m).trans (h₂ m) }
  add' {f₁ g₁ f₂ g₂} h₁ h₂ m := by
    simp only [support_add_maxPlus, Finset.mem_union]
    have hsplit : ∀ (A B : Finset (Fin n →₀ ℕ)),
        (∀ d, d ∈ A ∨ d ∈ B → Good (m + d)) ↔
          (∀ d ∈ A, Good (m + d)) ∧ (∀ d ∈ B, Good (m + d)) := fun A B =>
      ⟨fun h => ⟨fun d hd => h d (.inl hd), fun d hd => h d (.inr hd)⟩,
       fun h d hd => hd.elim (h.1 d) (h.2 d)⟩
    rw [hsplit, hsplit, h₁ m, h₂ m]
  mul' {f₁ g₁ f₂ g₂} h₁ h₂ m := by
    have hmul : ∀ (a b : MvPolynomial (Fin n) MaxPlus),
        (∀ d ∈ (a * b).support, Good (m + d)) ↔
          ∀ d₁ ∈ a.support, ∀ d₂ ∈ b.support, Good (m + d₁ + d₂) := by
      intro a b
      constructor
      · intro h d₁ hd₁ d₂ hd₂
        rw [add_assoc]
        exact h (d₁ + d₂) ((mem_support_mul_maxPlus a b _).mpr ⟨d₁, hd₁, d₂, hd₂, rfl⟩)
      · intro h d hd
        obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := (mem_support_mul_maxPlus a b d).mp hd
        rw [← add_assoc]
        exact h d₁ hd₁ d₂ hd₂
    rw [hmul, hmul]
    have step1 : (∀ d₁ ∈ f₁.support, ∀ d₂ ∈ f₂.support, Good (m + d₁ + d₂)) ↔
        (∀ d₁ ∈ f₁.support, ∀ d₂ ∈ g₂.support, Good (m + d₁ + d₂)) :=
      forall₂_congr fun d₁ _ => h₂ (m + d₁)
    rw [step1]
    have swap : ∀ (a b : MvPolynomial (Fin n) MaxPlus),
        (∀ d₁ ∈ a.support, ∀ d₂ ∈ b.support, Good (m + d₁ + d₂)) ↔
          (∀ d₂ ∈ b.support, ∀ d₁ ∈ a.support, Good (m + d₂ + d₁)) := by
      intro a b
      refine ⟨fun h d₂ hd₂ d₁ hd₁ => ?_, fun h d₁ hd₁ d₂ hd₂ => ?_⟩
      · simpa [add_assoc, add_left_comm, add_comm] using h d₁ hd₁ d₂ hd₂
      · simpa [add_assoc, add_left_comm, add_comm] using h d₂ hd₂ d₁ hd₁
    rw [swap f₁ g₂, swap g₁ g₂]
    exact forall₂_congr fun d₂ _ => h₁ (m + d₂)

lemma supportCon_le_iff {n : ℕ} {Good : (Fin n →₀ ℕ) → Prop}
    {u v : MvPolynomial (Fin n) MaxPlus} :
    supportCon n Good (u + v) v ↔
      ∀ m : Fin n →₀ ℕ, (∀ d ∈ v.support, Good (m + d)) → (∀ d ∈ u.support, Good (m + d)) := by
  change (∀ m, (∀ d ∈ (u + v).support, Good (m + d)) ↔ (∀ d ∈ v.support, Good (m + d))) ↔ _
  simp only [support_add_maxPlus, Finset.mem_union]
  constructor
  · intro h m hv d hd
    exact ((h m).mpr hv) d (Or.inl hd)
  · intro h m
    exact ⟨fun huv d hd => huv d (Or.inr hd),
      fun hv d hd => hd.elim (h m hv d) (hv d)⟩

lemma ofRat_zero : ofRat 0 = (1 : MaxPlus) := by
  simp [ofRat]

lemma one_ne_zero_maxPlus : (1 : MaxPlus) ≠ 0 := one_ne_zero

lemma support_monomial_one {n : ℕ} (e : Fin n →₀ ℕ) :
    (MvPolynomial.monomial e (1 : MaxPlus)).support = {e} := by
  rw [MvPolynomial.support_monomial, if_neg one_ne_zero]

def monoRep (n : ℕ) (f : Fin n → ℕ) : List ℕ × ℚ :=
  (List.ofFn f, 0)

lemma termToMvPoly_monoRep (n : ℕ) (f : Fin n → ℕ) :
    termToMvPoly n (monoRep n f) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm f) (1 : MaxPlus) := by
  simp only [termToMvPoly, monoRep, ofRat_zero, toExponents]
  congr 2
  ext i
  simp [List.getD]

def leRelRep (u v : MaxPlusPolyRep) : MaxPlusPolyRep × MaxPlusPolyRep :=
  (u ++ v, v)

lemma toMvPoly_append (n : ℕ) (u v : MaxPlusPolyRep) :
    toMvPoly n (u ++ v) = toMvPoly n u + toMvPoly n v := by
  simp [toMvPoly, List.map_append, List.sum_append]

lemma con_le_refl {n : ℕ} (C : RingCon (MvPolynomial (Fin n) MaxPlus))
    (x : MvPolynomial (Fin n) MaxPlus) : C (x + x) x := by
  rw [mvPoly_add_idem]
  exact C.refl x

lemma con_le_trans {n : ℕ} (C : RingCon (MvPolynomial (Fin n) MaxPlus))
    {x y z : MvPolynomial (Fin n) MaxPlus} (hxy : C (x + y) y) (hyz : C (y + z) z) :
    C (x + z) z := by
  have h1 : C (x + (y + z)) (x + z) := C.add (C.refl x) hyz
  have h2 : C ((x + y) + z) (y + z) := C.add hxy (C.refl z)
  rw [← add_assoc] at h1
  exact C.trans (C.symm h1) (C.trans h2 hyz)

lemma con_le_mul_right {n : ℕ} (C : RingCon (MvPolynomial (Fin n) MaxPlus))
    {x y : MvPolynomial (Fin n) MaxPlus} (w : MvPolynomial (Fin n) MaxPlus) (hxy : C (x + y) y) :
    C (x * w + y * w) (y * w) := by
  rw [← add_mul]
  exact C.mul hxy (C.refl w)

lemma con_le_add {n : ℕ} (C : RingCon (MvPolynomial (Fin n) MaxPlus))
    {x y z : MvPolynomial (Fin n) MaxPlus} (hxz : C (x + z) z) (hyz : C (y + z) z) :
    C ((x + y) + z) z := by
  rw [add_assoc]
  exact C.trans (C.add (C.refl x) hyz) hxz

lemma monomial_add_one {n : ℕ} (e₁ e₂ : Fin n →₀ ℕ) :
    MvPolynomial.monomial (e₁ + e₂) (1 : MaxPlus) =
      MvPolynomial.monomial e₁ 1 * MvPolynomial.monomial e₂ 1 := by
  rw [MvPolynomial.monomial_mul, one_mul]

lemma absorb_counters {n : ℕ} (C : RingCon (MvPolynomial (Fin n) MaxPlus))
    (head fV : Fin n) (cV : Fin 5 → Fin n) (v : Fin 5 → ℕ) (s : Finset (Fin 5))
    (hbase : C (MvPolynomial.monomial (Finsupp.single head 1) 1 +
      MvPolynomial.monomial (Finsupp.single fV 1) 1)
      (MvPolynomial.monomial (Finsupp.single fV 1) 1))
    (hstep : ∀ k ∈ s, C (MvPolynomial.monomial (Finsupp.single head 1 + Finsupp.single (cV k) 1) 1 +
      MvPolynomial.monomial (Finsupp.single head 1) 1)
      (MvPolynomial.monomial (Finsupp.single head 1) 1)) :
    C (MvPolynomial.monomial (Finsupp.single head 1 + ∑ k ∈ s, Finsupp.single (cV k) (v k)) 1 +
      MvPolynomial.monomial (Finsupp.single fV 1) 1)
      (MvPolynomial.monomial (Finsupp.single fV 1) 1) := by
  have hpow : ∀ k ∈ s, ∀ d : ℕ,
      C (MvPolynomial.monomial (Finsupp.single head 1 + Finsupp.single (cV k) d) 1 +
        MvPolynomial.monomial (Finsupp.single head 1) 1)
        (MvPolynomial.monomial (Finsupp.single head 1) 1) := by
    intro k hk d
    induction d with
    | zero =>
      rw [Finsupp.single_zero, add_zero]
      exact con_le_refl C _
    | succ d ih =>
      have hmul := con_le_mul_right C (MvPolynomial.monomial (Finsupp.single (cV k) d) 1)
        (hstep k hk)
      rw [← monomial_add_one, ← monomial_add_one, add_assoc, ← Finsupp.single_add,
        Nat.add_comm 1 d] at hmul
      exact con_le_trans C hmul ih
  have hsum : ∀ t : Finset (Fin 5), t ⊆ s →
      C (MvPolynomial.monomial (Finsupp.single head 1 + ∑ k ∈ t, Finsupp.single (cV k) (v k)) 1 +
        MvPolynomial.monomial (Finsupp.single head 1) 1)
        (MvPolynomial.monomial (Finsupp.single head 1) 1) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.sum_empty, add_zero]
      exact con_le_refl C _
    | @insert k t hkt ih =>
      intro hts
      rw [Finset.sum_insert hkt, ← add_assoc]
      have hmul := con_le_mul_right C
        (MvPolynomial.monomial (∑ j ∈ t, Finsupp.single (cV j) (v j)) 1)
        (hpow k (hts (Finset.mem_insert_self k t)) (v k))
      rw [← monomial_add_one, ← monomial_add_one] at hmul
      exact con_le_trans C hmul (ih fun j hj => hts (Finset.mem_insert_of_mem hj))
  exact con_le_trans C (hsum s Finset.Subset.rfl) hbase

abbrev Var (P : Type) : Type := P ⊕ Fin 5 ⊕ Fin 5 ⊕ Unit

def mkSingleFun {n : ℕ} (i : Fin n) (d : ℕ) : Fin n → ℕ :=
  fun j => if j = i then d else 0

def mkPairFun {n : ℕ} (i₁ : Fin n) (d₁ : ℕ) (i₂ : Fin n) (d₂ : ℕ) : Fin n → ℕ :=
  fun j => (if j = i₁ then d₁ else 0) + (if j = i₂ then d₂ else 0)

lemma symm_mkSingle {n : ℕ} (i : Fin n) (d : ℕ) :
    Finsupp.equivFunOnFinite.symm (mkSingleFun i d) = Finsupp.single i d := by
  ext j; simp [mkSingleFun, Finsupp.single_apply, eq_comm]

lemma symm_mkPair {n : ℕ} (i₁ : Fin n) (d₁ : ℕ) (i₂ : Fin n) (d₂ : ℕ) :
    Finsupp.equivFunOnFinite.symm (mkPairFun i₁ d₁ i₂ d₂) =
      Finsupp.single i₁ d₁ + Finsupp.single i₂ d₂ := by
  ext j; simp [mkPairFun, Finsupp.single_apply, eq_comm]

lemma cnt_halts_iff_inGeneratedCongruence {P : Type} [Fintype P] [DecidableEq P]
    (step : P × (Fin 5 → ℕ) → Option (P × (Fin 5 → ℕ)))
    (rules : List (CntRule P)) (haltP : P → Bool)
    (hhalt_none : ∀ p v, haltP p = true → step (p, v) = none)
    (hnone_halt : ∀ p v, step (p, v) = none → haltP p = true)
    (hsound : ∀ r ∈ rules, RuleSound step r)
    (hcomp : ∀ p v p' v', step (p, v) = some (p', v') → (p ≠ p' ∨ v ≠ v') →
      ∃ r ∈ rules, r.src = p ∧ r.dst = p' ∧ r.subAmt ≤ v r.subK ∧
        let v₀ := subReg v r.subK r.subAmt
        (∀ g, r.guard = some g → v₀ g = 0) ∧ v' = addReg v₀ r.addK r.addAmt)
    (p₀ : P) :
    ∃ (n : ℕ) (rels : List (MaxPlusPolyRep × MaxPlusPolyRep)) (iP iC iF : Fin n),
      ∀ x : ℕ,
        Halts step (p₀, Function.update (fun _ => 0) 0 x) ↔
          InGeneratedCongruence
            (n, rels,
              [monoRep n (mkPairFun iP 1 iC x), monoRep n (mkSingleFun iF 1)],
              [monoRep n (mkSingleFun iF 1)]) := by
  let n := Fintype.card (Var P)
  let eqv : Var P ≃ Fin n := Fintype.equivFin (Var P)
  let pV : P → Fin n := fun p => eqv (.inl p)
  let cV : Fin 5 → Fin n := fun k => eqv (.inr (.inl k))
  let bV : Fin 5 → Fin n := fun k => eqv (.inr (.inr (.inl k)))
  let fV : Fin n := eqv (.inr (.inr (.inr ())))
  let sRep (i : Fin n) (d : ℕ) : MaxPlusPolyRep := [monoRep n (mkSingleFun i d)]
  let pRep (i₁ : Fin n) (d₁ : ℕ) (i₂ : Fin n) (d₂ : ℕ) : MaxPlusPolyRep :=
    [monoRep n (mkPairFun i₁ d₁ i₂ d₂)]
  let ruleRel (r : CntRule P) : MaxPlusPolyRep × MaxPlusPolyRep :=
    let lhs := pRep (pV r.src) 1 (cV r.subK) r.subAmt
    let rhsMain := pRep (pV r.dst) 1 (cV r.addK) r.addAmt
    let rhs := match r.guard with
      | none => rhsMain
      | some g => rhsMain ++ sRep (bV g) 1
    leRelRep lhs rhs
  let pList : List P := Finset.univ.toList
  let kList : List (Fin 5) := Finset.univ.toList
  let haltRels : List (MaxPlusPolyRep × MaxPlusPolyRep) :=
    (pList.filter haltP).flatMap fun p =>
      leRelRep (sRep (pV p) 1) (sRep fV 1) ::
        kList.map fun k => leRelRep (pRep (pV p) 1 (cV k) 1) (sRep (pV p) 1)
  let guardRels : List (MaxPlusPolyRep × MaxPlusPolyRep) :=
    kList.flatMap fun g =>
      leRelRep (sRep (bV g) 1) (sRep fV 1) ::
        (kList.filter fun k => decide (k ≠ g)).map fun k =>
          leRelRep (pRep (bV g) 1 (cV k) 1) (sRep (bV g) 1)
  let rels : List (MaxPlusPolyRep × MaxPlusPolyRep) :=
    haltRels ++ guardRels ++ rules.map ruleRel
  refine ⟨n, rels, pV p₀, cV 0, fV, ?_⟩
  let M (e : Fin n →₀ ℕ) : MvPolynomial (Fin n) MaxPlus := MvPolynomial.monomial e 1
  let cntExp (v : Fin 5 → ℕ) : Fin n →₀ ℕ := ∑ k : Fin 5, Finsupp.single (cV k) (v k)
  have hsRep : ∀ i d, toMvPoly n (sRep i d) = M (Finsupp.single i d) := by
    intro i d
    simp [sRep, toMvPoly, termToMvPoly_monoRep, symm_mkSingle, M]
  have hpRep : ∀ i₁ d₁ i₂ d₂,
      toMvPoly n (pRep i₁ d₁ i₂ d₂) = M (Finsupp.single i₁ d₁ + Finsupp.single i₂ d₂) := by
    intro i₁ d₁ i₂ d₂
    simp [pRep, toMvPoly, termToMvPoly_monoRep, symm_mkPair, M]
  have hcnt_apply_c : ∀ v k, cntExp v (cV k) = v k := by
    intro v k
    simp only [cntExp, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; rw [if_neg]; intro h; exact hj (Sum.inl.inj (Sum.inr.inj (eqv.injective h)))
    · intro h; exact absurd (Finset.mem_univ k) h
  have hcnt_inj : Function.Injective cntExp := by
    intro v₁ v₂ h; ext k; simpa [hcnt_apply_c] using congrArg (fun e => e (cV k)) h
  have hcnt_p : ∀ v p, cntExp v (pV p) = 0 := by
    intro v p
    simp only [cntExp, Finsupp.finsetSum_apply, Finsupp.single_apply]
    refine Finset.sum_eq_zero fun k _ => if_neg fun h => by cases eqv.injective h
  have hcnt_b : ∀ v g, cntExp v (bV g) = 0 := by
    intro v g
    simp only [cntExp, Finsupp.finsetSum_apply, Finsupp.single_apply]
    refine Finset.sum_eq_zero fun k _ => if_neg fun h => by cases eqv.injective h
  have hcnt_f : ∀ v, cntExp v fV = 0 := by
    intro v
    simp only [cntExp, Finsupp.finsetSum_apply, Finsupp.single_apply]
    refine Finset.sum_eq_zero fun k _ => if_neg fun h => by cases eqv.injective h
  have hcnt_zero : cntExp (fun _ => 0) = 0 := by simp [cntExp]
  have hcnt_add : ∀ v k d, cntExp (addReg v k d) = cntExp v + Finsupp.single (cV k) d := by
    intro v k d
    ext i
    by_cases hi : i = cV k
    · subst hi; simp [hcnt_apply_c, addReg]
    · simp only [cntExp, Finsupp.coe_add, Pi.add_apply, Finsupp.finsetSum_apply,
        Finsupp.single_apply, if_neg (Ne.symm hi), add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = k
      · subst hj; rw [if_neg (Ne.symm hi), if_neg (Ne.symm hi)]
      · simp [addReg, hj]
  have hcnt_sub_add : ∀ v k d, d ≤ v k →
      cntExp (subReg v k d) + Finsupp.single (cV k) d = cntExp v := by
    intro v k d hd
    rw [← hcnt_add, addReg_subReg_cancel v k d hd]
  let gen : MvPolynomial (Fin n) MaxPlus → MvPolynomial (Fin n) MaxPlus → Prop :=
    fun a b => ∃ r ∈ rels, a = toMvPoly n r.1 ∧ b = toMvPoly n r.2
  let Cgen := ringConGen gen
  have hof : ∀ u v, leRelRep u v ∈ rels → Cgen (toMvPoly n u + toMvPoly n v) (toMvPoly n v) := by
    intro u v hmem
    rw [← toMvPoly_append]
    exact RingConGen.Rel.of _ _ ⟨leRelRep u v, hmem, rfl, rfl⟩
  have hguard_abs : ∀ (g : Fin 5) (v : Fin 5 → ℕ), v g = 0 →
      Cgen (M (Finsupp.single (bV g) 1 + cntExp v) + M (Finsupp.single fV 1))
        (M (Finsupp.single fV 1)) := by
    intro g v hvg
    have heq : cntExp v = ∑ k ∈ Finset.univ.erase g, Finsupp.single (cV k) (v k) := by
      simp only [cntExp]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g), hvg, Finsupp.single_zero, zero_add]
    rw [heq]
    refine absorb_counters Cgen (bV g) fV cV v (Finset.univ.erase g) ?_ ?_
    · change Cgen (M _ + M _) (M _); rw [← hsRep (bV g) 1, ← hsRep fV 1]
      refine hof _ _ (List.mem_append_left _ (List.mem_append_right _ ?_))
      exact List.mem_flatMap.mpr ⟨g, Finset.mem_toList.mpr (Finset.mem_univ g), List.mem_cons_self⟩
    · intro k hk
      change Cgen (M _ + M _) (M _); rw [← hpRep, ← hsRep]
      refine hof _ _ (List.mem_append_left _ (List.mem_append_right _ ?_))
      refine List.mem_flatMap.mpr ⟨g, Finset.mem_toList.mpr (Finset.mem_univ g),
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k, List.mem_filter.mpr
          ⟨Finset.mem_toList.mpr (Finset.mem_univ k),
            decide_eq_true (Finset.mem_erase.mp hk).1⟩, rfl⟩)⟩
  have hhalt_abs : ∀ (p : P), haltP p = true → ∀ v : Fin 5 → ℕ,
      Cgen (M (Finsupp.single (pV p) 1 + cntExp v) + M (Finsupp.single fV 1))
        (M (Finsupp.single fV 1)) := by
    intro p hp v
    have hp_mem : p ∈ pList.filter haltP :=
      List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ p), hp⟩
    refine absorb_counters Cgen (pV p) fV cV v Finset.univ ?_ ?_
    · change Cgen (M _ + M _) (M _); rw [← hsRep, ← hsRep]
      refine hof _ _ (List.mem_append_left _ (List.mem_append_left _ ?_))
      exact List.mem_flatMap.mpr ⟨p, hp_mem, List.mem_cons_self⟩
    · intro k _
      change Cgen (M _ + M _) (M _); rw [← hpRep, ← hsRep]
      refine hof _ _ (List.mem_append_left _ (List.mem_append_left _ ?_))
      exact List.mem_flatMap.mpr ⟨p, hp_mem, List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨k, Finset.mem_toList.mpr (Finset.mem_univ k), rfl⟩)⟩
  -- Forward: halting implies congruence membership
  have hfwd : ∀ t p v, stepIter step t (p, v) = none →
      Cgen (M (Finsupp.single (pV p) 1 + cntExp v) + M (Finsupp.single fV 1))
        (M (Finsupp.single fV 1)) := by
    intro t
    induction t with
    | zero => intro p v h; simp [stepIter] at h
    | succ t ih =>
      intro p v ht
      simp only [stepIter] at ht
      cases hs : step (p, v) with
      | none => exact hhalt_abs p (hnone_halt p v hs) v
      | some pv' =>
        rcases pv' with ⟨p', v'⟩
        rw [hs] at ht; dsimp [Option.bind] at ht
        by_cases heq : p = p' ∧ v = v'
        · rcases heq with ⟨rfl, rfl⟩; exact ih p v ht
        · have hdiff : p ≠ p' ∨ v ≠ v' := not_and_or.mp heq
          obtain ⟨r, hr, rfl, rfl, hsub, hguard, rfl⟩ := hcomp p v p' v' hs hdiff
          let v₀ := subReg v r.subK r.subAmt
          have hih := ih r.dst (addReg v₀ r.addK r.addAmt) ht
          have hrel_mem : ruleRel r ∈ rels :=
            List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
          have hrel := hof _ _ hrel_mem
          have hlhs : M (Finsupp.single (pV r.src) 1 + Finsupp.single (cV r.subK) r.subAmt) *
              M (cntExp v₀) = M (Finsupp.single (pV r.src) 1 + cntExp v) := by
            simp only [M, ← monomial_add_one, add_assoc]
            rw [add_comm (Finsupp.single (cV r.subK) r.subAmt), hcnt_sub_add v r.subK r.subAmt hsub]
          have hrhs_main : M (Finsupp.single (pV r.dst) 1 + Finsupp.single (cV r.addK) r.addAmt) *
              M (cntExp v₀) =
              M (Finsupp.single (pV r.dst) 1 + cntExp (addReg v₀ r.addK r.addAmt)) := by
            simp only [M, ← monomial_add_one, add_assoc, hcnt_add, add_comm (cntExp v₀)]
          cases hg : r.guard with
          | none =>
            simp only [hg, hpRep] at hrel
            have hmul := con_le_mul_right Cgen (M (cntExp v₀)) hrel
            rw [hlhs, hrhs_main] at hmul
            exact con_le_trans Cgen hmul hih
          | some g =>
            simp only [hg, toMvPoly_append, hpRep, hsRep] at hrel
            have hmul := con_le_mul_right Cgen (M (cntExp v₀)) hrel
            rw [hlhs, add_mul, hrhs_main] at hmul
            have hgb : M (Finsupp.single (bV g) 1) * M (cntExp v₀) =
                M (Finsupp.single (bV g) 1 + cntExp v₀) := by rw [← monomial_add_one]
            rw [hgb] at hmul
            have hboth := con_le_add Cgen hih (hguard_abs g v₀ (hguard g hg))
            exact con_le_trans Cgen hmul hboth
  -- Backward: soundness via supportCon
  let Good : (Fin n →₀ ℕ) → Prop := fun e =>
    e = Finsupp.single fV 1 ∨
    (∃ (g : Fin 5) (v : Fin 5 → ℕ), v g = 0 ∧ e = Finsupp.single (bV g) 1 + cntExp v) ∨
    (∃ (p : P) (v : Fin 5 → ℕ), Halts step (p, v) ∧ e = Finsupp.single (pV p) 1 + cntExp v)
  have hinv_f : ∀ m, Good (m + Finsupp.single fV 1) → m = 0 := by
    intro m hm
    rcases hm with h | ⟨g, v, _, h⟩ | ⟨p, v, _, h⟩
    · exact add_right_cancel (h.trans (zero_add _).symm)
    · have hne : bV g ≠ fV := fun hh => nomatch eqv.injective hh
      have := congrArg (fun e => e fV) h
      simp [hcnt_f, Finsupp.single_eq_of_ne hne.symm] at this
    · have hne : pV p ≠ fV := fun hh => nomatch eqv.injective hh
      have := congrArg (fun e => e fV) h
      simp [hcnt_f, Finsupp.single_eq_of_ne hne.symm] at this
  have hinv_b : ∀ m g, Good (m + Finsupp.single (bV g) 1) →
      ∃ v : Fin 5 → ℕ, v g = 0 ∧ m = cntExp v := by
    intro m g hm
    rcases hm with h | ⟨g', v, hv, h⟩ | ⟨p, v, _, h⟩
    · have hne : fV ≠ bV g := fun hh => nomatch eqv.injective hh
      have := congrArg (fun e => e (bV g)) h
      simp [Finsupp.single_eq_of_ne hne.symm] at this
    · by_cases hgg : g = g'
      · subst hgg
        exact ⟨v, hv, add_right_cancel (h.trans (add_comm _ _))⟩
      · have hne : bV g ≠ bV g' := fun hh =>
          hgg (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (eqv.injective hh))))
        have := congrArg (fun e => e (bV g)) h
        simp [hcnt_b, Finsupp.single_eq_of_ne hne] at this
    · have hne : pV p ≠ bV g := fun hh => nomatch eqv.injective hh
      have := congrArg (fun e => e (bV g)) h
      simp [hcnt_b, Finsupp.single_eq_of_ne hne.symm] at this
  have hinv_p : ∀ m p, Good (m + Finsupp.single (pV p) 1) →
      ∃ v : Fin 5 → ℕ, Halts step (p, v) ∧ m = cntExp v := by
    intro m p hm
    rcases hm with h | ⟨g, v, _, h⟩ | ⟨p', v, hv, h⟩
    · have hne : fV ≠ pV p := fun hh => nomatch eqv.injective hh
      have := congrArg (fun e => e (pV p)) h
      simp [Finsupp.single_eq_of_ne hne.symm] at this
    · have hne : bV g ≠ pV p := fun hh => nomatch eqv.injective hh
      have := congrArg (fun e => e (pV p)) h
      simp [hcnt_p, Finsupp.single_eq_of_ne hne.symm] at this
    · by_cases hpp : p = p'
      · subst hpp
        exact ⟨v, hv, add_right_cancel (h.trans (add_comm _ _))⟩
      · have hne : pV p ≠ pV p' := fun hh => hpp (Sum.inl.inj (eqv.injective hh))
        have := congrArg (fun e => e (pV p)) h
        simp [hcnt_p, Finsupp.single_eq_of_ne hne] at this
  have hCgood : Cgen ≤ supportCon n Good := by
    rw [RingCon.ringConGen_le]
    rintro a b ⟨pair, hmem, rfl, rfl⟩
    have hcheck_le : ∀ u v, pair = leRelRep u v →
        (∀ m : Fin n →₀ ℕ,
          (∀ d ∈ (toMvPoly n v).support, Good (m + d)) →
          (∀ d ∈ (toMvPoly n u).support, Good (m + d))) →
        supportCon n Good (toMvPoly n pair.1) (toMvPoly n pair.2) := by
      intro u v hp h
      subst hp
      rw [leRelRep, toMvPoly_append, supportCon_le_iff]
      exact h
    simp only [rels, List.mem_append] at hmem
    rcases hmem with (hh | hg) | hr
    · -- haltRels
      simp only [haltRels, List.mem_flatMap, List.mem_filter] at hh
      obtain ⟨p, ⟨_, hp⟩, hcase⟩ := hh
      simp only [List.mem_cons, List.mem_map] at hcase
      rcases hcase with h1 | ⟨k, _, hk⟩
      · refine hcheck_le (sRep (pV p) 1) (sRep fV 1) h1 fun m hm d hd => ?_
        simp only [hsRep, M, support_monomial_one, Finset.mem_singleton] at hm hd
        have hm0 := hinv_f m (hm _ rfl)
        subst hm0; subst hd
        refine Or.inr (Or.inr ⟨p, fun _ => 0, ⟨1, by simp [stepIter, hhalt_none p _ hp]⟩, ?_⟩)
        simp [hcnt_zero]
      · refine hcheck_le (pRep (pV p) 1 (cV k) 1) (sRep (pV p) 1) hk.symm fun m hm d hd => ?_
        simp only [hsRep, hpRep, M, support_monomial_one, Finset.mem_singleton] at hm hd
        obtain ⟨v, _, rfl⟩ := hinv_p m p (hm _ rfl)
        subst hd
        refine Or.inr (Or.inr ⟨p, addReg v k 1, ⟨1, by simp [stepIter, hhalt_none p _ hp]⟩, ?_⟩)
        rw [hcnt_add, add_left_comm]
    · -- guardRels
      simp only [guardRels, List.mem_flatMap] at hg
      obtain ⟨g, _, hcase⟩ := hg
      simp only [List.mem_cons, List.mem_map, List.mem_filter] at hcase
      rcases hcase with h1 | ⟨k, ⟨_, hkg⟩, hk⟩
      · refine hcheck_le (sRep (bV g) 1) (sRep fV 1) h1 fun m hm d hd => ?_
        simp only [hsRep, M, support_monomial_one, Finset.mem_singleton] at hm hd
        have hm0 := hinv_f m (hm _ rfl)
        subst hm0; subst hd
        exact Or.inr (Or.inl ⟨g, fun _ => 0, rfl, by simp [hcnt_zero]⟩)
      · have hne : k ≠ g := of_decide_eq_true hkg
        refine hcheck_le (pRep (bV g) 1 (cV k) 1) (sRep (bV g) 1) hk.symm fun m hm d hd => ?_
        simp only [hsRep, hpRep, M, support_monomial_one, Finset.mem_singleton] at hm hd
        obtain ⟨v, hvg, rfl⟩ := hinv_b m g (hm _ rfl)
        subst hd
        refine Or.inr (Or.inl ⟨g, addReg v k 1, by simp [addReg, hne.symm, hvg], ?_⟩)
        rw [hcnt_add, add_left_comm]
    · -- ruleRel
      simp only [List.mem_map] at hr
      obtain ⟨r, hr_mem, hpair⟩ := hr
      have hrs := hsound r hr_mem
      cases hrg : r.guard with
      | none =>
        refine hcheck_le (pRep (pV r.src) 1 (cV r.subK) r.subAmt) (pRep (pV r.dst) 1 (cV r.addK) r.addAmt) (by simp [← hpair, ruleRel, hrg]) fun m hm d hd => ?_
        simp only [hpRep, M, support_monomial_one, Finset.mem_singleton] at hm hd
        have hmp : Good ((m + Finsupp.single (cV r.addK) r.addAmt) + Finsupp.single (pV r.dst) 1) :=
          by rw [add_right_comm, add_assoc]; exact hm _ rfl
        obtain ⟨v', ⟨t, ht⟩, hmv'⟩ := hinv_p _ r.dst hmp
        have hle : r.addAmt ≤ v' r.addK := by
          have := congrArg (fun e => e (cV r.addK)) hmv'
          simp [hcnt_apply_c] at this; omega
        let v₀ := subReg v' r.addK r.addAmt
        have hm_eq : m = cntExp v₀ :=
          add_right_cancel (hmv'.trans (hcnt_sub_add v' r.addK r.addAmt hle).symm)
        have hst := hrs v' hle (by simp [hrg])
        subst hd; rw [hm_eq]
        refine Or.inr (Or.inr ⟨r.src, addReg v₀ r.subK r.subAmt,
          ⟨t + 1, by rw [stepIter, hst]; exact ht⟩, ?_⟩)
        rw [hcnt_add, add_left_comm]
      | some g =>
        refine hcheck_le (pRep (pV r.src) 1 (cV r.subK) r.subAmt) (pRep (pV r.dst) 1 (cV r.addK) r.addAmt ++ sRep (bV g) 1) (by simp [← hpair, ruleRel, hrg]) fun m hm d hd => ?_
        simp only [toMvPoly_append, hpRep, hsRep, M, support_add_maxPlus, support_monomial_one,
          Finset.mem_union, Finset.mem_singleton] at hm hd
        have hmb := hm _ (Or.inr rfl)
        obtain ⟨v₀, hv₀g, rfl⟩ := hinv_b m g hmb
        have hmp : Good ((cntExp v₀ + Finsupp.single (cV r.addK) r.addAmt) +
            Finsupp.single (pV r.dst) 1) :=
          by rw [add_right_comm, add_assoc]; exact hm _ (Or.inl rfl)
        obtain ⟨v', ⟨t, ht⟩, hmv'⟩ := hinv_p _ r.dst hmp
        rw [← hcnt_add] at hmv'
        have hv' : v' = addReg v₀ r.addK r.addAmt := hcnt_inj hmv'.symm
        subst hv'
        have hle : r.addAmt ≤ addReg v₀ r.addK r.addAmt r.addK := by simp [addReg]
        have hsub_eq : subReg (addReg v₀ r.addK r.addAmt) r.addK r.addAmt = v₀ :=
          subReg_addReg_cancel v₀ r.addK r.addAmt
        have hst := hrs (addReg v₀ r.addK r.addAmt) hle (by
          intro g' hg'; rw [hrg] at hg'; cases hg'; rw [hsub_eq]; exact hv₀g)
        rw [hsub_eq] at hst
        subst hd
        refine Or.inr (Or.inr ⟨r.src, addReg v₀ r.subK r.subAmt,
          ⟨t + 1, by rw [stepIter, hst]; exact ht⟩, ?_⟩)
        rw [hcnt_add, add_left_comm]
  -- Conclude equivalence for each `x : ℕ`
  intro x
  let vx : Fin 5 → ℕ := Function.update (fun _ => 0) 0 x
  have hvx : cntExp vx = Finsupp.single (cV 0) x := by
    simpa [vx, addReg, hcnt_zero] using hcnt_add (fun _ => 0) 0 x
  have hlhs_poly : toMvPoly n
      [monoRep n (mkPairFun (pV p₀) 1 (cV 0) x), monoRep n (mkSingleFun fV 1)] =
      M (Finsupp.single (pV p₀) 1 + cntExp vx) + M (Finsupp.single fV 1) := by
    simp [toMvPoly, termToMvPoly_monoRep, symm_mkPair, symm_mkSingle, hvx, M]
  have hrhs_poly : toMvPoly n [monoRep n (mkSingleFun fV 1)] = M (Finsupp.single fV 1) :=
    hsRep fV 1
  simp only [InGeneratedCongruence]
  change Halts step (p₀, vx) ↔ Cgen _ _
  rw [hlhs_poly, hrhs_poly]
  constructor
  · rintro ⟨t, ht⟩; exact hfwd t p₀ vx ht
  · intro hcon
    have hsc := (hCgood hcon) 0
    simp only [support_add_maxPlus, M, support_monomial_one, Finset.mem_union,
      Finset.mem_singleton, zero_add] at hsc
    have hgood : Good (Finsupp.single (pV p₀) 1 + cntExp vx) :=
      (hsc.mpr fun d hd => by subst hd; exact Or.inl rfl) _ (Or.inl rfl)
    rw [add_comm] at hgood
    obtain ⟨v', hv', heq⟩ := hinv_p (cntExp vx) p₀ hgood
    cases hcnt_inj heq
    exact hv'

end MaxPlusEncoding

lemma list_ofFn_mkPair_computable (n : ℕ) (iP iC : Fin n) :
    Computable (fun x : ℕ => List.ofFn (mkPairFun iP 1 iC x)) := by
  suffices ∀ l : List (Fin n),
      Computable (fun x : ℕ => l.map (fun j => mkPairFun iP 1 iC x j)) by
    simpa [List.ofFn_eq_map] using this (List.finRange n)
  intro l
  induction l with
  | nil => exact Computable.const []
  | cons j js ih =>
    have hhead : Computable (fun x : ℕ => mkPairFun iP 1 iC x j) := by
      unfold mkPairFun
      by_cases h1 : j = iP
      · by_cases h2 : j = iC
        · simp only [if_pos h1, if_pos h2]
          exact Primrec.nat_add.to_comp.comp (Computable.const 1) Computable.id
        · simp only [if_pos h1, if_neg h2, add_zero]
          exact Computable.const 1
      · by_cases h2 : j = iC
        · simp only [if_neg h1, if_pos h2, zero_add]
          exact Computable.id
        · simp only [if_neg h1, if_neg h2, add_zero]
          exact Computable.const 0
    exact Computable.list_cons.comp hhead ih

theorem not_computablePred_inGeneratedCongruence :
    ¬ ComputablePred InGeneratedCongruence := by
  intro hdec
  obtain ⟨Q, hfinQ, hdecQ, op, q₀, hQ⟩ := exists_undecidable_stack_machine
  let _ : Fintype Q := hfinQ
  let _ : DecidableEq Q := hdecQ
  let P := CntState Q
  let allRules : List (CntRule P) := Finset.univ.toList.flatMap (rulesFor op)
  have hhalt_none : ∀ p v, isHaltState op p = true → cntStep op (p, v) = none := by
    intro p v hp
    cases p <;> simp [isHaltState] at hp
    case main q => cases hq : op q <;> simp [hq] at hp; simp [cntStep, hq]
  have hnone_halt : ∀ p v, cntStep op (p, v) = none → isHaltState op p = true := by
    intro p v hn
    cases p with
    | main q => cases hq : op q <;> simp [cntStep, hq, isHaltState] at hn ⊢
    | pushMul k a q' => by_cases h : v (cIdx k) = 0 <;> simp [cntStep, h] at hn
    | pushBack k a q' => by_cases h : v tmpIdx = 0 <;> simp [cntStep, h] at hn
    | popDiv k qe qs =>
      by_cases h0 : v (cIdx k) = 0 <;> by_cases h1 : v (cIdx k) = 1 <;>
        by_cases h2 : v (cIdx k) = 2 <;> by_cases h3 : v (cIdx k) = 3 <;>
        by_cases h4 : v (cIdx k) = 4 <;> simp [cntStep, h0, h1, h2, h3, h4] at hn
    | popEmpty qe => by_cases h : v tmpIdx = 0 <;> simp [cntStep, h] at hn
    | popBack k q' => by_cases h : v tmpIdx = 0 <;> simp [cntStep, h] at hn
  have hsound : ∀ r ∈ allRules, RuleSound (cntStep op) r := by
    intro r hr
    rw [List.mem_flatMap] at hr
    obtain ⟨p, _, hrp⟩ := hr
    exact rulesFor_sound op p r hrp
  have hcomp : ∀ p v p' v', cntStep op (p, v) = some (p', v') → (p ≠ p' ∨ v ≠ v') →
      ∃ r ∈ allRules, r.src = p ∧ r.dst = p' ∧ r.subAmt ≤ v r.subK ∧
        let v₀ := subReg v r.subK r.subAmt
        (∀ g, r.guard = some g → v₀ g = 0) ∧ v' = addReg v₀ r.addK r.addAmt := by
    intro p v p' v' hs hdiff
    obtain ⟨r, hrp, hrest⟩ := rulesFor_complete op p v p' v' hs hdiff
    exact ⟨r, List.mem_flatMap.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_univ p), hrp⟩, hrest⟩
  obtain ⟨n, rels, iP, iC, iF, hiff⟩ :=
    cnt_halts_iff_inGeneratedCongruence (cntStep op) allRules (isHaltState op)
      hhalt_none hnone_halt hsound hcomp (.main q₀)
  let queryOfNat (x : ℕ) : CongruenceQuery :=
    (n, rels, [monoRep n (mkPairFun iP 1 iC x), monoRep n (mkSingleFun iF 1)],
      [monoRep n (mkSingleFun iF 1)])
  have hq_comp : Computable queryOfNat := by
    have hmono : Computable (fun x : ℕ => monoRep n (mkPairFun iP 1 iC x)) :=
      Computable.pair (list_ofFn_mkPair_computable n iP iC) (Computable.const (0 : ℚ))
    have hlhs : Computable (fun x : ℕ =>
        [monoRep n (mkPairFun iP 1 iC x), monoRep n (mkSingleFun iF 1)]) :=
      Computable.list_cons.comp hmono (Computable.const [monoRep n (mkSingleFun iF 1)])
    exact Computable.pair (Computable.const n)
      (Computable.pair (Computable.const rels)
        (Computable.pair hlhs (Computable.const [monoRep n (mkSingleFun iF 1)])))
  let fullQuery (c : Nat.Partrec.Code) : CongruenceQuery :=
    queryOfNat (encInput (Encodable.encode c))
  have hfull_comp : Computable fullQuery :=
    hq_comp.comp (encInput_computable.comp Computable.encode)
  obtain ⟨decideFn, hdec_comp, hdec_eq⟩ := ComputablePred.computable_iff.mp hdec
  have hhalt_pred : ComputablePred (fun c : Nat.Partrec.Code => (c.eval 0).Dom) := by
    rw [ComputablePred.computable_iff]
    refine ⟨fun c => decideFn (fullQuery c), hdec_comp.comp hfull_comp, ?_⟩
    funext c
    apply propext
    rw [hQ c, stack_halts_iff_cnt_halts]
    have hstk : encStacks (fun k =>
        if k = 0 then (Turing.PartrecToTM2.trList [Encodable.encode c]).map gEquiv else []) =
        Function.update (fun _ => 0) 0 (encInput (Encodable.encode c)) := by
      have htr := encodeStack_trList_singleton (Encodable.encode c)
      ext i
      fin_cases i
      · simpa [encStacks] using htr
      · rfl
      · rfl
      · rfl
      · rfl
    rw [hstk, hiff (encInput (Encodable.encode c))]
    exact Iff.of_eq (congrFun hdec_eq (fullQuery c))
  exact ComputablePred.halting_problem 0 hhalt_pred

end Mo97578Proof


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_97578.main) :=
  Mo97578Proof.not_computablePred_inGeneratedCongruence
