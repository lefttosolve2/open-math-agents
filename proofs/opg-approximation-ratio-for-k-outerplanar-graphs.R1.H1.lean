import OMAReductions.R_opg_approximation_ratio_for_k_outerplanar_graphs_R1

-- Credit: @vincentkoc
/-!
A factor-two algorithm for maximum edge-disjoint demand routing at treewidth at
most one, with a polynomial-time Mathlib TM2 for the specified binary encoding.

A width-one decomposition gives a leaf elimination order. Orienting edges by
that order makes each path climb to a unique maximum and then descend. Process
demands in increasing order of that maximum. Any later path conflicting with
a selected path uses one of its two edges at the maximum, so at most two
edge-disjoint comparison paths can be charged there.

The finite algorithm peels vertices, enumerates pairs of parent-chain lengths
at each demand, validates and orders the resulting paths, and greedily packs
them. Explicit polynomial-time machines decode and encode the original words.

Garg, Vazirani and Yannakakis give a stronger, exact classical algorithm for
unit-capacity trees in Theorem 4.1 of "Primal-dual approximation algorithms
for integral flow and multicut in trees", Algorithmica 18 (1997), 3–20.
https://cedric.cnam.fr/~bentzc/Files/GVY_1997_Algo.pdf#page=8

The public statement is by @AkiRA-COM-FP and the H1 reduction by @jsk1004ha.
The Apache-2.0 four-stack fragments, polynomial closure proofs, and word
encodings are adapted from the ToTuring library by Anthropic, PBC:
https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/eth/proof/machines/ToTuring
The composition and pairing constructions credit Joshua Tan and PiPyPi below.
-/

/-
SPDX-License-Identifier: Apache-2.0
Composition proof by Joshua Tan. Adapted from Comp.lean at
https://github.com/JoshuaTan42/millennium-cook-levin/blob/879c4835640119ad009abeb62ebd7a96f87eb9e8/Comp.lean
The host port uses Mathlib directly, adjusts dependent rewrites for Lean 4.33.1,
and omits the independent Millennium statement adapter.
-/

/-!
# Composition of polynomial-time two-stack Turing machines

The machine runs the first program, transfers its output to the second input stack
using two reversals, and runs the second program.
-/

namespace PvsNP.Comp

open Turing StateTransition Function

local instance (M : FinTM2) : Fintype M.K := M.kFin
local instance (M : FinTM2) : Fintype M.Λ := M.ΛFin
local instance (M : FinTM2) : Fintype M.σ := M.σFin
local instance (M : FinTM2) : Fintype (M.Γ M.k₀) := M.Γk₀Fin

variable (M₁ M₂ : FinTM2)

/-- Stack indices of the composite machine: `M₁`'s stacks, `M₂`'s stacks, one scratch stack. -/
abbrev CK := M₁.K ⊕ M₂.K ⊕ Unit

/-- `M₂`'s input alphabet, used for the scratch stack and for symbols held in the control. -/
abbrev X := M₂.Γ M₂.k₀

/-- Stack alphabets of the composite machine. -/
abbrev CΓ : CK M₁ M₂ → Type
  | .inl k => M₁.Γ k
  | .inr (.inl k) => M₂.Γ k
  | .inr (.inr _) => X M₂

/-- Labels: `M₁`'s, `M₂`'s, and the two copy loops (`none` = pop, `some x` = push `x`). -/
abbrev CΛ := M₁.Λ ⊕ M₂.Λ ⊕ (Option (X M₂) ⊕ Option (X M₂))

/-- States: `M₁`'s state, `M₂`'s state, and the symbol just popped by a copy loop. -/
abbrev Cσ := M₁.σ × M₂.σ × Option (X M₂)

/-- Label: pop from `M₁`'s output stack. -/
abbrev pop1 : CΛ M₁ M₂ := .inr (.inr (.inl none))
/-- Label: push `x` on the scratch stack. -/
abbrev push1 (x : X M₂) : CΛ M₁ M₂ := .inr (.inr (.inl (some x)))
/-- Label: pop from the scratch stack. -/
abbrev pop2 : CΛ M₁ M₂ := .inr (.inr (.inr none))
/-- Label: push `x` on `M₂`'s input stack. -/
abbrev push2 (x : X M₂) : CΛ M₁ M₂ := .inr (.inr (.inr (some x)))

/-- The scratch stack index. -/
abbrev tmp : CK M₁ M₂ := .inr (.inr ())

/-- Lift a statement of `M₁`; halting jumps to the first copy loop instead. -/
def lift₁ : TM2.Stmt M₁.Γ M₁.Λ M₁.σ → TM2.Stmt (CΓ M₁ M₂) (CΛ M₁ M₂) (Cσ M₁ M₂)
  | .push k f q => .push (.inl k) (fun s => f s.1) (lift₁ q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (lift₁ q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (lift₁ q)
  | .load a q => .load (fun s => (a s.1, s.2)) (lift₁ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (lift₁ q₁) (lift₁ q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => pop1 M₁ M₂)

/-- Lift a statement of `M₂`; halting halts. -/
def lift₂ : TM2.Stmt M₂.Γ M₂.Λ M₂.σ → TM2.Stmt (CΓ M₁ M₂) (CΛ M₁ M₂) (Cσ M₁ M₂)
  | .push k f q => .push (.inr (.inl k)) (fun s => f s.2.1) (lift₂ q)
  | .peek k f q => .peek (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (lift₂ q)
  | .pop k f q => .pop (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (lift₂ q)
  | .load a q => .load (fun s => (s.1, a s.2.1, s.2.2)) (lift₂ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (lift₂ q₁) (lift₂ q₂)
  | .goto f => .goto (fun s => .inr (.inl (f s.2.1)))
  | .halt => .halt

variable (φ : M₁.Γ M₁.k₁ → X M₂)

/-- The composite program. `φ` translates `M₁`'s output symbols into `M₂`'s input symbols. -/
def prog : CΛ M₁ M₂ → TM2.Stmt (CΓ M₁ M₂) (CΛ M₁ M₂) (Cσ M₁ M₂)
  | .inl l => lift₁ M₁ M₂ (M₁.m l)
  | .inr (.inl l) => lift₂ M₁ M₂ (M₂.m l)
  | .inr (.inr (.inl none)) =>
      .pop (.inl M₁.k₁) (fun s o => (s.1, s.2.1, o.map φ))
        (.goto fun s => match s.2.2 with
          | some x => push1 M₁ M₂ x
          | none => pop2 M₁ M₂)
  | .inr (.inr (.inl (some x))) =>
      .push (tmp M₁ M₂) (fun _ => x) (.goto fun _ => pop1 M₁ M₂)
  | .inr (.inr (.inr none)) =>
      .pop (tmp M₁ M₂) (fun s o => (s.1, s.2.1, o))
        (.goto fun s => match s.2.2 with
          | some x => push2 M₁ M₂ x
          | none => .inr (.inl M₂.main))
  | .inr (.inr (.inr (some x))) =>
      .push (.inr (.inl M₂.k₀)) (fun _ => x) (.goto fun _ => pop2 M₁ M₂)

/-- The composite machine. -/
noncomputable def compTM : FinTM2 where
  K := CK M₁ M₂
  k₀ := .inl M₁.k₀
  k₁ := .inr (.inl M₂.k₁)
  Γ := CΓ M₁ M₂
  Λ := CΛ M₁ M₂
  main := .inl M₁.main
  σ := Cσ M₁ M₂
  initialState := (M₁.initialState, M₂.initialState, none)
  Γk₀Fin := M₁.Γk₀Fin
  m := prog M₁ M₂ φ

/-! ### Stacks of the composite machine -/

/-- Assemble composite stacks from `M₁`'s stacks, `M₂`'s stacks and the scratch stack. -/
def mkStk (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂)) :
    ∀ k : CK M₁ M₂, List (CΓ M₁ M₂ k)
  | .inl k => S₁ k
  | .inr (.inl k) => S₂ k
  | .inr (.inr _) => t

variable {M₁ M₂}

theorem update_mkStk_inl (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂))
    (k : M₁.K) (x : List (M₁.Γ k)) :
    update (mkStk M₁ M₂ S₁ S₂ t) (.inl k) x = mkStk M₁ M₂ (update S₁ k x) S₂ t := by
  funext k'
  rcases k' with k' | k' | u
  · by_cases h : k' = k
    · subst h; simp [mkStk]
    · rw [update_of_ne (by simpa using h)]; exact (update_of_ne h _ _).symm
  · rw [update_of_ne (by simp)]; rfl
  · rw [update_of_ne (by simp)]; rfl

theorem update_mkStk_inr (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂))
    (k : M₂.K) (x : List (M₂.Γ k)) :
    update (mkStk M₁ M₂ S₁ S₂ t) (.inr (.inl k)) x = mkStk M₁ M₂ S₁ (update S₂ k x) t := by
  funext k'
  rcases k' with k' | k' | u
  · rw [update_of_ne (by simp)]; rfl
  · by_cases h : k' = k
    · subst h; simp [mkStk]
    · rw [update_of_ne (by simpa using h)]; exact (update_of_ne h _ _).symm
  · rw [update_of_ne (by simp)]; rfl

theorem update_mkStk_tmp (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂))
    (x : List (X M₂)) :
    update (mkStk M₁ M₂ S₁ S₂ t) (tmp M₁ M₂) x = mkStk M₁ M₂ S₁ S₂ x := by
  funext k'
  rcases k' with k' | k' | ⟨⟩
  · rw [update_of_ne (by simp)]; rfl
  · rw [update_of_ne (by simp)]; rfl
  · simp [mkStk]

/-! ### Simulating one statement of `M₁` or `M₂` -/

/-- Composite label of a (possibly halted) `M₁` label: halting becomes the first copy loop. -/
def lab₁ : Option M₁.Λ → CΛ M₁ M₂
  | some l => .inl l
  | none => pop1 M₁ M₂

theorem stepAux_lift₁ (q : TM2.Stmt M₁.Γ M₁.Λ M₁.σ) (v : M₁.σ) (S₁ : ∀ k, List (M₁.Γ k))
    (v₂ : M₂.σ) (o : Option (X M₂)) (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂)) :
    TM2.stepAux (lift₁ M₁ M₂ q) (v, v₂, o) (mkStk M₁ M₂ S₁ S₂ t) =
      ⟨some (lab₁ (TM2.stepAux q v S₁).l), ((TM2.stepAux q v S₁).var, v₂, o),
        mkStk M₁ M₂ (TM2.stepAux q v S₁).stk S₂ t⟩ := by
  induction q generalizing v S₁ with
  | push k f q ih =>
      simp only [lift₁, TM2.stepAux]
      rw [show mkStk M₁ M₂ S₁ S₂ t (.inl k) = S₁ k from rfl, update_mkStk_inl, ih]
  | peek k f q ih =>
      simp only [lift₁, TM2.stepAux]
      exact ih _ _
  | pop k f q ih =>
      simp only [lift₁, TM2.stepAux]
      rw [show mkStk M₁ M₂ S₁ S₂ t (.inl k) = S₁ k from rfl, update_mkStk_inl, ih]
  | load a q ih =>
      simp only [lift₁, TM2.stepAux]
      exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [lift₁, TM2.stepAux]
      cases f v <;> simp [ih₁, ih₂]
  | goto f => simp [lift₁, TM2.stepAux, lab₁]
  | halt => simp [lift₁, TM2.stepAux, lab₁]

theorem stepAux_lift₂ (q : TM2.Stmt M₂.Γ M₂.Λ M₂.σ) (v : M₂.σ) (S₂ : ∀ k, List (M₂.Γ k))
    (v₁ : M₁.σ) (o : Option (X M₂)) (S₁ : ∀ k, List (M₁.Γ k)) (t : List (X M₂)) :
    TM2.stepAux (lift₂ M₁ M₂ q) (v₁, v, o) (mkStk M₁ M₂ S₁ S₂ t) =
      ⟨(TM2.stepAux q v S₂).l.map (fun l => .inr (.inl l)), (v₁, (TM2.stepAux q v S₂).var, o),
        mkStk M₁ M₂ S₁ (TM2.stepAux q v S₂).stk t⟩ := by
  induction q generalizing v S₂ with
  | push k f q ih =>
      simp only [lift₂, TM2.stepAux]
      rw [show mkStk M₁ M₂ S₁ S₂ t (.inr (.inl k)) = S₂ k from rfl, update_mkStk_inr, ih]
  | peek k f q ih =>
      simp only [lift₂, TM2.stepAux]
      exact ih _ _
  | pop k f q ih =>
      simp only [lift₂, TM2.stepAux]
      rw [show mkStk M₁ M₂ S₁ S₂ t (.inr (.inl k)) = S₂ k from rfl, update_mkStk_inr, ih]
  | load a q ih =>
      simp only [lift₂, TM2.stepAux]
      exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [lift₂, TM2.stepAux]
      cases f v <;> simp [ih₁, ih₂]
  | goto f => simp [lift₂, TM2.stepAux]
  | halt => simp [lift₂, TM2.stepAux]

/-! ### Phase embeddings and one-step simulation -/

/-- Composite configuration while running `M₁` (all other stacks empty). -/
def emb₁ (c : TM2.Cfg M₁.Γ M₁.Λ M₁.σ) : TM2.Cfg (CΓ M₁ M₂) (CΛ M₁ M₂) (Cσ M₁ M₂) :=
  ⟨some (lab₁ c.l), (c.var, M₂.initialState, none), mkStk M₁ M₂ c.stk (fun _ => []) []⟩

/-- Composite configuration while running `M₂` (all other stacks empty). -/
def emb₂ (c : TM2.Cfg M₂.Γ M₂.Λ M₂.σ) : TM2.Cfg (CΓ M₁ M₂) (CΛ M₁ M₂) (Cσ M₁ M₂) :=
  ⟨c.l.map (fun l => .inr (.inl l)), (M₁.initialState, c.var, none),
    mkStk M₁ M₂ (fun _ => []) c.stk []⟩

theorem step_emb₁ {c c' : TM2.Cfg M₁.Γ M₁.Λ M₁.σ} (h : TM2.step M₁.m c = some c') :
    TM2.step (prog M₁ M₂ φ) (emb₁ c) = some (emb₁ c') := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [TM2.step] at h
  · simp only [TM2.step, Option.some.injEq] at h
    subst h
    simp only [emb₁, lab₁, TM2.step, prog]
    rw [stepAux_lift₁]
    rfl

theorem step_emb₂ {c c' : TM2.Cfg M₂.Γ M₂.Λ M₂.σ} (h : TM2.step M₂.m c = some c') :
    TM2.step (prog M₁ M₂ φ) (emb₂ c) = some (emb₂ c') := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [TM2.step] at h
  · simp only [TM2.step, Option.some.injEq] at h
    subst h
    simp only [emb₂, Option.map_some, TM2.step, prog]
    rw [stepAux_lift₂]

/-! ### Iterating the step function -/

theorem iter_none {σ : Type} (f : σ → Option σ) (n : ℕ) : (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply]; exact ih

theorem iter_step {σ : Type} {f : σ → Option σ} {c c' : σ} (h : f c = some c') (n : ℕ) :
    (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some c') := by
  rw [iterate_succ_apply]
  change (flip bind f)^[n] (f c) = _
  rw [h]

/-- A step-respecting embedding transports runs. Halted configurations are absorbing, so every
intermediate configuration of a run that ends in `some d` is live. -/
theorem iter_sim {α β : Type} {f : α → Option α} {g : β → Option β} (e : α → β)
    (H : ∀ c c', f c = some c' → g (e c) = some (e c')) :
    ∀ (n : ℕ) (c d : α), (flip bind f)^[n] (some c) = some d →
      (flip bind g)^[n] (some (e c)) = some (e d) := by
  intro n
  induction n with
  | zero =>
      intro c d h
      simp only [iterate_zero, id, Option.some.injEq] at h ⊢
      rw [h]
  | succ n ih =>
      intro c d h
      rw [iterate_succ_apply] at h
      change (flip bind f)^[n] (f c) = some d at h
      cases hc : f c with
      | none => rw [hc, iter_none] at h; cases h
      | some c' =>
          rw [hc] at h
          rw [iter_step (H c c' hc)]
          exact ih c' d h

/-! ### The copy loops -/

section copy

variable (v₁ : M₁.σ) (v₂ : M₂.σ) (o : Option (X M₂)) (S₁ : ∀ k, List (M₁.Γ k))
  (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂))

theorem step_pop1_cons (y : M₁.Γ M₁.k₁) (ys : List (M₁.Γ M₁.k₁)) (hy : S₁ M₁.k₁ = y :: ys) :
    TM2.step (prog M₁ M₂ φ) ⟨some (pop1 M₁ M₂), (v₁, v₂, o), mkStk M₁ M₂ S₁ S₂ t⟩ =
      some ⟨some (push1 M₁ M₂ (φ y)), (v₁, v₂, some (φ y)),
        mkStk M₁ M₂ (update S₁ M₁.k₁ ys) S₂ t⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, hy, update_mkStk_inl]

theorem step_pop1_nil (hy : S₁ M₁.k₁ = []) :
    TM2.step (prog M₁ M₂ φ) ⟨some (pop1 M₁ M₂), (v₁, v₂, o), mkStk M₁ M₂ S₁ S₂ t⟩ =
      some ⟨some (pop2 M₁ M₂), (v₁, v₂, none), mkStk M₁ M₂ (update S₁ M₁.k₁ []) S₂ t⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, hy, update_mkStk_inl]

theorem step_push1 (x : X M₂) (s : Cσ M₁ M₂) :
    TM2.step (prog M₁ M₂ φ) ⟨some (push1 M₁ M₂ x), s, mkStk M₁ M₂ S₁ S₂ t⟩ =
      some ⟨some (pop1 M₁ M₂), s, mkStk M₁ M₂ S₁ S₂ (x :: t)⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, update_mkStk_tmp]

theorem step_pop2_cons (x : X M₂) :
    TM2.step (prog M₁ M₂ φ) ⟨some (pop2 M₁ M₂), (v₁, v₂, o), mkStk M₁ M₂ S₁ S₂ (x :: t)⟩ =
      some ⟨some (push2 M₁ M₂ x), (v₁, v₂, some x), mkStk M₁ M₂ S₁ S₂ t⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, update_mkStk_tmp]

theorem step_pop2_nil :
    TM2.step (prog M₁ M₂ φ) ⟨some (pop2 M₁ M₂), (v₁, v₂, o), mkStk M₁ M₂ S₁ S₂ []⟩ =
      some ⟨some (.inr (.inl M₂.main)), (v₁, v₂, none), mkStk M₁ M₂ S₁ S₂ []⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, update_mkStk_tmp]

theorem step_push2 (x : X M₂) (s : Cσ M₁ M₂) :
    TM2.step (prog M₁ M₂ φ) ⟨some (push2 M₁ M₂ x), s, mkStk M₁ M₂ S₁ S₂ t⟩ =
      some ⟨some (pop2 M₁ M₂), s, mkStk M₁ M₂ S₁ (update S₂ M₂.k₀ (x :: S₂ M₂.k₀)) t⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, update_mkStk_inr]

end copy

/-- First copy loop: move `M₁`'s output onto the scratch stack (reversing it). -/
theorem copy₁ (ys : List (M₁.Γ M₁.k₁)) (v₁ : M₁.σ) (v₂ : M₂.σ) (o : Option (X M₂))
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂))
    (hy : S₁ M₁.k₁ = ys) :
    (flip bind (TM2.step (prog M₁ M₂ φ)))^[2 * ys.length + 1]
        (some ⟨some (pop1 M₁ M₂), (v₁, v₂, o), mkStk M₁ M₂ S₁ S₂ t⟩) =
      some ⟨some (pop2 M₁ M₂), (v₁, v₂, none),
        mkStk M₁ M₂ (update S₁ M₁.k₁ []) S₂ ((ys.map φ).reverse ++ t)⟩ := by
  induction ys generalizing o S₁ t with
  | nil =>
      rw [List.length_nil, Nat.mul_zero, iter_step (step_pop1_nil φ v₁ v₂ o S₁ S₂ t hy)]
      simp
  | cons y ys ih =>
      rw [show 2 * (y :: ys).length + 1 = (2 * ys.length + 1) + 1 + 1 by simp; ring,
        iter_step (step_pop1_cons φ v₁ v₂ o S₁ S₂ t y ys hy), iter_step (step_push1 φ _ _ _ _ _),
        ih _ _ _ (update_self _ _ _)]
      simp [update_idem]

/-- Second copy loop: move the scratch stack onto `M₂`'s input stack (reversing it back). -/
theorem copy₂ (t : List (X M₂)) (v₁ : M₁.σ) (v₂ : M₂.σ) (o : Option (X M₂))
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    (flip bind (TM2.step (prog M₁ M₂ φ)))^[2 * t.length + 1]
        (some ⟨some (pop2 M₁ M₂), (v₁, v₂, o), mkStk M₁ M₂ S₁ S₂ t⟩) =
      some ⟨some (.inr (.inl M₂.main)), (v₁, v₂, none),
        mkStk M₁ M₂ S₁ (update S₂ M₂.k₀ (t.reverse ++ S₂ M₂.k₀)) []⟩ := by
  induction t generalizing o S₂ with
  | nil =>
      rw [List.length_nil, Nat.mul_zero, iter_step (step_pop2_nil φ v₁ v₂ o S₁ S₂)]
      simp
  | cons x t ih =>
      rw [show 2 * (x :: t).length + 1 = (2 * t.length + 1) + 1 + 1 by simp; ring,
        iter_step (step_pop2_cons φ v₁ v₂ o S₁ S₂ t x), iter_step (step_push2 φ _ _ _ _ _), ih]
      simp [update_idem]

/-! ### Output length is bounded by input length plus pushes -/

section length

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- Number of `push` nodes in a statement tree: an upper bound on pushes per step. -/
def pushes : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q₁ q₂ => pushes q₁ + pushes q₂
  | .goto _ => 0
  | .halt => 0

theorem length_stepAux (k : K) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + pushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
      simp only [TM2.stepAux, pushes]
      refine (ih _ _).trans ?_
      by_cases h : k = k'
      · subst h; simp; omega
      · simp [update_of_ne h]
  | peek k' f q ih => exact ih _ _
  | pop k' f q ih =>
      simp only [TM2.stepAux, pushes]
      refine (ih _ _).trans ?_
      by_cases h : k = k'
      · subst h; simp
      · simp [update_of_ne h]
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [TM2.stepAux, pushes]
      cases f v
      · exact (ih₂ v S).trans (by omega)
      · exact (ih₁ v S).trans (by omega)
  | goto f => simp [TM2.stepAux]
  | halt => simp [TM2.stepAux]

end length

/-- Per-step push budget of a machine. -/
noncomputable def pushBound (M : FinTM2) : ℕ := ∑ l, pushes (M.m l)

theorem length_step (M : FinTM2) (k : M.K) {c c' : M.Cfg} (h : M.step c = some c') :
    (c'.stk k).length ≤ (c.stk k).length + pushBound M := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · simp only [FinTM2.step, TM2.step] at h
    rw [← Option.some.inj h]
    have hl : pushes (M.m l) ≤ pushBound M :=
      Finset.single_le_sum (f := fun l => pushes (M.m l)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)
    exact (length_stepAux k _ v S).trans (Nat.add_le_add_left hl _)

theorem length_iter (M : FinTM2) (k : M.K) :
    ∀ (n : ℕ) (c d : M.Cfg), (flip bind M.step)^[n] (some c) = some d →
      (d.stk k).length ≤ (c.stk k).length + pushBound M * n := by
  intro n
  induction n with
  | zero =>
      intro c d h
      simp only [iterate_zero, id, Option.some.injEq] at h
      subst h; simp
  | succ n ih =>
      intro c d h
      rw [iterate_succ_apply] at h
      change (flip bind M.step)^[n] (M.step c) = some d at h
      cases hc : M.step c with
      | none => rw [hc, iter_none] at h; cases h
      | some c' =>
          rw [hc] at h
          have h₁ := ih c' d h
          have h₂ := length_step M k hc
          rw [Nat.mul_succ]
          omega

/-! ### Monotonicity of `Polynomial ℕ` evaluation -/

theorem eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; omega
  | monomial n c =>
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h n)

/-! ### Initial and halting configurations -/

theorem initList_stk_length_le (M : FinTM2) (l : List (M.Γ M.k₀)) (k : M.K) :
    ((initList M l).stk k).length ≤ l.length := by
  by_cases h : k = M.k₀
  · subst h; simp [initList]
  · simp [initList, h]

theorem haltList_stk_self (M : FinTM2) (l : List (M.Γ M.k₁)) : (haltList M l).stk M.k₁ = l := by
  simp [haltList]

theorem update_haltList_stk (M : FinTM2) (l : List (M.Γ M.k₁)) :
    update (haltList M l).stk M.k₁ [] = fun _ => [] := by
  funext k
  by_cases h : k = M.k₁
  · subst h; simp
  · simp [haltList, h]

theorem update_nil_eq_initList (M : FinTM2) (l : List (M.Γ M.k₀)) :
    update (fun _ => []) M.k₀ l = (initList M l).stk := by
  funext k
  by_cases h : k = M.k₀
  · subst h; simp [initList]
  · simp [initList, h]

theorem initList_compTM (l : List (M₁.Γ M₁.k₀)) :
    initList (compTM M₁ M₂ φ) l = emb₁ (initList M₁ l) := by
  simp only [initList, emb₁, lab₁]
  congr 1
  funext k
  rcases k with k | k | u
  · by_cases h : k = M₁.k₀
    · subst h; simp [mkStk, compTM]; rfl
    · simp [mkStk, compTM, h]
  · simp [mkStk, compTM]
  · simp [mkStk, compTM]

theorem haltList_compTM (l : List (M₂.Γ M₂.k₁)) :
    haltList (compTM M₁ M₂ φ) l = emb₂ (haltList M₂ l) := by
  simp only [haltList, emb₂, Option.map_none]
  congr 1
  funext k
  rcases k with k | k | u
  · simp [mkStk, compTM]
  · by_cases h : k = M₂.k₁
    · subst h; simp [mkStk, compTM]; rfl
    · simp [mkStk, compTM, h]
  · simp [mkStk, compTM]

/-! ### The composition theorem -/

section main

variable {α β γ αΓ βΓ γΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {eγ : γ → List γΓ}
  {f : α → β} {g : β → γ}

/-- Symbol translation from `M₁`'s output alphabet to `M₂`'s input alphabet. -/
def glue (h₁ : TM2ComputableInPolyTime eα eβ f) (h₂ : TM2ComputableInPolyTime eβ eγ g) :
    h₁.tm.Γ h₁.tm.k₁ → X h₂.tm :=
  fun y => h₂.inputAlphabet.symm (h₁.outputAlphabet y)

/-- `n + c·p₁(n)`: a bound on the length of the intermediate string. -/
noncomputable def midPoly (h₁ : TM2ComputableInPolyTime eα eβ f) : Polynomial ℕ :=
  Polynomial.X + Polynomial.C (pushBound h₁.tm) * h₁.time

/-- Time bound of the composite machine: `p₁ + 4·(X + c·p₁) + 2 + p₂ ∘ (X + c·p₁)`
(two copy loops of `2m + 1` steps each, with `m ≤ n + c·p₁(n)`). -/
noncomputable def compTime (h₁ : TM2ComputableInPolyTime eα eβ f)
    (h₂ : TM2ComputableInPolyTime eβ eγ g) : Polynomial ℕ :=
  h₁.time + Polynomial.C 4 * midPoly h₁ + Polynomial.C 2 + h₂.time.comp (midPoly h₁)

/-- The composite machine computes `g ∘ f` within `compTime`. -/
noncomputable def compOutputs (h₁ : TM2ComputableInPolyTime eα eβ f)
    (h₂ : TM2ComputableInPolyTime eβ eγ g) (a : α) :
    TM2OutputsInTime (compTM h₁.tm h₂.tm (glue h₁ h₂))
      (List.map h₁.inputAlphabet.invFun (eα a))
      (some (List.map h₂.outputAlphabet.invFun (eγ (g (f a)))))
      ((compTime h₁ h₂).eval (eα a).length) := by
  let φ := glue h₁ h₂
  let inp := List.map h₁.inputAlphabet.invFun (eα a)
  let L := List.map h₁.outputAlphabet.invFun (eβ (f a))
  let inp₂ := List.map h₂.inputAlphabet.invFun (eβ (f a))
  let out := List.map h₂.outputAlphabet.invFun (eγ (g (f a)))
  obtain ⟨⟨s₁, e₁⟩, hs₁⟩ := h₁.outputsFun a
  obtain ⟨⟨s₂, e₂⟩, hs₂⟩ := h₂.outputsFun (f a)
  change (flip bind h₁.tm.step)^[s₁] (some (initList h₁.tm inp)) =
      some (haltList h₁.tm L) at e₁
  change (flip bind h₂.tm.step)^[s₂] (some (initList h₂.tm inp₂)) =
      some (haltList h₂.tm out) at e₂
  -- Phase 1: run `M₁`.
  have P₁ : (flip bind (TM2.step (prog h₁.tm h₂.tm φ)))^[s₁]
      (some (emb₁ (M₂ := h₂.tm) (initList h₁.tm inp))) =
      some (emb₁ (M₂ := h₂.tm) (haltList h₁.tm L)) :=
    iter_sim (emb₁ (M₂ := h₂.tm)) (fun _ _ h => step_emb₁ φ h) _ _ _ e₁
  -- Copy loop 1.
  have P₂ : (flip bind (TM2.step (prog h₁.tm h₂.tm φ)))^[2 * L.length + 1]
      (some (emb₁ (M₂ := h₂.tm) (haltList h₁.tm L))) =
      some ⟨some (pop2 h₁.tm h₂.tm), (h₁.tm.initialState, h₂.tm.initialState, none),
        mkStk h₁.tm h₂.tm (update (haltList h₁.tm L).stk h₁.tm.k₁ []) (fun _ => [])
          ((L.map φ).reverse ++ [])⟩ :=
    copy₁ φ L _ _ _ _ _ _ (haltList_stk_self _ _)
  -- Copy loop 2, ending in `M₂`'s initial configuration.
  have hT : ((L.map φ).reverse ++ []).reverse ++ [] = inp₂ := by
    simp [L, inp₂, φ, glue, List.map_map, Function.comp_def]
  have P₃ : (flip bind (TM2.step (prog h₁.tm h₂.tm φ)))^[2 * ((L.map φ).reverse ++ []).length + 1]
      (some ⟨some (pop2 h₁.tm h₂.tm), (h₁.tm.initialState, h₂.tm.initialState, none),
        mkStk h₁.tm h₂.tm (update (haltList h₁.tm L).stk h₁.tm.k₁ []) (fun _ => [])
          ((L.map φ).reverse ++ [])⟩) =
      some (emb₂ (M₁ := h₁.tm) (initList h₂.tm inp₂)) := by
    rw [copy₂, update_haltList_stk]
    rw [hT, update_nil_eq_initList]
    rfl
  -- Phase 2: run `M₂`.
  have P₄ : (flip bind (TM2.step (prog h₁.tm h₂.tm φ)))^[s₂]
      (some (emb₂ (M₁ := h₁.tm) (initList h₂.tm inp₂))) =
      some (emb₂ (M₁ := h₁.tm) (haltList h₂.tm out)) :=
    iter_sim (emb₂ (M₁ := h₁.tm)) (fun _ _ h => step_emb₂ φ h) _ _ _ e₂
  refine ⟨⟨s₂ + (2 * ((L.map φ).reverse ++ []).length + 1) + (2 * L.length + 1) +
    s₁, ?_⟩, ?_⟩
  · show (flip bind (compTM h₁.tm h₂.tm φ).step)^[_]
        (some (initList (compTM h₁.tm h₂.tm φ) inp)) =
      some (haltList (compTM h₁.tm h₂.tm φ) out)
    rw [initList_compTM, haltList_compTM]
    change (flip bind (TM2.step (prog h₁.tm h₂.tm φ)))^[_] _ = _
    have join {δ : Type} {F : δ → δ} {n m : ℕ} {x y z : δ}
        (hf : F^[n] x = y) (hg : F^[m] y = z) : F^[m+n] x = z := by
      rw [iterate_add_apply, hf, hg]
    exact join P₁ (join P₂ (join P₃ P₄))
  · -- Time bound.
    change s₁ ≤ h₁.time.eval (eα a).length at hs₁
    change s₂ ≤ h₂.time.eval (eβ (f a)).length at hs₂
    have hlen := length_iter h₁.tm h₁.tm.k₁ _ _ _ e₁
    rw [haltList_stk_self] at hlen
    have hinit := initList_stk_length_le h₁.tm inp h₁.tm.k₁
    have hL : L.length = (eβ (f a)).length := by simp [L]
    have hinp : inp.length = (eα a).length := by simp [inp]
    have hm : (eβ (f a)).length ≤
        (eα a).length + pushBound h₁.tm * h₁.time.eval (eα a).length := by
      have := Nat.mul_le_mul_left (pushBound h₁.tm) hs₁
      omega
    have hp₂ := eval_mono h₂.time hm
    have hmid : (midPoly h₁).eval (eα a).length =
        (eα a).length + pushBound h₁.tm * h₁.time.eval (eα a).length := by
      simp [midPoly]
    simp only [compTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, hmid]
    simp only [List.length_append, List.length_reverse, List.length_map, List.length_nil,
      Nat.add_zero, hL]
    omega

/-- `TM2ComputableInPolyTime` is closed under composition (Mathlib's `proof_wanted`). -/
noncomputable def compComputable (h₁ : TM2ComputableInPolyTime eα eβ f)
    (h₂ : TM2ComputableInPolyTime eβ eγ g) : TM2ComputableInPolyTime eα eγ (g ∘ f) where
  tm := compTM h₁.tm h₂.tm (glue h₁ h₂)
  inputAlphabet := h₁.inputAlphabet
  outputAlphabet := h₂.outputAlphabet
  time := compTime h₁ h₂
  outputsFun := compOutputs h₁ h₂

end main

end PvsNP.Comp

namespace PvsNP

open Turing

/-- Composition of polynomial-time TM2-computable functions is polynomial-time TM2-computable.
This is the statement of Mathlib's `proof_wanted TM2ComputableInPolyTime.comp`. -/
theorem tm2ComputableInPolyTime_comp {α β γ αΓ βΓ γΓ : Type} {eα : α → List αΓ}
    {eβ : β → List βΓ} {eγ : γ → List γΓ} {f : α → β} {g : β → γ}
    (h1 : TM2ComputableInPolyTime eα eβ f) (h2 : TM2ComputableInPolyTime eβ eγ g) :
    Nonempty (TM2ComputableInPolyTime eα eγ (g ∘ f)) :=
  ⟨Comp.compComputable h1 h2⟩

end PvsNP

/-! Adapted to the routing alphabet and arbitrary encoding functions from the Apache-2.0
OMA proof by PiPyPi, https://github.com/lefttosolve2/open-math-agents/blob/005535de84a661cf5b114c7877e5cf4eb3c07058/proofs/Arxiv.2610.08796.exists_isPolyTime_bayesNash.R2.H1.lean, blob
24d58eb7d866932a9c69740da9f4cc9db37806d6 in lefttosolve2/open-math-agents. -/
namespace RoutingPairing

open Computability Turing StateTransition
open Turing.TM2 Turing.TM2.Stmt Polynomial

section StackGrowth

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- Maximum number of push operations executed in a single TM2 statement. -/
def stmtMaxPush : TM2.Stmt Γ Λ σ → ℕ
  | push _ _ q => stmtMaxPush q + 1
  | peek _ _ q => stmtMaxPush q
  | pop _ _ q => stmtMaxPush q
  | load _ q => stmtMaxPush q
  | branch _ q₁ q₂ => max (stmtMaxPush q₁) (stmtMaxPush q₂)
  | goto _ => 0
  | halt => 0

lemma stepAux_stk_length_le (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtMaxPush q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtMaxPush]
    have h := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_cons] at h
      omega
    · simp only [Function.update_of_ne hk] at h
      omega
  | peek k' f q ih =>
    simpa [TM2.stepAux, stmtMaxPush] using ih (f v (S k').head?) S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtMaxPush]
    have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_tail] at h
      omega
    · simp only [Function.update_of_ne hk] at h
      exact h
  | load f q ih =>
    simpa [TM2.stepAux, stmtMaxPush] using ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtMaxPush]
    cases f v
    · simp only [cond_false]
      have h := ih₂ v S
      omega
    · simp only [cond_true]
      have h := ih₁ v S
      omega
  | goto f =>
    simp [TM2.stepAux, stmtMaxPush]
  | halt =>
    simp [TM2.stepAux, stmtMaxPush]

/-- Maximum number of pushes per step of a finite TM2 machine. -/
def tmMaxPush (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup (fun l => stmtMaxPush (tm.m l))

lemma step_stk_length_le (tm : FinTM2) (c c' : tm.Cfg) (hc : tm.step c = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + tmMaxPush tm := by
  cases c with
  | mk l v S =>
    cases l with
    | none => simp [FinTM2.step, TM2.step] at hc
    | some lbl =>
      simp only [FinTM2.step, TM2.step] at hc
      injection hc with hc
      subst hc
      have h1 := stepAux_stk_length_le (tm.m lbl) v S k
      have h2 : stmtMaxPush (tm.m lbl) ≤ tmMaxPush tm := by
        let _ := tm.ΛFin
        exact Finset.le_sup (f := fun l => stmtMaxPush (tm.m l)) (Finset.mem_univ lbl)
      dsimp only
      omega

lemma iterate_step_stk_length_le (tm : FinTM2) :
    ∀ (n : ℕ) (c c' : tm.Cfg),
      (flip bind tm.step)^[n] (some c) = some c' →
      ∀ k : tm.K, (c'.stk k).length ≤ (c.stk k).length + n * tmMaxPush tm
  | 0, c, c', h, k => by
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h
    simp
  | n + 1, c, c', h, k => by
    rw [Function.iterate_succ_apply'] at h
    cases hm : (flip bind tm.step)^[n] (some c) with
    | none =>
      rw [hm] at h
      change none = some c' at h
      cases h
    | some cm =>
      rw [hm] at h
      have hstep : tm.step cm = some c' := h
      have h1 := iterate_step_stk_length_le tm n c cm hm k
      have h2 := step_stk_length_le tm cm c' hstep k
      calc (c'.stk k).length
          ≤ (cm.stk k).length + tmMaxPush tm := h2
        _ ≤ (c.stk k).length + n * tmMaxPush tm + tmMaxPush tm := by omega
        _ = (c.stk k).length + (n + 1) * tmMaxPush tm := by ring

lemma initList_stk_length_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm l).stk k).length ≤ l.length := by
  unfold initList
  dsimp only
  split_ifs with h
  · subst h; exact le_rfl
  · simp

lemma outputsInTime_len_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (l' : List (tm.Γ tm.k₁)) (m : ℕ)
    (h : TM2OutputsInTime tm l (some l') m) :
    l'.length ≤ l.length + m * tmMaxPush tm := by
  have h1 := iterate_step_stk_length_le tm h.steps (initList tm l) (haltList tm l')
    h.evals_in_steps tm.k₁
  have h2 : ((haltList tm l').stk tm.k₁).length = l'.length := by
    simp [haltList]
  have h3 := initList_stk_length_le tm l tm.k₁
  have h4 : h.steps * tmMaxPush tm ≤ m * tmMaxPush tm := Nat.mul_le_mul_right _ h.steps_le_m
  omega

end StackGrowth

abbrev A := Computability.Γ'

def delimit : List A → List A
  | [] => [.bra]
  | b::bs => .ket :: b :: delimit bs

theorem length_delimit (s : List A) : (delimit s).length = 2*s.length+1 := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [delimit,ih]; omega

def pair (ea : α → List A) (eb : β → List A) (p : α × β) := delimit (ea p.1) ++ eb p.2

section CombinedMachine

variable {α β γ : Type} {ea : α → List A} {eb : β → List A} {ec : γ → List A}
variable {f : α → β} {h : α × β → γ}
variable (Mf : TM2ComputableInPolyTime ea eb f)
variable (Mh : TM2ComputableInPolyTime (pair ea eb) ec h)

/-- Combined stack index type: Mf's stacks, Mh's stacks, and 3 auxiliary Bool stacks
    (0 = input, 1 = tmpA, 2 = tmpB). -/
abbrev CombK := Mf.tm.K ⊕ Mh.tm.K ⊕ Fin 3

/-- Combined stack alphabet family. -/
abbrev CombΓ : CombK Mf Mh → Type
  | Sum.inl k => Mf.tm.Γ k
  | Sum.inr (Sum.inl k) => Mh.tm.Γ k
  | Sum.inr (Sum.inr _) => A

/-- Combined label type: 6 glue loop labels, Mf's labels, Mh's labels. -/
abbrev CombΛ := Fin 6 ⊕ Mf.tm.Λ ⊕ Mh.tm.Λ

/-- Combined internal state type: scratch Option A, Mf's state, Mh's state. -/
abbrev Combσ := Option A ⊕ Mf.tm.σ ⊕ Mh.tm.σ

/-- Explicit transparent DecidableEq instance for CombK. -/
def combDecEq : DecidableEq (CombK Mf Mh) :=
  @instDecidableEqSum _ _ Mf.tm.kDecidableEq
    (@instDecidableEqSum _ _ Mh.tm.kDecidableEq (inferInstance : DecidableEq (Fin 3)))

def getF (s : Combσ Mf Mh) : Mf.tm.σ :=
  match s with
  | Sum.inr (Sum.inl v) => v
  | _ => Mf.tm.initialState

def getH (s : Combσ Mf Mh) : Mh.tm.σ :=
  match s with
  | Sum.inr (Sum.inr v) => v
  | _ => Mh.tm.initialState

def isSomeBool (s : Combσ Mf Mh) : Bool :=
  match s with
  | Sum.inl (some _) => true
  | _ => false

def getBool (s : Combσ Mf Mh) : A :=
  match s with
  | Sum.inl (some b) => b
  | _ => .blank

/-- Lift a statement of Mf to the combined machine, transitioning to label 2 (revF) on halt. -/
def liftStmtF : TM2.Stmt Mf.tm.Γ Mf.tm.Λ Mf.tm.σ →
    TM2.Stmt (CombΓ Mf Mh) (CombΛ Mf Mh) (Combσ Mf Mh)
  | push k g q => push (Sum.inl k) (fun s => g (getF Mf Mh s)) (liftStmtF q)
  | peek k g q => peek (Sum.inl k) (fun s o => Sum.inr (Sum.inl (g (getF Mf Mh s) o))) (liftStmtF q)
  | pop k g q => pop (Sum.inl k) (fun s o => Sum.inr (Sum.inl (g (getF Mf Mh s) o))) (liftStmtF q)
  | load g q => load (fun s => Sum.inr (Sum.inl (g (getF Mf Mh s)))) (liftStmtF q)
  | branch g q₁ q₂ => branch (fun s => g (getF Mf Mh s)) (liftStmtF q₁) (liftStmtF q₂)
  | goto g => goto (fun s => Sum.inr (Sum.inl (g (getF Mf Mh s))))
  | halt => load (fun _ => Sum.inl none) (goto (fun _ => Sum.inl 2))

/-- Lift a statement of Mh to the combined machine, resetting var to initialState on halt. -/
def liftStmtH : TM2.Stmt Mh.tm.Γ Mh.tm.Λ Mh.tm.σ →
    TM2.Stmt (CombΓ Mf Mh) (CombΛ Mf Mh) (Combσ Mf Mh)
  | push k g q => push (Sum.inr (Sum.inl k)) (fun s => g (getH Mf Mh s)) (liftStmtH q)
  | peek k g q =>
      peek (Sum.inr (Sum.inl k)) (fun s o => Sum.inr (Sum.inr (g (getH Mf Mh s) o))) (liftStmtH q)
  | pop k g q =>
      pop (Sum.inr (Sum.inl k)) (fun s o => Sum.inr (Sum.inr (g (getH Mf Mh s) o))) (liftStmtH q)
  | load g q => load (fun s => Sum.inr (Sum.inr (g (getH Mf Mh s)))) (liftStmtH q)
  | branch g q₁ q₂ => branch (fun s => g (getH Mf Mh s)) (liftStmtH q₁) (liftStmtH q₂)
  | goto g => goto (fun s => Sum.inr (Sum.inr (g (getH Mf Mh s))))
  | halt => load (fun _ => Sum.inl none) halt

/-- Program of the combined machine. -/
def combProg : CombΛ Mf Mh → TM2.Stmt (CombΓ Mf Mh) (CombΛ Mf Mh) (Combσ Mf Mh)
  | Sum.inl 0 =>
      pop (Sum.inr (Sum.inr 0)) (fun _ o => Sum.inl o)
        (branch (isSomeBool Mf Mh)
          (push (Sum.inr (Sum.inr 1)) (getBool Mf Mh) (goto (fun _ => Sum.inl 0)))
          (goto (fun _ => Sum.inl 1)))
  | Sum.inl 1 =>
      pop (Sum.inr (Sum.inr 1)) (fun _ o => Sum.inl o)
        (branch (isSomeBool Mf Mh)
          (push (Sum.inr (Sum.inr 0)) (getBool Mf Mh)
            (push (Sum.inl Mf.tm.k₀) (fun s => Mf.inputAlphabet.invFun (getBool Mf Mh s))
              (goto (fun _ => Sum.inl 1))))
          (load (fun _ => Sum.inr (Sum.inl Mf.tm.initialState))
            (goto (fun _ => Sum.inr (Sum.inl Mf.tm.main)))))
  | Sum.inl 2 =>
      pop (Sum.inl Mf.tm.k₁) (fun _ o => Sum.inl (o.map Mf.outputAlphabet))
        (branch (isSomeBool Mf Mh)
          (push (Sum.inr (Sum.inr 2)) (getBool Mf Mh) (goto (fun _ => Sum.inl 2)))
          (goto (fun _ => Sum.inl 3)))
  | Sum.inl 3 =>
      pop (Sum.inr (Sum.inr 2)) (fun _ o => Sum.inl o)
        (branch (isSomeBool Mf Mh)
          (push (Sum.inr (Sum.inl Mh.tm.k₀)) (fun s => Mh.inputAlphabet.invFun (getBool Mf Mh s))
            (goto (fun _ => Sum.inl 3)))
          (push (Sum.inr (Sum.inl Mh.tm.k₀)) (fun _ => Mh.inputAlphabet.invFun .bra)
            (goto (fun _ => Sum.inl 4))))
  | Sum.inl 4 =>
      pop (Sum.inr (Sum.inr 0)) (fun _ o => Sum.inl o)
        (branch (isSomeBool Mf Mh)
          (push (Sum.inr (Sum.inr 1)) (getBool Mf Mh) (goto (fun _ => Sum.inl 4)))
          (goto (fun _ => Sum.inl 5)))
  | Sum.inl 5 =>
      pop (Sum.inr (Sum.inr 1)) (fun _ o => Sum.inl o)
        (branch (isSomeBool Mf Mh)
          (push (Sum.inr (Sum.inl Mh.tm.k₀)) (fun s => Mh.inputAlphabet.invFun (getBool Mf Mh s))
            (push (Sum.inr (Sum.inl Mh.tm.k₀)) (fun _ => Mh.inputAlphabet.invFun .ket)
              (goto (fun _ => Sum.inl 5))))
          (load (fun _ => Sum.inr (Sum.inr Mh.tm.initialState))
            (goto (fun _ => Sum.inr (Sum.inr Mh.tm.main)))))
  | Sum.inr (Sum.inl l) => liftStmtF Mf Mh (Mf.tm.m l)
  | Sum.inr (Sum.inr l) => liftStmtH Mf Mh (Mh.tm.m l)

/-- The combined FinTM2 machine for x |-> h (x, f x). -/
def combTM : FinTM2 where
  K := CombK Mf Mh
  kDecidableEq := combDecEq Mf Mh
  kFin := by
    letI := Mf.tm.kFin
    letI := Mh.tm.kFin
    infer_instance
  k₀ := Sum.inr (Sum.inr 0)
  k₁ := Sum.inr (Sum.inl Mh.tm.k₁)
  Γ := CombΓ Mf Mh
  Λ := CombΛ Mf Mh
  main := Sum.inl 0
  ΛFin := by
    letI := Mf.tm.ΛFin
    letI := Mh.tm.ΛFin
    infer_instance
  σ := Combσ Mf Mh
  initialState := Sum.inl none
  σFin := by
    letI := Mf.tm.σFin
    letI := Mh.tm.σFin
    infer_instance
  Γk₀Fin := inferInstanceAs (Fintype A)
  m := combProg Mf Mh

/-- Assemble a combined stack function from Mf's stacks, Mh's stacks, and the 3 auxiliary stacks. -/
def mkStk (sf : ∀ k, List (Mf.tm.Γ k)) (sh : ∀ k, List (Mh.tm.Γ k))
    (s0 s1 s2 : List A) : ∀ k, List (CombΓ Mf Mh k)
  | Sum.inl k => sf k
  | Sum.inr (Sum.inl k) => sh k
  | Sum.inr (Sum.inr 0) => s0
  | Sum.inr (Sum.inr 1) => s1
  | Sum.inr (Sum.inr 2) => s2

def emptyF : ∀ k, List (Mf.tm.Γ k) := fun _ => []
def emptyH : ∀ k, List (Mh.tm.Γ k) := fun _ => []

lemma mkStk_update_inl {inst : DecidableEq (CombK Mf Mh)}
    (sf : ∀ k, List (Mf.tm.Γ k)) (sh : ∀ k, List (Mh.tm.Γ k))
    (s0 s1 s2 : List A) (k : Mf.tm.K) (val : List (Mf.tm.Γ k)) :
    @Function.update (CombK Mf Mh) (fun k => List (CombΓ Mf Mh k)) inst
      (mkStk Mf Mh sf sh s0 s1 s2) (Sum.inl k) val =
    mkStk Mf Mh (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf k val)
      sh s0 s1 s2 := by
  funext x
  cases x with
  | inl k' =>
    dsimp only [Function.update, mkStk]
    by_cases hk : k' = k
    · subst hk
      rw [dif_pos rfl, dif_pos rfl]
    · have hne : (Sum.inl k' : CombK Mf Mh) ≠ Sum.inl k := fun h => hk (Sum.inl.inj h)
      rw [dif_neg hne, dif_neg hk]
  | inr x =>
    cases x with
    | inl _ =>
      dsimp only [Function.update, mkStk]
      rw [dif_neg (by simp)]
    | inr i =>
      fin_cases i <;> (dsimp only [Function.update, mkStk]; rw [dif_neg (by simp)])

lemma mkStk_update_inr_inl {inst : DecidableEq (CombK Mf Mh)}
    (sf : ∀ k, List (Mf.tm.Γ k)) (sh : ∀ k, List (Mh.tm.Γ k))
    (s0 s1 s2 : List A) (k : Mh.tm.K) (val : List (Mh.tm.Γ k)) :
    @Function.update (CombK Mf Mh) (fun k => List (CombΓ Mf Mh k)) inst
      (mkStk Mf Mh sf sh s0 s1 s2) (Sum.inr (Sum.inl k)) val =
    mkStk Mf Mh sf
      (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh k val)
      s0 s1 s2 := by
  funext x
  cases x with
  | inl _ =>
    dsimp only [Function.update, mkStk]
    rw [dif_neg (by simp)]
  | inr x =>
    cases x with
    | inl k' =>
      dsimp only [Function.update, mkStk]
      by_cases hk : k' = k
      · subst hk
        rw [dif_pos rfl, dif_pos rfl]
      · have hne : (Sum.inr (Sum.inl k') : CombK Mf Mh) ≠ Sum.inr (Sum.inl k) :=
          fun h => hk (Sum.inl.inj (Sum.inr.inj h))
        rw [dif_neg hne, dif_neg hk]
    | inr i =>
      fin_cases i <;> (dsimp only [Function.update, mkStk]; rw [dif_neg (by simp)])

lemma mkStk_update_0 {inst : DecidableEq (CombK Mf Mh)}
    (sf : ∀ k, List (Mf.tm.Γ k)) (sh : ∀ k, List (Mh.tm.Γ k))
    (s0 s1 s2 val : List A) :
    @Function.update (CombK Mf Mh) (fun k => List (CombΓ Mf Mh k)) inst
      (mkStk Mf Mh sf sh s0 s1 s2) (Sum.inr (Sum.inr 0)) val =
    mkStk Mf Mh sf sh val s1 s2 := by
  funext x
  cases x with
  | inl _ =>
    dsimp only [Function.update, mkStk]; rw [dif_neg (by simp)]
  | inr x =>
    cases x with
    | inl _ =>
      dsimp only [Function.update, mkStk]; rw [dif_neg (by simp)]
    | inr i =>
      fin_cases i
      · dsimp only [Function.update, mkStk]
        have heq : (Sum.inr (Sum.inr ⟨0, by omega⟩) : CombK Mf Mh) = Sum.inr (Sum.inr 0) := rfl
        rw [dif_pos heq]
      · dsimp only [Function.update, mkStk]
        rw [dif_neg (by intro h; injection h with h; injection h with h; exact absurd h (by decide))]
      · dsimp only [Function.update, mkStk]
        rw [dif_neg (by intro h; injection h with h; injection h with h; exact absurd h (by decide))]

lemma mkStk_update_1 {inst : DecidableEq (CombK Mf Mh)}
    (sf : ∀ k, List (Mf.tm.Γ k)) (sh : ∀ k, List (Mh.tm.Γ k))
    (s0 s1 s2 val : List A) :
    @Function.update (CombK Mf Mh) (fun k => List (CombΓ Mf Mh k)) inst
      (mkStk Mf Mh sf sh s0 s1 s2) (Sum.inr (Sum.inr 1)) val =
    mkStk Mf Mh sf sh s0 val s2 := by
  funext x
  cases x with
  | inl _ =>
    dsimp only [Function.update, mkStk]; rw [dif_neg (by simp)]
  | inr x =>
    cases x with
    | inl _ =>
      dsimp only [Function.update, mkStk]; rw [dif_neg (by simp)]
    | inr i =>
      fin_cases i
      · dsimp only [Function.update, mkStk]
        rw [dif_neg (by intro h; injection h with h; injection h with h; exact absurd h (by decide))]
      · dsimp only [Function.update, mkStk]
        have heq : (Sum.inr (Sum.inr ⟨1, by omega⟩) : CombK Mf Mh) = Sum.inr (Sum.inr 1) := rfl
        rw [dif_pos heq]
      · dsimp only [Function.update, mkStk]
        rw [dif_neg (by intro h; injection h with h; injection h with h; exact absurd h (by decide))]

lemma mkStk_update_2 {inst : DecidableEq (CombK Mf Mh)}
    (sf : ∀ k, List (Mf.tm.Γ k)) (sh : ∀ k, List (Mh.tm.Γ k))
    (s0 s1 s2 val : List A) :
    @Function.update (CombK Mf Mh) (fun k => List (CombΓ Mf Mh k)) inst
      (mkStk Mf Mh sf sh s0 s1 s2) (Sum.inr (Sum.inr 2)) val =
    mkStk Mf Mh sf sh s0 s1 val := by
  funext x
  cases x with
  | inl _ =>
    dsimp only [Function.update, mkStk]; rw [dif_neg (by simp)]
  | inr x =>
    cases x with
    | inl _ =>
      dsimp only [Function.update, mkStk]; rw [dif_neg (by simp)]
    | inr i =>
      fin_cases i
      · dsimp only [Function.update, mkStk]
        rw [dif_neg (by intro h; injection h with h; injection h with h; exact absurd h (by decide))]
      · dsimp only [Function.update, mkStk]
        rw [dif_neg (by intro h; injection h with h; injection h with h; exact absurd h (by decide))]
      · dsimp only [Function.update, mkStk]
        have heq : (Sum.inr (Sum.inr ⟨2, by omega⟩) : CombK Mf Mh) = Sum.inr (Sum.inr 2) := rfl
        rw [dif_pos heq]

/-- Single step helper for EvalsToInTime on a FinTM2. -/
def evals_step {tm : FinTM2} {a b : tm.Cfg} (hstep : tm.step a = some b) :
    EvalsToInTime tm.step a (some b) 1 where
  steps := 1
  evals_in_steps := hstep
  steps_le_m := le_rfl

/-- Lift EvalsToInTime bound by monotonicity on a FinTM2. -/
def evals_le {tm : FinTM2} {a : tm.Cfg} {b : Option tm.Cfg} {m₁ m₂ : ℕ}
    (he : EvalsToInTime tm.step a b m₁) (hle : m₁ ≤ m₂) : EvalsToInTime tm.step a b m₂ where
  steps := he.steps
  evals_in_steps := he.evals_in_steps
  steps_le_m := le_trans he.steps_le_m hle

/-- Helper: stepAux of liftStmtF mirrors stepAux of Mf.tm. -/
lemma stepAux_liftStmtF (q : TM2.Stmt Mf.tm.Γ Mf.tm.Λ Mf.tm.σ)
    (v : Mf.tm.σ) (sf : ∀ k, List (Mf.tm.Γ k))
    (sh : ∀ k, List (Mh.tm.Γ k)) (s0 s1 s2 : List A) :
    @TM2.stepAux (CombK Mf Mh) (CombΓ Mf Mh) (CombΛ Mf Mh) (Combσ Mf Mh)
      (combDecEq Mf Mh) (liftStmtF Mf Mh q) (Sum.inr (Sum.inl v))
      (mkStk Mf Mh sf sh s0 s1 s2) =
    let res := @TM2.stepAux Mf.tm.K Mf.tm.Γ Mf.tm.Λ Mf.tm.σ Mf.tm.kDecidableEq q v sf
    match res.l with
    | some l' => ⟨some (Sum.inr (Sum.inl l')), Sum.inr (Sum.inl res.var),
        mkStk Mf Mh res.stk sh s0 s1 s2⟩
    | none => ⟨some (Sum.inl 2), Sum.inl none, mkStk Mf Mh res.stk sh s0 s1 s2⟩ := by
  induction q generalizing v sf with
  | push k g q ih =>
    dsimp only [liftStmtF, TM2.stepAux, getF, mkStk]
    rw [mkStk_update_inl]
    exact ih v _
  | peek k g q ih =>
    dsimp only [liftStmtF, TM2.stepAux, getF, mkStk]
    exact ih _ sf
  | pop k g q ih =>
    dsimp only [liftStmtF, TM2.stepAux, getF, mkStk]
    rw [mkStk_update_inl]
    exact ih _ _
  | load g q ih =>
    dsimp only [liftStmtF, TM2.stepAux, getF]
    exact ih _ sf
  | branch g q₁ q₂ ih₁ ih₂ =>
    dsimp only [liftStmtF, TM2.stepAux, getF]
    cases g v
    · simpa only [cond_false] using ih₂ v sf
    · simpa only [cond_true] using ih₁ v sf
  | goto g =>
    rfl
  | halt =>
    rfl

/-- Helper: stepAux of liftStmtH mirrors stepAux of Mh.tm. -/
lemma stepAux_liftStmtH (q : TM2.Stmt Mh.tm.Γ Mh.tm.Λ Mh.tm.σ)
    (v : Mh.tm.σ) (sf : ∀ k, List (Mf.tm.Γ k))
    (sh : ∀ k, List (Mh.tm.Γ k)) (s0 s1 s2 : List A) :
    @TM2.stepAux (CombK Mf Mh) (CombΓ Mf Mh) (CombΛ Mf Mh) (Combσ Mf Mh)
      (combDecEq Mf Mh) (liftStmtH Mf Mh q) (Sum.inr (Sum.inr v))
      (mkStk Mf Mh sf sh s0 s1 s2) =
    let res := @TM2.stepAux Mh.tm.K Mh.tm.Γ Mh.tm.Λ Mh.tm.σ Mh.tm.kDecidableEq q v sh
    match res.l with
    | some l' => ⟨some (Sum.inr (Sum.inr l')), Sum.inr (Sum.inr res.var),
        mkStk Mf Mh sf res.stk s0 s1 s2⟩
    | none => ⟨none, Sum.inl none, mkStk Mf Mh sf res.stk s0 s1 s2⟩ := by
  induction q generalizing v sh with
  | push k g q ih =>
    dsimp only [liftStmtH, TM2.stepAux, getH, mkStk]
    rw [mkStk_update_inr_inl]
    exact ih v _
  | peek k g q ih =>
    dsimp only [liftStmtH, TM2.stepAux, getH, mkStk]
    exact ih _ sh
  | pop k g q ih =>
    dsimp only [liftStmtH, TM2.stepAux, getH, mkStk]
    rw [mkStk_update_inr_inl]
    exact ih _ _
  | load g q ih =>
    dsimp only [liftStmtH, TM2.stepAux, getH]
    exact ih _ sh
  | branch g q₁ q₂ ih₁ ih₂ =>
    dsimp only [liftStmtH, TM2.stepAux, getH]
    cases g v
    · simpa only [cond_false] using ih₂ v sh
    · simpa only [cond_true] using ih₁ v sh
  | goto g =>
    rfl
  | halt =>
    rfl

/-- Simulation of Mf.tm inside combTM for n steps until reaching a halting configuration. -/
lemma simF (sh : ∀ k, List (Mh.tm.Γ k)) (s0 s1 s2 : List A) :
    ∀ (n : ℕ) (c : Mf.tm.Cfg) (out : Mf.tm.Cfg),
      (flip bind Mf.tm.step)^[n] (some c) = some out →
      ∀ l0 : Mf.tm.Λ, c.l = some l0 →
      (flip bind (combTM Mf Mh).step)^[n]
        (some ⟨some (Sum.inr (Sum.inl l0)), Sum.inr (Sum.inl c.var),
          mkStk Mf Mh c.stk sh s0 s1 s2⟩) =
      match out.l with
      | some l' => some ⟨some (Sum.inr (Sum.inl l')), Sum.inr (Sum.inl out.var),
          mkStk Mf Mh out.stk sh s0 s1 s2⟩
      | none => some ⟨some (Sum.inl 2), Sum.inl none,
          mkStk Mf Mh out.stk sh s0 s1 s2⟩
  | 0, c, out, hev, l0, hl0 => by
    simp only [Function.iterate_zero_apply, Option.some.injEq] at hev
    subst hev
    simp [hl0]
  | n + 1, c, out, hev, l0, hl0 => by
    rw [Function.iterate_succ_apply] at hev ⊢
    cases c with
    | mk cl cv cs =>
      simp only at hl0
      subst hl0
      let next : Mf.tm.Cfg :=
        @TM2.stepAux Mf.tm.K Mf.tm.Γ Mf.tm.Λ Mf.tm.σ Mf.tm.kDecidableEq (Mf.tm.m l0) cv cs
      have hev' : (flip bind Mf.tm.step)^[n] (some next) = some out := hev
      change (flip bind (combTM Mf Mh).step)^[n]
        (some (@TM2.stepAux (CombK Mf Mh) (CombΓ Mf Mh) (CombΛ Mf Mh) (Combσ Mf Mh)
          (combDecEq Mf Mh) (liftStmtF Mf Mh (Mf.tm.m l0)) (Sum.inr (Sum.inl cv))
          (mkStk Mf Mh cs sh s0 s1 s2))) = _
      rw [stepAux_liftStmtF]
      change (flip bind (combTM Mf Mh).step)^[n]
        (some (match next.l with
          | some l' => ⟨some (Sum.inr (Sum.inl l')), Sum.inr (Sum.inl next.var),
              mkStk Mf Mh next.stk sh s0 s1 s2⟩
          | none => ⟨some (Sum.inl 2), Sum.inl none,
              mkStk Mf Mh next.stk sh s0 s1 s2⟩)) = _
      cases hnl : next.l with
      | none =>
        cases n with
        | zero =>
          have hne : next = out := Option.some.inj hev'
          rw [← hne, Function.iterate_zero_apply, hnl]
        | succ m =>
          rw [Function.iterate_succ_apply] at hev'
          have hstep_none : ∀ cfg : Mf.tm.Cfg, cfg.l = none → Mf.tm.step cfg = none := by
            rintro ⟨l, v, s⟩ hl
            simp only at hl
            subst hl
            rfl
          have hnone : Mf.tm.step next = none := hstep_none next hnl
          have hev'' : (flip bind Mf.tm.step)^[m] (Mf.tm.step next) = some out := hev'
          rw [hnone] at hev''
          have hnone_iter : ∀ k, (flip bind Mf.tm.step)^[k] none = none := by
            intro k
            induction k with
            | zero => rfl
            | succ k ih => rw [Function.iterate_succ_apply]; exact ih
          rw [hnone_iter] at hev''
          cases hev''
      | some l1 =>
        exact simF sh s0 s1 s2 n next out hev' l1 hnl

/-- Simulation of Mh.tm inside combTM for n steps until reaching a halting configuration. -/
lemma simH (sf : ∀ k, List (Mf.tm.Γ k)) (s0 s1 s2 : List A) :
    ∀ (n : ℕ) (c : Mh.tm.Cfg) (out : Mh.tm.Cfg),
      (flip bind Mh.tm.step)^[n] (some c) = some out →
      ∀ l0 : Mh.tm.Λ, c.l = some l0 →
      (flip bind (combTM Mf Mh).step)^[n]
        (some ⟨some (Sum.inr (Sum.inr l0)), Sum.inr (Sum.inr c.var),
          mkStk Mf Mh sf c.stk s0 s1 s2⟩) =
      match out.l with
      | some l' => some ⟨some (Sum.inr (Sum.inr l')), Sum.inr (Sum.inr out.var),
          mkStk Mf Mh sf out.stk s0 s1 s2⟩
      | none => some ⟨none, Sum.inl none,
          mkStk Mf Mh sf out.stk s0 s1 s2⟩
  | 0, c, out, hev, l0, hl0 => by
    simp only [Function.iterate_zero_apply, Option.some.injEq] at hev
    subst hev
    simp [hl0]
  | n + 1, c, out, hev, l0, hl0 => by
    rw [Function.iterate_succ_apply] at hev ⊢
    cases c with
    | mk cl cv cs =>
      simp only at hl0
      subst hl0
      let next : Mh.tm.Cfg :=
        @TM2.stepAux Mh.tm.K Mh.tm.Γ Mh.tm.Λ Mh.tm.σ Mh.tm.kDecidableEq (Mh.tm.m l0) cv cs
      have hev' : (flip bind Mh.tm.step)^[n] (some next) = some out := hev
      change (flip bind (combTM Mf Mh).step)^[n]
        (some (@TM2.stepAux (CombK Mf Mh) (CombΓ Mf Mh) (CombΛ Mf Mh) (Combσ Mf Mh)
          (combDecEq Mf Mh) (liftStmtH Mf Mh (Mh.tm.m l0)) (Sum.inr (Sum.inr cv))
          (mkStk Mf Mh sf cs s0 s1 s2))) = _
      rw [stepAux_liftStmtH]
      change (flip bind (combTM Mf Mh).step)^[n]
        (some (match next.l with
          | some l' => ⟨some (Sum.inr (Sum.inr l')), Sum.inr (Sum.inr next.var),
              mkStk Mf Mh sf next.stk s0 s1 s2⟩
          | none => ⟨none, Sum.inl none,
              mkStk Mf Mh sf next.stk s0 s1 s2⟩)) = _
      cases hnl : next.l with
      | none =>
        cases n with
        | zero =>
          have hne : next = out := Option.some.inj hev'
          rw [← hne, Function.iterate_zero_apply, hnl]
        | succ m =>
          rw [Function.iterate_succ_apply] at hev'
          have hstep_none : ∀ cfg : Mh.tm.Cfg, cfg.l = none → Mh.tm.step cfg = none := by
            rintro ⟨l, v, s⟩ hl
            simp only at hl
            subst hl
            rfl
          have hnone : Mh.tm.step next = none := hstep_none next hnl
          have hev'' : (flip bind Mh.tm.step)^[m] (Mh.tm.step next) = some out := hev'
          rw [hnone] at hev''
          have hnone_iter : ∀ k, (flip bind Mh.tm.step)^[k] none = none := by
            intro k
            induction k with
            | zero => rfl
            | succ k ih => rw [Function.iterate_succ_apply]; exact ih
          rw [hnone_iter] at hev''
          cases hev''
      | some l1 =>
        exact simH sf s0 s1 s2 n next out hev' l1 hnl

-- Phase 0 (copyIn): pop s0 into s1
def phase0 (sf : ∀ k, List (Mf.tm.Γ k)) (sh : ∀ k, List (Mh.tm.Γ k)) (s2 : List A)
    (v : Combσ Mf Mh) :
    ∀ (s0 s1 : List A),
      EvalsToInTime (combTM Mf Mh).step
        ⟨some (Sum.inl 0), v, mkStk Mf Mh sf sh s0 s1 s2⟩
        (some ⟨some (Sum.inl 1), Sum.inl none, mkStk Mf Mh sf sh [] (s0.reverse ++ s1) s2⟩)
        (s0.length + 1)
  | [], s1 => by
    have hst : (combTM Mf Mh).step ⟨some (Sum.inl 0), v, mkStk Mf Mh sf sh [] s1 s2⟩ =
        some ⟨some (Sum.inl 1), Sum.inl none, mkStk Mf Mh sf sh [] s1 s2⟩ := by
      dsimp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, mkStk, isSomeBool,
        List.head?, List.tail, cond_false]
      rw [mkStk_update_0]
      rfl
    simpa only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add] using
      evals_step hst
  | b :: bs, s1 => by
    have hst : (combTM Mf Mh).step ⟨some (Sum.inl 0), v, mkStk Mf Mh sf sh (b :: bs) s1 s2⟩ =
        some ⟨some (Sum.inl 0), Sum.inl (some b), mkStk Mf Mh sf sh bs (b :: s1) s2⟩ := by
      dsimp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, mkStk, isSomeBool, getBool,
        List.head?, List.tail, cond_true]
      rw [mkStk_update_0]
      dsimp only [mkStk]
      rw [mkStk_update_1]
      rfl
    have hrest := phase0 sf sh s2 (Sum.inl (some b)) bs (b :: s1)
    have htr := EvalsToInTime.trans (combTM Mf Mh).step 1 (bs.length + 1) _ _ _
      (evals_step hst) hrest
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm] using htr

-- Phase 1 (dupIn): pop s1, push to s0 and to Mf.k₀, then start Mf
def phase1 (sf : ∀ k, List (Mf.tm.Γ k)) (sh : ∀ k, List (Mh.tm.Γ k)) (s2 : List A)
    (v : Combσ Mf Mh) :
    ∀ (s1 s0 : List A),
      EvalsToInTime (combTM Mf Mh).step
        ⟨some (Sum.inl 1), v, mkStk Mf Mh sf sh s0 s1 s2⟩
        (some ⟨some (Sum.inr (Sum.inl Mf.tm.main)), Sum.inr (Sum.inl Mf.tm.initialState),
          mkStk Mf Mh
            (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf Mf.tm.k₀
              (s1.reverse.map Mf.inputAlphabet.invFun ++ sf Mf.tm.k₀))
            sh (s1.reverse ++ s0) [] s2⟩)
        (s1.length + 1)
  | [], s0 => by
    have hst : (combTM Mf Mh).step ⟨some (Sum.inl 1), v, mkStk Mf Mh sf sh s0 [] s2⟩ =
        some ⟨some (Sum.inr (Sum.inl Mf.tm.main)), Sum.inr (Sum.inl Mf.tm.initialState),
          mkStk Mf Mh sf sh s0 [] s2⟩ := by
      dsimp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, mkStk, isSomeBool,
        List.head?, List.tail, cond_false]
      rw [mkStk_update_1]
      rfl
    have hupd : @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf Mf.tm.k₀
        (sf Mf.tm.k₀) = sf := by
      funext k
      dsimp only [Function.update]
      by_cases hk : k = Mf.tm.k₀
      · subst hk; rw [dif_pos rfl]
      · rw [dif_neg hk]
    simpa only [List.reverse_nil, List.map_nil, List.nil_append, List.length_nil, Nat.zero_add,
      hupd] using evals_step hst
  | b :: bs, s0 => by
    let sf' := @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf Mf.tm.k₀
      (Mf.inputAlphabet.invFun b :: sf Mf.tm.k₀)
    have hst : (combTM Mf Mh).step ⟨some (Sum.inl 1), v, mkStk Mf Mh sf sh s0 (b :: bs) s2⟩ =
        some ⟨some (Sum.inl 1), Sum.inl (some b), mkStk Mf Mh sf' sh (b :: s0) bs s2⟩ := by
      dsimp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, mkStk, isSomeBool, getBool,
        List.head?, List.tail, cond_true]
      rw [mkStk_update_1]
      dsimp only [mkStk]
      rw [mkStk_update_0]
      dsimp only [mkStk]
      rw [mkStk_update_inl]
      rfl
    have hrest := phase1 sf' sh s2 (Sum.inl (some b)) bs (b :: s0)
    have hupd2 :
        @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf' Mf.tm.k₀
          (bs.reverse.map Mf.inputAlphabet.invFun ++ sf' Mf.tm.k₀) =
        @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf Mf.tm.k₀
          ((b :: bs).reverse.map Mf.inputAlphabet.invFun ++ sf Mf.tm.k₀) := by
      funext k
      dsimp only [sf', Function.update]
      by_cases hk : k = Mf.tm.k₀
      · subst hk
        rw [dif_pos rfl, dif_pos rfl, dif_pos rfl]
        simp [List.reverse_cons, List.map_append, List.append_assoc]
      · rw [dif_neg hk, dif_neg hk, dif_neg hk]
    have htr := EvalsToInTime.trans (combTM Mf Mh).step 1 (bs.length + 1) _ _ _
      (evals_step hst) hrest
    simpa only [hupd2, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, Nat.add_comm] using htr

-- Phase 2 (revF): pop Mf.k₁ into s2
def phase2 (sf : ∀ k, List (Mf.tm.Γ k)) (sh : ∀ k, List (Mh.tm.Γ k)) (s0 s1 : List A)
    (v : Combσ Mf Mh) :
    ∀ (l : List (Mf.tm.Γ Mf.tm.k₁)) (s2 : List A),
      EvalsToInTime (combTM Mf Mh).step
        ⟨some (Sum.inl 2), v,
          mkStk Mf Mh
            (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf Mf.tm.k₁ l)
            sh s0 s1 s2⟩
        (some ⟨some (Sum.inl 3), Sum.inl none,
          mkStk Mf Mh
            (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf Mf.tm.k₁ [])
            sh s0 s1 ((l.map Mf.outputAlphabet).reverse ++ s2)⟩)
        (l.length + 1)
  | [], s2 => by
    have hst : (combTM Mf Mh).step
        ⟨some (Sum.inl 2), v,
          mkStk Mf Mh
            (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf Mf.tm.k₁ [])
            sh s0 s1 s2⟩ =
        some ⟨some (Sum.inl 3), Sum.inl none,
          mkStk Mf Mh
            (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf Mf.tm.k₁ [])
            sh s0 s1 s2⟩ := by
      dsimp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, mkStk]
      have hself : (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq
          sf Mf.tm.k₁ []) Mf.tm.k₁ = [] := by
        dsimp only [Function.update]; rw [dif_pos rfl]
      rw [hself]
      dsimp only [List.head?, List.tail, Option.map_none, isSomeBool, cond_false]
      rw [mkStk_update_inl]
      have hidem : @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq
          (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf Mf.tm.k₁ [])
          Mf.tm.k₁ [] =
          @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf Mf.tm.k₁ [] := by
        funext k; dsimp only [Function.update]
        by_cases hk : k = Mf.tm.k₁
        · subst hk; simp only [dif_pos]
        · simp only [dif_neg hk]
      rw [hidem]
      rfl
    simpa only [List.map_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add] using
      evals_step hst
  | c :: cs, s2 => by
    have hst : (combTM Mf Mh).step
        ⟨some (Sum.inl 2), v,
          mkStk Mf Mh
            (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf Mf.tm.k₁
              (c :: cs))
            sh s0 s1 s2⟩ =
        some ⟨some (Sum.inl 2), Sum.inl (some (Mf.outputAlphabet c)),
          mkStk Mf Mh
            (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf Mf.tm.k₁ cs)
            sh s0 s1 (Mf.outputAlphabet c :: s2)⟩ := by
      dsimp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, mkStk]
      have hself : (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq
          sf Mf.tm.k₁ (c :: cs)) Mf.tm.k₁ = c :: cs := by
        dsimp only [Function.update]; rw [dif_pos rfl]
      rw [hself]
      dsimp only [List.head?, List.tail, Option.map_some, isSomeBool, getBool, cond_true]
      rw [mkStk_update_inl]
      dsimp only [mkStk]
      rw [mkStk_update_2]
      have hidem : @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq
          (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf Mf.tm.k₁
            (c :: cs))
          Mf.tm.k₁ cs =
          @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf Mf.tm.k₁ cs := by
        funext k; dsimp only [Function.update]
        by_cases hk : k = Mf.tm.k₁
        · subst hk; simp only [dif_pos]
        · simp only [dif_neg hk]
      rw [hidem]
      rfl
    have hrest := phase2 sf sh s0 s1 (Sum.inl (some (Mf.outputAlphabet c))) cs
      (Mf.outputAlphabet c :: s2)
    have htr := EvalsToInTime.trans (combTM Mf Mh).step 1 (cs.length + 1) _ _ _
      (evals_step hst) hrest
    simpa only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, Nat.add_comm] using htr

-- Phase 3 (pushF): pop s2, push encoded to Mh.k₀; at end push false terminator & goto 4
def phase3 (sf : ∀ k, List (Mf.tm.Γ k)) (sh : ∀ k, List (Mh.tm.Γ k)) (s0 s1 : List A)
    (v : Combσ Mf Mh) :
    ∀ (s2 : List A) (acc : List (Mh.tm.Γ Mh.tm.k₀)),
      EvalsToInTime (combTM Mf Mh).step
        ⟨some (Sum.inl 3), v,
          mkStk Mf Mh sf
            (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀ acc)
            s0 s1 s2⟩
        (some ⟨some (Sum.inl 4), Sum.inl none,
          mkStk Mf Mh sf
            (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀
              (Mh.inputAlphabet.invFun .bra :: (s2.reverse.map Mh.inputAlphabet.invFun ++ acc)))
            s0 s1 []⟩)
        (s2.length + 1)
  | [], acc => by
    have hst : (combTM Mf Mh).step
        ⟨some (Sum.inl 3), v,
          mkStk Mf Mh sf
            (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀ acc)
            s0 s1 []⟩ =
        some ⟨some (Sum.inl 4), Sum.inl none,
          mkStk Mf Mh sf
            (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀
              (Mh.inputAlphabet.invFun .bra :: acc))
            s0 s1 []⟩ := by
      dsimp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, mkStk, List.head?, List.tail,
        isSomeBool, cond_false]
      rw [mkStk_update_2]
      dsimp only [mkStk]
      rw [mkStk_update_inr_inl]
      have hself : (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq
          sh Mh.tm.k₀ acc) Mh.tm.k₀ = acc := by
        dsimp only [Function.update]; rw [dif_pos rfl]
      have hidem : @Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq
          (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀ acc)
          Mh.tm.k₀ (Mh.inputAlphabet.invFun .bra :: acc) =
          @Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀
            (Mh.inputAlphabet.invFun .bra :: acc) := by
        funext k; dsimp only [Function.update]
        by_cases hk : k = Mh.tm.k₀
        · subst hk; simp only [dif_pos]
        · simp only [dif_neg hk]
      rw [hself, hidem]
      rfl
    simpa only [List.reverse_nil, List.map_nil, List.nil_append, List.length_nil, Nat.zero_add] using
      evals_step hst
  | b :: bs, acc => by
    have hst : (combTM Mf Mh).step
        ⟨some (Sum.inl 3), v,
          mkStk Mf Mh sf
            (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀ acc)
            s0 s1 (b :: bs)⟩ =
        some ⟨some (Sum.inl 3), Sum.inl (some b),
          mkStk Mf Mh sf
            (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀
              (Mh.inputAlphabet.invFun b :: acc))
            s0 s1 bs⟩ := by
      dsimp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, mkStk, List.head?, List.tail,
        isSomeBool, getBool, cond_true]
      rw [mkStk_update_2]
      dsimp only [mkStk]
      rw [mkStk_update_inr_inl]
      have hself : (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq
          sh Mh.tm.k₀ acc) Mh.tm.k₀ = acc := by
        dsimp only [Function.update]; rw [dif_pos rfl]
      have hidem : @Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq
          (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀ acc)
          Mh.tm.k₀ (Mh.inputAlphabet.invFun b :: acc) =
          @Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀
            (Mh.inputAlphabet.invFun b :: acc) := by
        funext k; dsimp only [Function.update]
        by_cases hk : k = Mh.tm.k₀
        · subst hk; simp only [dif_pos]
        · simp only [dif_neg hk]
      rw [hself, hidem]
      rfl
    have hrest := phase3 sf sh s0 s1 (Sum.inl (some b)) bs (Mh.inputAlphabet.invFun b :: acc)
    have htr := EvalsToInTime.trans (combTM Mf Mh).step 1 (bs.length + 1) _ _ _
      (evals_step hst) hrest
    simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append, List.length_cons, Nat.add_comm] using htr

-- Phase 4 (revA): pop s0 into s1
def phase4 (sf : ∀ k, List (Mf.tm.Γ k)) (sh : ∀ k, List (Mh.tm.Γ k)) (s2 : List A)
    (v : Combσ Mf Mh) :
    ∀ (s0 s1 : List A),
      EvalsToInTime (combTM Mf Mh).step
        ⟨some (Sum.inl 4), v, mkStk Mf Mh sf sh s0 s1 s2⟩
        (some ⟨some (Sum.inl 5), Sum.inl none, mkStk Mf Mh sf sh [] (s0.reverse ++ s1) s2⟩)
        (s0.length + 1)
  | [], s1 => by
    have hst : (combTM Mf Mh).step ⟨some (Sum.inl 4), v, mkStk Mf Mh sf sh [] s1 s2⟩ =
        some ⟨some (Sum.inl 5), Sum.inl none, mkStk Mf Mh sf sh [] s1 s2⟩ := by
      dsimp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, mkStk, isSomeBool,
        List.head?, List.tail, cond_false]
      rw [mkStk_update_0]
      rfl
    simpa only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add] using
      evals_step hst
  | b :: bs, s1 => by
    have hst : (combTM Mf Mh).step ⟨some (Sum.inl 4), v, mkStk Mf Mh sf sh (b :: bs) s1 s2⟩ =
        some ⟨some (Sum.inl 4), Sum.inl (some b), mkStk Mf Mh sf sh bs (b :: s1) s2⟩ := by
      dsimp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, mkStk, isSomeBool, getBool,
        List.head?, List.tail, cond_true]
      rw [mkStk_update_0]
      dsimp only [mkStk]
      rw [mkStk_update_1]
      rfl
    have hrest := phase4 sf sh s2 (Sum.inl (some b)) bs (b :: s1)
    have htr := EvalsToInTime.trans (combTM Mf Mh).step 1 (bs.length + 1) _ _ _
      (evals_step hst) hrest
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm] using htr

/-- Prepending `true :: b` for each element of `s1` in reverse produces `delimit` prefix. -/
def delimitPrefix : List A → List A
  | [] => []
  | b :: bs => Computability.Γ'.ket :: b :: delimitPrefix bs

lemma delimit_eq_delimitPrefix_append (l : List A) :
    delimit l = delimitPrefix l ++ [.bra] := by
  induction l with
  | nil => rfl
  | cons b bs ih => simp [delimit, delimitPrefix, ih]

lemma delimitPrefix_append (l₁ l₂ : List A) :
    delimitPrefix (l₁ ++ l₂) = delimitPrefix l₁ ++ delimitPrefix l₂ := by
  induction l₁ with
  | nil => rfl
  | cons b bs ih => simp [delimitPrefix, ih]

-- Phase 5 (pushDelimitA): pop s1, push b then true onto Mh.k₀; when done, start Mh
def phase5 (sf : ∀ k, List (Mf.tm.Γ k)) (sh : ∀ k, List (Mh.tm.Γ k)) (s0 s2 : List A)
    (v : Combσ Mf Mh) :
    ∀ (s1 : List A) (acc : List (Mh.tm.Γ Mh.tm.k₀)),
      EvalsToInTime (combTM Mf Mh).step
        ⟨some (Sum.inl 5), v,
          mkStk Mf Mh sf
            (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀ acc)
            s0 s1 s2⟩
        (some ⟨some (Sum.inr (Sum.inr Mh.tm.main)), Sum.inr (Sum.inr Mh.tm.initialState),
          mkStk Mf Mh sf
            (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀
              ((delimitPrefix s1.reverse).map Mh.inputAlphabet.invFun ++ acc))
            s0 [] s2⟩)
        (s1.length + 1)
  | [], acc => by
    have hst : (combTM Mf Mh).step
        ⟨some (Sum.inl 5), v,
          mkStk Mf Mh sf
            (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀ acc)
            s0 [] s2⟩ =
        some ⟨some (Sum.inr (Sum.inr Mh.tm.main)), Sum.inr (Sum.inr Mh.tm.initialState),
          mkStk Mf Mh sf
            (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀ acc)
            s0 [] s2⟩ := by
      dsimp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, mkStk, isSomeBool,
        List.head?, List.tail, cond_false]
      rw [mkStk_update_1]
      rfl
    simpa only [List.reverse_nil, delimitPrefix, List.map_nil, List.nil_append, List.length_nil,
      Nat.zero_add] using evals_step hst
  | b :: bs, acc => by
    have hst : (combTM Mf Mh).step
        ⟨some (Sum.inl 5), v,
          mkStk Mf Mh sf
            (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀ acc)
            s0 (b :: bs) s2⟩ =
        some ⟨some (Sum.inl 5), Sum.inl (some b),
          mkStk Mf Mh sf
            (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀
              (Mh.inputAlphabet.invFun .ket :: Mh.inputAlphabet.invFun b :: acc))
            s0 bs s2⟩ := by
      dsimp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, mkStk, List.head?, List.tail,
        isSomeBool, getBool, cond_true]
      rw [mkStk_update_1]
      dsimp only [mkStk]
      rw [mkStk_update_inr_inl]
      have hself1 : (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq
          sh Mh.tm.k₀ acc) Mh.tm.k₀ = acc := by
        dsimp only [Function.update]; rw [dif_pos rfl]
      have hidem1 : @Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq
          (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀ acc)
          Mh.tm.k₀ (Mh.inputAlphabet.invFun b :: acc) =
          @Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀
            (Mh.inputAlphabet.invFun b :: acc) := by
        funext k; dsimp only [Function.update]
        by_cases hk : k = Mh.tm.k₀
        · subst hk; simp only [dif_pos]
        · simp only [dif_neg hk]
      rw [hself1, hidem1]
      dsimp only [mkStk]
      rw [mkStk_update_inr_inl]
      have hself2 : (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq
          sh Mh.tm.k₀ (Mh.inputAlphabet.invFun b :: acc)) Mh.tm.k₀ =
          Mh.inputAlphabet.invFun b :: acc := by
        dsimp only [Function.update]; rw [dif_pos rfl]
      have hidem2 : @Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq
          (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀
            (Mh.inputAlphabet.invFun b :: acc))
          Mh.tm.k₀ (Mh.inputAlphabet.invFun .ket :: Mh.inputAlphabet.invFun b :: acc) =
          @Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀
            (Mh.inputAlphabet.invFun .ket :: Mh.inputAlphabet.invFun b :: acc) := by
        funext k; dsimp only [Function.update]
        by_cases hk : k = Mh.tm.k₀
        · subst hk; simp only [dif_pos]
        · simp only [dif_neg hk]
      rw [hself2, hidem2]
      rfl
    have hrest := phase5 sf sh s0 s2 (Sum.inl (some b)) bs
      (Mh.inputAlphabet.invFun .ket :: Mh.inputAlphabet.invFun b :: acc)
    have htr := EvalsToInTime.trans (combTM Mf Mh).step 1 (bs.length + 1) _ _ _
      (evals_step hst) hrest
    simpa only [List.reverse_cons, delimitPrefix_append, delimitPrefix, List.map_append,
      List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append,
      List.length_cons, Nat.add_comm] using htr

/-- Polynomial evaluation on ℕ is monotone. -/
lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [Polynomial.eval_add]
    exact add_le_add ih₁ ih₂
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab n)

/-- Equivalence between the combined machine's input alphabet and Bool. -/
def combInputEquiv : (combTM Mf Mh).Γ (combTM Mf Mh).k₀ ≃ A :=
  Equiv.refl A

lemma initList_comb (l : List A) :
    initList (combTM Mf Mh) (l.map (combInputEquiv Mf Mh).invFun) =
    ⟨some (Sum.inl 0), Sum.inl none, mkStk Mf Mh (emptyF Mf) (emptyH Mh) l [] []⟩ := by
  have hmap : l.map (combInputEquiv Mf Mh).invFun =
      (l : List ((combTM Mf Mh).Γ (combTM Mf Mh).k₀)) := List.map_id l
  rw [hmap]
  dsimp only [initList, combTM]
  congr 1
  funext k
  cases k with
  | inl _ =>
    dsimp only [mkStk, emptyF]; rw [dif_neg (by simp)]
  | inr x =>
    cases x with
    | inl _ =>
      dsimp only [mkStk, emptyH]; rw [dif_neg (by simp)]
    | inr i =>
      fin_cases i
      · dsimp only [mkStk]
        have heq : (Sum.inr (Sum.inr ⟨0, by omega⟩) : CombK Mf Mh) = Sum.inr (Sum.inr 0) := rfl
        rw [dif_pos heq]; rfl
      · dsimp only [mkStk]
        rw [dif_neg (by intro h; injection h with h; injection h with h; exact absurd h (by decide))]
      · dsimp only [mkStk]
        rw [dif_neg (by intro h; injection h with h; injection h with h; exact absurd h (by decide))]

lemma haltList_comb (out : List (Mh.tm.Γ Mh.tm.k₁)) :
    haltList (combTM Mf Mh) out =
    ⟨none, Sum.inl none, mkStk Mf Mh (emptyF Mf) (haltList Mh.tm out).stk [] [] []⟩ := by
  dsimp only [haltList, combTM]
  congr 1
  funext k
  cases k with
  | inl _ =>
    dsimp only [mkStk, emptyF]; rw [dif_neg (by simp)]
  | inr x =>
    cases x with
    | inl k' =>
      dsimp only [mkStk]
      by_cases hk : k' = Mh.tm.k₁
      · subst hk; rw [dif_pos rfl, dif_pos rfl]
      · have hne : (Sum.inr (Sum.inl k') : CombK Mf Mh) ≠ Sum.inr (Sum.inl Mh.tm.k₁) :=
          fun h => hk (Sum.inl.inj (Sum.inr.inj h))
        rw [dif_neg hne, dif_neg hk]
    | inr i =>
      fin_cases i <;> (dsimp only [mkStk]; rw [dif_neg (by simp)])

lemma update_emptyF_eq_initStk (l : List (Mf.tm.Γ Mf.tm.k₀)) :
    @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq (emptyF Mf) Mf.tm.k₀ l =
    (initList Mf.tm l).stk := by
  funext k
  unfold Function.update initList
  dsimp only
  split_ifs with h1
  · subst h1; rfl
  · rfl

lemma update_emptyH_eq_initStk (l : List (Mh.tm.Γ Mh.tm.k₀)) :
    @Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq (emptyH Mh) Mh.tm.k₀ l =
    (initList Mh.tm l).stk := by
  funext k
  unfold Function.update initList
  dsimp only
  split_ifs with h1
  · subst h1; rfl
  · rfl

lemma update_emptyF_eq_haltStk (l : List (Mf.tm.Γ Mf.tm.k₁)) :
    @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq (emptyF Mf) Mf.tm.k₁ l =
    (haltList Mf.tm l).stk := by
  funext k
  unfold Function.update haltList
  dsimp only
  split_ifs with h1
  · subst h1; rfl
  · rfl

/-- The polynomial time bound of the combined machine. -/
noncomputable def combTime : Polynomial ℕ :=
  let Cf := tmMaxPush Mf.tm
  let argPoly := C 1 + C 3 * X + C Cf * Mf.time
  C 6 + C 6 * X + C (2 * Cf + 1) * Mf.time + Mh.time.comp argPoly

/-- Main construction: `TM2ComputableInPolyTime` for `fun x => h (x, f x)`. -/
noncomputable def combComputable :
    TM2ComputableInPolyTime ea ec
      (fun x => h (x, f x)) where
  tm := combTM Mf Mh
  inputAlphabet := combInputEquiv Mf Mh
  outputAlphabet := Mh.outputAlphabet
  time := combTime Mf Mh
  outputsFun x := by
    let la := ea x
    let lb := eb (f x)
    let lc := ec (h (x, f x))
    let Cf := tmMaxPush Mf.tm
    have hf := Mf.outputsFun x
    have hh := Mh.outputsFun (x, f x)
    have hlb_len : lb.length ≤ la.length + Mf.time.eval la.length * Cf := by
      have hlen := outputsInTime_len_le Mf.tm (la.map Mf.inputAlphabet.invFun)
        (lb.map Mf.outputAlphabet.invFun) (Mf.time.eval la.length) hf
      simpa using hlen
    -- Phase 0: copyIn
    have p0 : EvalsToInTime (combTM Mf Mh).step
        (initList (combTM Mf Mh) (la.map (combInputEquiv Mf Mh).invFun))
        (some ⟨some (Sum.inl 1), Sum.inl none,
          mkStk Mf Mh (emptyF Mf) (emptyH Mh) [] la.reverse []⟩)
        (la.length + 1) := by
      have h0 := phase0 Mf Mh (emptyF Mf) (emptyH Mh) [] (Sum.inl none) la []
      rw [initList_comb]
      simpa only [List.append_nil] using h0
    -- Phase 1: dupIn
    have p1 : EvalsToInTime (combTM Mf Mh).step
        ⟨some (Sum.inl 1), Sum.inl none, mkStk Mf Mh (emptyF Mf) (emptyH Mh) [] la.reverse []⟩
        (some ⟨some (Sum.inr (Sum.inl Mf.tm.main)), Sum.inr (Sum.inl Mf.tm.initialState),
          mkStk Mf Mh (initList Mf.tm (la.map Mf.inputAlphabet.invFun)).stk (emptyH Mh) la [] []⟩)
        (la.length + 1) := by
      have h1 := phase1 Mf Mh (emptyF Mf) (emptyH Mh) [] (Sum.inl none) la.reverse []
      simpa only [List.reverse_reverse, List.length_reverse, List.append_nil, emptyF,
        update_emptyF_eq_initStk] using h1
    have p01 := EvalsToInTime.trans (combTM Mf Mh).step _ _ _ _ _ p0 p1
    -- Phase F: simulate Mf
    have hsimF_eq := simF Mf Mh (emptyH Mh) la [] [] hf.steps
      (initList Mf.tm (la.map Mf.inputAlphabet.invFun))
      (haltList Mf.tm (lb.map Mf.outputAlphabet.invFun))
      hf.evals_in_steps Mf.tm.main rfl
    have pF : EvalsToInTime (combTM Mf Mh).step
        ⟨some (Sum.inr (Sum.inl Mf.tm.main)), Sum.inr (Sum.inl Mf.tm.initialState),
          mkStk Mf Mh (initList Mf.tm (la.map Mf.inputAlphabet.invFun)).stk (emptyH Mh) la [] []⟩
        (some ⟨some (Sum.inl 2), Sum.inl none,
          mkStk Mf Mh (haltList Mf.tm (lb.map Mf.outputAlphabet.invFun)).stk (emptyH Mh) la [] []⟩)
        (Mf.time.eval la.length) :=
      ⟨⟨hf.steps, by simpa only [initList, haltList] using hsimF_eq⟩, hf.steps_le_m⟩
    have p01F := EvalsToInTime.trans (combTM Mf Mh).step _ _ _ _ _ p01 pF
    -- Phase 2: revF
    have p2 : EvalsToInTime (combTM Mf Mh).step
        ⟨some (Sum.inl 2), Sum.inl none,
          mkStk Mf Mh (haltList Mf.tm (lb.map Mf.outputAlphabet.invFun)).stk (emptyH Mh) la [] []⟩
        (some ⟨some (Sum.inl 3), Sum.inl none,
          mkStk Mf Mh (emptyF Mf) (emptyH Mh) la [] lb.reverse⟩)
        (lb.length + 1) := by
      have h2 := phase2 Mf Mh (emptyF Mf) (emptyH Mh) la [] (Sum.inl none)
        (lb.map Mf.outputAlphabet.invFun) []
      have hmap_lb : (lb.map Mf.outputAlphabet.invFun).map Mf.outputAlphabet = lb := by
        simp [List.map_map]
      have hempty : @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq
          (emptyF Mf) Mf.tm.k₁ [] = emptyF Mf := by
        funext k; unfold Function.update; split_ifs with hk
        · subst hk; rfl
        · rfl
      simpa only [update_emptyF_eq_haltStk, hempty, hmap_lb, List.append_nil, List.length_map] using h2
    have p01F2 := EvalsToInTime.trans (combTM Mf Mh).step _ _ _ _ _ p01F p2
    -- Phase 3: pushF
    let sh3 := @Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq
      (emptyH Mh) Mh.tm.k₀ (Mh.inputAlphabet.invFun .bra :: lb.map Mh.inputAlphabet.invFun)
    have p3 : EvalsToInTime (combTM Mf Mh).step
        ⟨some (Sum.inl 3), Sum.inl none, mkStk Mf Mh (emptyF Mf) (emptyH Mh) la [] lb.reverse⟩
        (some ⟨some (Sum.inl 4), Sum.inl none, mkStk Mf Mh (emptyF Mf) sh3 la [] []⟩)
        (lb.length + 1) := by
      have h3 := phase3 Mf Mh (emptyF Mf) (emptyH Mh) la [] (Sum.inl none) lb.reverse []
      have hemptyH : @Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq
          (emptyH Mh) Mh.tm.k₀ [] = emptyH Mh := by
        funext k; unfold Function.update; split_ifs with hk
        · subst hk; rfl
        · rfl
      simpa only [sh3, hemptyH, List.reverse_reverse, List.length_reverse, List.append_nil] using h3
    have p01F23 := EvalsToInTime.trans (combTM Mf Mh).step _ _ _ _ _ p01F2 p3
    -- Phase 4: revA
    have p4 : EvalsToInTime (combTM Mf Mh).step
        ⟨some (Sum.inl 4), Sum.inl none, mkStk Mf Mh (emptyF Mf) sh3 la [] []⟩
        (some ⟨some (Sum.inl 5), Sum.inl none, mkStk Mf Mh (emptyF Mf) sh3 [] la.reverse []⟩)
        (la.length + 1) := by
      have h4 := phase4 Mf Mh (emptyF Mf) sh3 [] (Sum.inl none) la []
      simpa only [List.append_nil] using h4
    have p01F234 := EvalsToInTime.trans (combTM Mf Mh).step _ _ _ _ _ p01F23 p4
    -- Phase 5: pushDelimitA
    have hpair_enc : pair ea eb (x, f x) = delimit la ++ lb := rfl
    have hmh_in : (delimitPrefix la).map Mh.inputAlphabet.invFun ++
        (Mh.inputAlphabet.invFun .bra :: lb.map Mh.inputAlphabet.invFun) =
        (pair ea eb (x, f x)).map Mh.inputAlphabet.invFun := by
      rw [hpair_enc, delimit_eq_delimitPrefix_append]
      simp [List.map_append, List.append_assoc]
    have p5 : EvalsToInTime (combTM Mf Mh).step
        ⟨some (Sum.inl 5), Sum.inl none, mkStk Mf Mh (emptyF Mf) sh3 [] la.reverse []⟩
        (some ⟨some (Sum.inr (Sum.inr Mh.tm.main)), Sum.inr (Sum.inr Mh.tm.initialState),
          mkStk Mf Mh (emptyF Mf)
            (initList Mh.tm ((pair ea eb (x, f x)).map Mh.inputAlphabet.invFun)).stk [] [] []⟩)
        (la.length + 1) := by
      have h5 := phase5 Mf Mh (emptyF Mf) (emptyH Mh) [] [] (Sum.inl none) la.reverse
        (Mh.inputAlphabet.invFun .bra :: lb.map Mh.inputAlphabet.invFun)
      simpa only [sh3, List.reverse_reverse, List.length_reverse, hmh_in,
        update_emptyH_eq_initStk] using h5
    have p01F2345 := EvalsToInTime.trans (combTM Mf Mh).step _ _ _ _ _ p01F234 p5
    -- Phase H: simulate Mh
    have hsimH_eq := simH Mf Mh (emptyF Mf) [] [] [] hh.steps
      (initList Mh.tm ((pair ea eb (x, f x)).map Mh.inputAlphabet.invFun))
      (haltList Mh.tm (lc.map Mh.outputAlphabet.invFun))
      hh.evals_in_steps Mh.tm.main rfl
    have pH : EvalsToInTime (combTM Mf Mh).step
        ⟨some (Sum.inr (Sum.inr Mh.tm.main)), Sum.inr (Sum.inr Mh.tm.initialState),
          mkStk Mf Mh (emptyF Mf)
            (initList Mh.tm ((pair ea eb (x, f x)).map Mh.inputAlphabet.invFun)).stk [] [] []⟩
        (some (haltList (combTM Mf Mh) (lc.map Mh.outputAlphabet.invFun)))
        (Mh.time.eval (pair ea eb (x, f x)).length) :=
      ⟨⟨hh.steps, Eq.trans hsimH_eq
        (congrArg some (haltList_comb Mf Mh (lc.map Mh.outputAlphabet.invFun)).symm)⟩, hh.steps_le_m⟩
    have pAll := EvalsToInTime.trans (combTM Mf Mh).step _ _ _ _ _ p01F2345 pH
    -- Bound total time by combTime.eval la.length
    have hpair_len : (pair ea eb (x, f x)).length ≤ 1 + 3 * la.length + Cf * Mf.time.eval la.length := by
      rw [hpair_enc, List.length_append, length_delimit]
      have : Mf.time.eval la.length * Cf = Cf * Mf.time.eval la.length := Nat.mul_comm _ _
      omega
    have hmh_bound : Mh.time.eval (pair ea eb (x, f x)).length ≤
        (Mh.time.comp (C 1 + C 3 * X + C Cf * Mf.time)).eval la.length := by
      rw [Polynomial.eval_comp]
      have heval : (C 1 + C 3 * X + C Cf * Mf.time).eval la.length =
          1 + 3 * la.length + Cf * Mf.time.eval la.length := by
        simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
      rw [heval]
      exact poly_eval_mono Mh.time hpair_len
    have htime_bound :
        Mh.time.eval (pair ea eb (x, f x)).length +
          ((la.length + 1) + ((la.length + 1) + ((lb.length + 1) +
            ((lb.length + 1) + (Mf.time.eval la.length + ((la.length + 1) + (la.length + 1))))))) ≤
        (combTime Mf Mh).eval la.length := by
      have hct : (combTime Mf Mh).eval la.length =
          6 + 6 * la.length + (2 * Cf + 1) * Mf.time.eval la.length +
            (Mh.time.comp (C 1 + C 3 * X + C Cf * Mf.time)).eval la.length := by
        simp [combTime, Cf, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
      rw [hct]
      have hcomm : Mf.time.eval la.length * Cf = Cf * Mf.time.eval la.length := Nat.mul_comm _ _
      have h2lb : 2 * lb.length ≤ 2 * la.length + 2 * Cf * Mf.time.eval la.length := by
        have := Nat.mul_le_mul_left 2 hlb_len
        linarith
      linarith
    exact evals_le pAll htime_bound

end CombinedMachine

end RoutingPairing

namespace RoutingTransducer
open Turing Function

inductive Port | input | buffer | output deriving DecidableEq
instance : Fintype Port := ⟨{.input,.buffer,.output}, by intro k; cases k <;> simp⟩
abbrev Alp (A B : Type) : Port → Type
  | .input => A
  | .buffer | .output => B
inductive Label (Q A : Type) | scan (q : Q) | emit (q : Q) (a : A) | finish (q : Q) | restore deriving Fintype
abbrev Reg (A B : Type) := Option A × Option B
abbrev Code (A B Q : Type) := TM2.Stmt (Alp A B) (Label Q A) (Reg A B)

structure Spec (A B Q : Type) where
  initial : Q
  read : Q → A → Q × List B
  tail : Q → List B

def next (q : Label Q A) : Code A B Q := .load (fun _ => (none,none)) (.goto (fun _ => q))
def halt : Code A B Q := .load (fun _ => (none,none)) .halt

def write (rev : Bool) (xs : List B) (p : Code A B Q) : Code A B Q :=
  xs.foldr (fun b t => if rev then .push .output (fun _ => b) t else .push .buffer (fun _ => b) t) p

def prog [Inhabited B] (m : Spec A B Q) (rev : Bool) : Label Q A → Code A B Q
  | .scan q => .pop .input (fun _ a => (a,none)) (.goto (fun r => r.1.elim (.finish q) (.emit q)))
  | .emit q a => write rev (m.read q a).2 (next (.scan (m.read q a).1))
  | .finish q => write rev (m.tail q) (if rev then halt else next .restore)
  | .restore => .pop .buffer (fun _ b => (none,b)) (.branch (fun r => r.2.isSome)
      (.push .output (fun r => r.2.getD default) (next .restore)) halt)

def machine [Fintype A] [Fintype B] [Fintype Q] [Inhabited B] (m : Spec A B Q) (rev : Bool) : FinTM2 where
  K := Port
  k₀ := .input
  k₁ := .output
  Γ := Alp A B
  Λ := Label Q A
  main := .scan m.initial
  σ := Reg A B
  initialState := (none,none)
  Γk₀Fin := inferInstanceAs (Fintype A)
  m := prog m rev

structure Tapes (A B : Type) where
  inp : List A
  buf : List B
  out : List B
def Tapes.get (x : Tapes A B) : ∀ j, List (Alp A B j)
  | .input => x.inp
  | .buffer => x.buf
  | .output => x.out

theorem input_update (x : Tapes A B) (l : List A) :
    update x.get .input l = ({x with inp:=l}:Tapes A B).get := by funext j; cases j <;> rfl
theorem buffer_update (x : Tapes A B) (l : List B) :
    update x.get .buffer l = ({x with buf:=l}:Tapes A B).get := by funext j; cases j <;> rfl
theorem output_update (x : Tapes A B) (l : List B) :
    update x.get .output l = ({x with out:=l}:Tapes A B).get := by funext j; cases j <;> rfl

def stage (rev : Bool) (s : List A) (acc : List B) : Tapes A B :=
  if rev then ⟨s,[],acc⟩ else ⟨s,acc,[]⟩

theorem write_spec (rev : Bool) (ys : List B) (p : Code A B Q) (r : Reg A B) (s : List A) (acc : List B) :
    TM2.stepAux (write rev ys p) r (stage rev s acc).get =
      TM2.stepAux p r (stage rev s (ys.reverse++acc)).get := by
  induction ys generalizing acc with
  | nil => simp only [write,List.foldr_nil,List.reverse_nil,List.nil_append]
  | cons b bs ih =>
    cases rev with
    | false =>
      change TM2.stepAux (write false bs p) r (update (stage false s acc).get .buffer (b::acc)) = _
      rw [buffer_update]
      simpa [stage,List.reverse_cons,List.append_assoc] using ih (b::acc)
    | true =>
      change TM2.stepAux (write true bs p) r (update (stage true s acc).get .output (b::acc)) = _
      rw [output_update]
      simpa [stage,List.reverse_cons,List.append_assoc] using ih (b::acc)

def walk (m : Spec A B Q) : Q → List A → Q × List B
  | q, [] => (q,[])
  | q, a::as =>
    let z := m.read q a
    let t := walk m z.1 as
    (t.1,z.2++t.2)

def run (m : Spec A B Q) (s : List A) :=
  let z := walk m m.initial s
  z.2++m.tail z.1

section
variable [Fintype A] [Fintype B] [Fintype Q] [Inhabited B] (m : Spec A B Q) (rev : Bool)

def cfg (q : Option (Label Q A)) (s : Tapes A B) (r : Reg A B := (none,none)) : (machine m rev).Cfg :=
  ⟨q,r,s.get⟩
def Runs (n : ℕ) (x y : (machine m rev).Cfg) : Prop :=
  (flip Option.bind (machine m rev).step)^[n] (some x)=some y
theorem trans {i j : ℕ} {x y z : (machine m rev).Cfg} (h : Runs m rev i x y) (g : Runs m rev j y z) :
    Runs m rev (i+j) x z := by unfold Runs at *; rwa [Nat.add_comm,iterate_add_apply,h]

theorem scan_done (q : Q) (acc : List B) : Runs m rev 1 (cfg m rev (some (.scan q)) (stage rev [] acc))
    (cfg m rev (some (.finish q)) (stage rev [] acc)) := by
  cases rev with
  | false =>
    change some (TM2.Cfg.mk (some (.finish q)) (none,none) (update (stage false [] acc).get .input [])) = some (cfg m false _ _)
    rw [input_update]; rfl
  | true =>
    change some (TM2.Cfg.mk (some (.finish q)) (none,none) (update (stage true [] acc).get .input [])) = some (cfg m true _ _)
    rw [input_update]; rfl

theorem scan_one (q : Q) (a : A) (as : List A) (acc : List B) :
    Runs m rev 2 (cfg m rev (some (.scan q)) (stage rev (a::as) acc))
      (cfg m rev (some (.scan (m.read q a).1)) (stage rev as ((m.read q a).2.reverse++acc))) := by
  have h : Runs m rev 1 (cfg m rev (some (.scan q)) (stage rev (a::as) acc))
      (cfg m rev (some (.emit q a)) (stage rev as acc) (some a,none)) := by
    cases rev with
    | false =>
      change some (TM2.Cfg.mk (some (.emit q a)) (some a,none) (update (stage false (a::as) acc).get .input as)) = some (cfg m false _ _ _)
      rw [input_update]; rfl
    | true =>
      change some (TM2.Cfg.mk (some (.emit q a)) (some a,none) (update (stage true (a::as) acc).get .input as)) = some (cfg m true _ _ _)
      rw [input_update]; rfl
  apply trans m rev (j:=1) h
  change some (TM2.stepAux (write rev (m.read q a).2 (next _)) _ (stage rev as acc).get) = _
  rw [write_spec]; rfl

theorem scan_all (q : Q) (s : List A) (acc : List B) :
    Runs m rev (2*s.length+1) (cfg m rev (some (.scan q)) (stage rev s acc))
      (cfg m rev (some (.finish (walk m q s).1)) (stage rev [] ((walk m q s).2.reverse++acc))) := by
  induction s generalizing q acc with
  | nil => simpa [walk] using scan_done m rev q acc
  | cons a as ih =>
    have h := trans m rev (scan_one m rev q a as acc) (ih (m.read q a).1 ((m.read q a).2.reverse++acc))
    convert h using 1
    · simp; omega
    · simp [walk,List.reverse_append,List.append_assoc]

end
end RoutingTransducer

namespace RoutingTransducer
open Turing Function
section
variable [Fintype A] [Fintype B] [Fintype Q] [Inhabited B] (m : Spec A B Q)

theorem restore_all (xs out : List B) :
    Runs m false (xs.length+1) (cfg m false (some .restore) ⟨[],xs,out⟩)
      (cfg m false none ⟨[],[],xs.reverse++out⟩) := by
  induction xs generalizing out with
  | nil =>
    change some (TM2.Cfg.mk none (none,none) (update (Tapes.get (⟨[],[],out⟩ : Tapes A B)) .buffer [])) = some (cfg m false _ _)
    rw [buffer_update]; rfl
  | cons b bs ih =>
    have step : Runs m false 1 (cfg m false (some .restore) ⟨[],b::bs,out⟩)
        (cfg m false (some .restore) ⟨[],bs,b::out⟩) := by
      change some (TM2.Cfg.mk (some .restore) (none,none) (update (update (Tapes.get (⟨[],b::bs,out⟩ : Tapes A B)) .buffer bs) .output (b::out))) = some (cfg m false _ _)
      rw [buffer_update,output_update]; rfl
    simpa [List.reverse_cons,List.append_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      trans m false step (ih (b::out))

theorem finish_one (rev : Bool) (q : Q) (acc : List B) :
    Runs m rev 1 (cfg m rev (some (.finish q)) (stage rev [] acc))
      (cfg m rev (if rev then none else some .restore) (stage rev [] ((m.tail q).reverse++acc))) := by
  change some (TM2.stepAux (write rev (m.tail q) _) _ (stage rev [] acc).get) = _
  rw [write_spec]; cases rev <;> rfl

def ticks (rev : Bool) (s : List A) :=
  2*s.length+2+(if rev then 0 else (run m s).length+1)

theorem full_run (rev : Bool) (s : List A) :
    Runs m rev (ticks m rev s) (cfg m rev (some (.scan m.initial)) ⟨s,[],[]⟩)
      (cfg m rev none ⟨[],[],if rev then (run m s).reverse else run m s⟩) := by
  have h := trans m rev (scan_all m rev m.initial s [])
    (finish_one m rev (walk m m.initial s).1 ((walk m m.initial s).2.reverse++[]))
  cases rev with
  | true => simpa [ticks,stage,run,List.reverse_append] using h
  | false =>
    have hh : Runs m false (2*s.length+2) (cfg m false (some (.scan m.initial)) ⟨s,[],[]⟩)
        (cfg m false (some .restore) ⟨[],(run m s).reverse,[]⟩) := by
      simpa [stage,run,List.reverse_append] using h
    simpa [ticks] using trans m false hh (restore_all m (run m s).reverse [])

theorem init_eq (rev : Bool) (w : List A) : initList (machine m rev) w =
    cfg m rev (some (.scan m.initial)) ⟨w,[],[]⟩ := by
  unfold initList cfg; congr 1; funext j; cases j <;> rfl
theorem halt_eq (rev : Bool) (w : List B) : haltList (machine m rev) w =
    cfg m rev none ⟨[],[],w⟩ := by
  unfold haltList cfg; congr 1; funext j; cases j <;> rfl

noncomputable def cap : ℕ := by
  classical exact (Finset.univ : Finset (Q×A)).sup (fun x => (m.read x.1 x.2).2.length) +
    (Finset.univ : Finset Q).sup (fun q => (m.tail q).length)

theorem walk_bound (q : Q) (s : List A) : (walk m q s).2.length ≤ cap m*s.length := by
  classical
  induction s generalizing q with
  | nil => simp [walk]
  | cons a as ih =>
    have h := Finset.le_sup (f:=fun x : Q×A => (m.read x.1 x.2).2.length) (Finset.mem_univ (q,a))
    have hl : (m.read q a).2.length ≤ cap m := le_trans h (Nat.le_add_right _ _)
    simpa [walk,Nat.mul_add,Nat.add_comm] using Nat.add_le_add hl (ih (m.read q a).1)

theorem tick_bound (rev : Bool) (s : List A) : ticks m rev s ≤ (cap m+2)*s.length+(cap m+3) := by
  classical
  have h := Finset.le_sup (f:=fun q : Q => (m.tail q).length) (Finset.mem_univ (walk m m.initial s).1)
  have ht : (m.tail (walk m m.initial s).1).length ≤ cap m := le_trans h (Nat.le_add_left _ _)
  have hv := walk_bound m m.initial s
  cases rev <;> simp [ticks,run,Nat.add_mul] <;> omega

noncomputable def computable (rev : Bool) {X Y : Type} {ea : X → List A} {eb : Y → List B}
    {f : X → Y} (hf : ∀ x, (if rev then (run m (ea x)).reverse else run m (ea x))=eb (f x)) :
    TM2ComputableInPolyTime ea eb f where
  tm := machine m rev
  inputAlphabet := Equiv.refl A
  outputAlphabet := Equiv.refl B
  time := Polynomial.C (cap m+2)*Polynomial.X+Polynomial.C (cap m+3)
  outputsFun := by
    intro x
    refine { steps := ticks m rev (ea x), evals_in_steps := ?_, steps_le_m := ?_ }
    · have hr := full_run m rev (ea x)
      rw [hf] at hr
      change Runs m rev _ (initList _ _) (haltList _ _)
      rw [← init_eq,← halt_eq] at hr
      exact (congrArg₂ (fun (u : List A) (v : List B) => Runs m rev _ (initList _ u) (haltList _ v))
        (List.map_id (ea x)) (List.map_id (eb (f x)))).mpr hr
    · simpa using tick_bound m rev (ea x)
end
end RoutingTransducer

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/




/-! Runs of exactly n steps of a partial step function, and a statement of one of Mathlib's
multi-stack machines (`Turing.TM2`)
placed in a larger machine with more labels. -/



namespace Groundwork.TM

open Turing

/-! ### Runs of exactly n steps -/

/-- n steps of f lead from a to b. -/
def Run {C : Type} (f : C → Option C) : C → ℕ → C → Prop
  | a, 0, b => a = b
  | a, n + 1, b => ∃ c, f a = some c ∧ Run f c n b

theorem Run.one {C : Type} {f : C → Option C} {a b : C} (h : f a = some b) : Run f a 1 b := ⟨b, h, rfl⟩

theorem Run.trans {C : Type} {f : C → Option C} : ∀ {m : ℕ} {a b c : C} {n : ℕ}, Run f a m b → Run f b n c → Run f a (m + n) c
  | 0, _, _, _, n, h, h' => by cases h; simpa using h'
  | m + 1, _, _, _, n, ⟨d, hd, h⟩, h' => by
    rw [Nat.add_right_comm]
    exact ⟨d, hd, h.trans h'⟩

/-- The same in Mathlib's form (`StateTransition.EvalsTo`): n iterations of `flip bind f` lead from
`some a` to `some b`. -/
theorem Run.iterate {C : Type} {f : C → Option C} : ∀ {n : ℕ} {a b : C}, Run f a n b → (flip bind f)^[n] (some a) = some b
  | 0, _, _, h => by cases h; rfl
  | n + 1, a, b, ⟨c, hc, h⟩ => by
    rw [Function.iterate_succ_apply]
    have : flip bind f (some a) = some c := hc
    rw [this]; exact h.iterate

variable {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type}

/-! ### A statement placed in a larger machine -/

section place

variable {Λ Λ' : Type} (ι : Λ → Λ') (e : Option Λ')

/-- Labels are carried along ι; where the statement would halt, the larger machine goes on at e (or
halts if e = none). -/
def place : TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ' σ
  | .push k f q => .push k f (place q)
  | .peek k f q => .peek k f (place q)
  | .pop k f q => .pop k f (place q)
  | .load f q => .load f (place q)
  | .branch p q₁ q₂ => .branch p (place q₁) (place q₂)
  | .goto l => .goto (ι ∘ l)
  | .halt => match e with
    | some e => .goto fun _ => e
    | none => .halt

/-- The same for configurations. -/
def placeCfg (c : TM2.Cfg Γ Λ σ) : TM2.Cfg Γ Λ' σ := ⟨c.l.elim e (some ∘ ι), c.var, c.stk⟩

theorem stepAux_place (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (place ι e q) v S = placeCfg ι e (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih _ _
  | branch p _ _ ih₁ ih₂ => simp only [place, TM2.stepAux, ih₁, ih₂]; cases p v <;> rfl
  | goto => rfl
  | halt => cases e <;> rfl

/-- If the larger machine M' holds the placed statements of M, every run of M is a run of M' of the
same length. -/
theorem run_place {M : Λ → TM2.Stmt Γ Λ σ} {M' : Λ' → TM2.Stmt Γ Λ' σ} (hM : ∀ l, M' (ι l) = place ι e (M l)) :
    ∀ {n : ℕ} {a b : TM2.Cfg Γ Λ σ}, Run (TM2.step M) a n b → Run (TM2.step M') (placeCfg ι e a) n (placeCfg ι e b)
  | 0, _, _, h => by cases h; exact rfl
  | n + 1, ⟨none, v, S⟩, b, ⟨c, hc, _⟩ => by simp [TM2.step] at hc
  | n + 1, ⟨some l, v, S⟩, b, ⟨c, hc, h⟩ => by
    refine ⟨placeCfg ι e c, ?_, run_place hM h⟩
    simp only [TM2.step, Option.some.injEq] at hc
    simp only [placeCfg, Option.elim, Function.comp, TM2.step, hM, stepAux_place, hc]

end place

end Groundwork.TM

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/




/-! Fragments: programs of multi-stack machines over fixed stacks, alphabets and local state; they
differ in their labels only.
So gluing is a matter of labels: one after the other, a choice between two, a loop. -/



namespace Groundwork.TM

open Turing

variable {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type}

/-- A fragment: a finite set of labels, a first label, a program. -/
structure Frag (Γ : K → Type) (σ : Type) where
  /-- the labels -/
  Λ : Type
  [fin : Fintype Λ]
  /-- the first label -/
  entry : Λ
  /-- the program -/
  m : Λ → TM2.Stmt Γ Λ σ

instance (P : Frag Γ σ) : Fintype P.Λ := P.fin

/-- From its first label, with local state v and stacks S, the fragment halts after exactly n steps
with local state v and
stacks S'. -/
def Frag.Runs (P : Frag Γ σ) (v : σ) (S : ∀ k, List (Γ k)) (n : ℕ) (S' : ∀ k, List (Γ k)) : Prop :=
  Run (TM2.step P.m) ⟨some P.entry, v, S⟩ n ⟨none, v, S'⟩

/-- P, then Q. -/
def Frag.seq (P Q : Frag Γ σ) : Frag Γ σ where
  Λ := P.Λ ⊕ Q.Λ
  entry := .inl P.entry
  m
    | .inl l => place Sum.inl (some (.inr Q.entry)) (P.m l)
    | .inr l => place Sum.inr none (Q.m l)

/-- A run of P followed by a run of Q is a run of `P.seq Q`; the numbers of steps add up. -/
theorem Frag.seq_runs {P Q : Frag Γ σ} {v : σ} {S S' S'' : ∀ k, List (Γ k)} {n n' : ℕ} (hP : P.Runs v S n S')
    (hQ : Q.Runs v S' n' S'') : (P.seq Q).Runs v S (n + n') S'' :=
  (run_place (M' := (P.seq Q).m) Sum.inl (some (.inr Q.entry)) (fun _ => rfl) hP).trans
    (run_place (M' := (P.seq Q).m) Sum.inr none (fun _ => rfl) hQ)

/-- One step of a larger machine at a label that holds a placed statement. -/
theorem run_head {Λ Λ' : Type} {M' : Λ' → TM2.Stmt Γ Λ' σ} (ι : Λ → Λ') (e : Option Λ') {l' : Λ'} {q : TM2.Stmt Γ Λ σ}
    (hM : M' l' = place ι e q) {v : σ} {S : ∀ k, List (Γ k)} {c : TM2.Cfg Γ Λ σ} (h : TM2.stepAux q v S = c) :
    Run (TM2.step M') ⟨some l', v, S⟩ 1 (placeCfg ι e c) :=
  Run.one (by simp only [TM2.step, hM, stepAux_place, h])

/-- One statement without jumps. -/
def Frag.ofStmt (q : TM2.Stmt Γ Empty σ) : Frag Γ σ where
  Λ := Unit
  entry := ()
  m _ := place Empty.elim none q

/-- If the statement halts with the local state unchanged, the fragment runs in one step. -/
theorem Frag.ofStmt_runs {q : TM2.Stmt Γ Empty σ} {v : σ} {S S' : ∀ k, List (Γ k)}
    (h : TM2.stepAux q v S = ⟨none, v, S'⟩) : (Frag.ofStmt q).Runs v S 1 S' :=
  run_head (M' := (Frag.ofStmt q).m) (l' := ()) Empty.elim none rfl h

/-- A head statement that ends in `goto true`, `goto false` or `halt`; then P, or Q, or nothing. -/
def Frag.branch (q : TM2.Stmt Γ Bool σ) (P Q : Frag Γ σ) : Frag Γ σ where
  Λ := Unit ⊕ (P.Λ ⊕ Q.Λ)
  entry := .inl ()
  m
    | .inl _ => place (fun b : Bool => if b then .inr (.inl P.entry) else .inr (.inr Q.entry)) none q
    | .inr (.inl l) => place (fun l => .inr (.inl l)) none (P.m l)
    | .inr (.inr l) => place (fun l => .inr (.inr l)) none (Q.m l)

/-- If the head ends in `goto true`, the branch takes one step and then runs as P. -/
theorem Frag.branch_runs_true {q : TM2.Stmt Γ Bool σ} {P Q : Frag Γ σ} {v : σ} {S S₁ S' : ∀ k, List (Γ k)} {n : ℕ}
    (h : TM2.stepAux q v S = ⟨some true, v, S₁⟩) (hP : P.Runs v S₁ n S') : (Frag.branch q P Q).Runs v S (n + 1) S' := by
  rw [Nat.add_comm n 1]
  exact (run_head (M' := (Frag.branch q P Q).m) (l' := Sum.inl ()) _ none rfl h).trans
    (run_place (M' := (Frag.branch q P Q).m) (fun l => Sum.inr (Sum.inl l)) none (fun _ => rfl) hP)

/-- If the head ends in `goto false`, the branch takes one step and then runs as Q. -/
theorem Frag.branch_runs_false {q : TM2.Stmt Γ Bool σ} {P Q : Frag Γ σ} {v : σ} {S S₁ S' : ∀ k, List (Γ k)} {n : ℕ}
    (h : TM2.stepAux q v S = ⟨some false, v, S₁⟩) (hQ : Q.Runs v S₁ n S') : (Frag.branch q P Q).Runs v S (n + 1) S' := by
  rw [Nat.add_comm n 1]
  exact (run_head (M' := (Frag.branch q P Q).m) (l' := Sum.inl ()) _ none rfl h).trans
    (run_place (M' := (Frag.branch q P Q).m) (fun l => Sum.inr (Sum.inr l)) none (fun _ => rfl) hQ)

/-- A loop: the head statement ends in `halt` (leave the loop) or in `goto ()` (the body, then the
head again). -/
def Frag.loop (q : TM2.Stmt Γ Unit σ) (B : Frag Γ σ) : Frag Γ σ where
  Λ := Unit ⊕ B.Λ
  entry := .inl ()
  m
    | .inl _ => place (fun _ => .inr B.entry) none q
    | .inr l => place Sum.inr (some (.inl ())) (B.m l)

/-- If the head halts, the loop ends after one step. -/
theorem Frag.loop_runs_exit {q : TM2.Stmt Γ Unit σ} {B : Frag Γ σ} {v : σ} {S S' : ∀ k, List (Γ k)}
    (h : TM2.stepAux q v S = ⟨none, v, S'⟩) : (Frag.loop q B).Runs v S 1 S' :=
  run_head (M' := (Frag.loop q B).m) (l' := Sum.inl ()) _ none rfl h

/-- If the head ends in `goto ()`, the loop takes one step, runs the body, then runs as the loop
again. -/
theorem Frag.loop_runs_iter {q : TM2.Stmt Γ Unit σ} {B : Frag Γ σ} {v : σ} {S S₁ S₂ S' : ∀ k, List (Γ k)} {n m : ℕ}
    (h : TM2.stepAux q v S = ⟨some (), v, S₁⟩) (hB : B.Runs v S₁ n S₂) (hL : (Frag.loop q B).Runs v S₂ m S') :
    (Frag.loop q B).Runs v S (1 + n + m) S' :=
  ((run_head (M' := (Frag.loop q B).m) (l' := Sum.inl ()) _ none rfl h).trans
    (run_place (M' := (Frag.loop q B).m) Sum.inr (some (Sum.inl ())) (fun _ => rfl) hB)).trans hL

/-! ### Runs with an upper bound on the number of steps. The local state is an optional symbol, `none` before and after. -/

section within

variable {τ : Type}

/-- P leads from S to S' within t steps (local state none before and after). -/
def Frag.Within (P : Frag Γ (Option τ)) (S : ∀ k, List (Γ k)) (t : ℕ) (S' : ∀ k, List (Γ k)) : Prop :=
  ∃ n ≤ t, P.Runs none S n S'

theorem Frag.Within.mono {P : Frag Γ (Option τ)} {S S' : ∀ k, List (Γ k)} {t t' : ℕ} (h : P.Within S t S') (ht : t ≤ t') :
    P.Within S t' S' := by
  obtain ⟨n, hn, hr⟩ := h
  exact ⟨n, hn.trans ht, hr⟩

theorem Frag.Within.seq {P Q : Frag Γ (Option τ)} {S S' S'' : ∀ k, List (Γ k)} {t t' : ℕ} (h : P.Within S t S')
    (h' : Q.Within S' t' S'') : (P.seq Q).Within S (t + t') S'' := by
  obtain ⟨n, hn, hr⟩ := h
  obtain ⟨n', hn', hr'⟩ := h'
  exact ⟨n + n', Nat.add_le_add hn hn', Frag.seq_runs hr hr'⟩

theorem Frag.Within.of_runs {P : Frag Γ (Option τ)} {S S' : ∀ k, List (Γ k)} {n : ℕ} (h : P.Runs none S n S') :
    P.Within S n S' := ⟨n, le_rfl, h⟩

end within

end Groundwork.TM

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/






/-! The universal data of the machines: binary trees whose leaves are bits or empty, written with
two brackets. A word read
from the other end, its brackets exchanged, is the code of the mirrored tree; so an item that was
moved symbol by symbol to
another stack is again an item. -/



namespace Groundwork.TM

/-- Bits and two brackets. -/
inductive Sym | bit (b : Bool) | L | R
  deriving DecidableEq

instance : Fintype Sym := ⟨{.bit false, .bit true, .L, .R}, fun x => by rcases x with (_ | _) | _ | _ <;> simp⟩

@[simp] theorem beq_RL : (Sym.R == Sym.L) = false := by decide
@[simp] theorem beq_LR : (Sym.L == Sym.R) = false := by decide
@[simp] theorem beq_bL (b : Bool) : (Sym.bit b == Sym.L) = false := by cases b <;> decide
@[simp] theorem beq_bR (b : Bool) : (Sym.bit b == Sym.R) = false := by cases b <;> decide

/-- Binary trees whose leaves are bits or empty. -/
inductive V | nil | bit (b : Bool) | cons (x y : V)

/-- The code of a tree: ⟨⟩ for nil, the bit for a bit, ⟨ code x, code y ⟩ for cons x y. -/
def code : V → List Sym
  | .nil => [.L, .R]
  | .bit b => [.bit b]
  | .cons x y => .L :: (code x ++ code y ++ [.R])

/-- The other bracket. -/
def Sym.flip : Sym → Sym
  | .L => .R
  | .R => .L
  | s => s

/-- A word read from the other end, its brackets exchanged. -/
def mirror (w : List Sym) : List Sym := (w.map Sym.flip).reverse

theorem mirror_mirror (w : List Sym) : mirror (mirror w) = w := by
  have h : ∀ s : Sym, s.flip.flip = s := fun s => by cases s <;> rfl
  simp [mirror, List.map_reverse, Function.comp_def, h]

@[simp] theorem length_mirror (w : List Sym) : (mirror w).length = w.length := by simp [mirror]

/-- The mirrored tree. -/
def V.mir : V → V
  | .nil => .nil
  | .bit b => .bit b
  | .cons x y => .cons y.mir x.mir

/-- The code of the mirrored tree is the mirrored code. -/
theorem code_mir (x : V) : code x.mir = mirror (code x) := by
  induction x with
  | nil => rfl
  | bit b => rfl
  | cons x y ihx ihy => simp [V.mir, code, ihx, ihy, mirror, Sym.flip]

end Groundwork.TM

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/





/-! The four work stacks of all fragments, and a normal form for their contents. -/



namespace Groundwork.TM

open Turing

/-- The work stacks: the main stack, two to park items on, and the counter of open brackets. -/
inductive Stk | main | a | b | cnt
  deriving DecidableEq

instance : Fintype Stk := ⟨{.main, .a, .b, .cnt}, fun x => by cases x <;> simp⟩

/-- Fragments over the work stacks. The local state is the symbol just popped; it is `none` between
fragments. -/
abbrev Fr := Frag (fun _ : Stk => Sym) (Option Sym)

/-- The contents of the four stacks. -/
def st (M A B N : List Sym) : Stk → List Sym
  | .main => M
  | .a => A
  | .b => B
  | .cnt => N

section
variable (M A B N W : List Sym)
@[simp] theorem st_main : st M A B N .main = M := rfl
@[simp] theorem st_a : st M A B N .a = A := rfl
@[simp] theorem st_b : st M A B N .b = B := rfl
@[simp] theorem st_cnt : st M A B N .cnt = N := rfl
@[simp] theorem upd_main : Function.update (st M A B N) .main W = st W A B N := by
  funext k; cases k <;> simp [Function.update, st]
@[simp] theorem upd_a : Function.update (st M A B N) .a W = st M W B N := by
  funext k; cases k <;> simp [Function.update, st]
@[simp] theorem upd_b : Function.update (st M A B N) .b W = st M A W N := by
  funext k; cases k <;> simp [Function.update, st]
end

end Groundwork.TM

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/




/-! A fragment written for few stacks, run on some of the stacks of a machine with more: stacks are
renamed along an injective
map, and the stacks outside its image are not touched. All stacks have one alphabet A. -/



namespace Groundwork.TM

open Turing

variable {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂] {A Λ σ : Type} (φ : K₁ → K₂)

/-- The statement on the renamed stacks. -/
def renK : TM2.Stmt (fun _ : K₁ => A) Λ σ → TM2.Stmt (fun _ : K₂ => A) Λ σ
  | .push k f q => .push (φ k) f (renK q)
  | .peek k f q => .peek (φ k) f (renK q)
  | .pop k f q => .pop (φ k) f (renK q)
  | .load f q => .load f (renK q)
  | .branch p q₁ q₂ => .branch p (renK q₁) (renK q₂)
  | .goto l => .goto l
  | .halt => .halt

/-- The fragment on the renamed stacks. -/
def Frag.ren (P : Frag (fun _ : K₁ => A) σ) : Frag (fun _ : K₂ => A) σ where
  Λ := P.Λ
  entry := P.entry
  m l := renK φ (P.m l)

variable {φ} in
/-- Stacks that agree along φ still agree after the same stack was overwritten on both sides. -/
private theorem agree_update (hφ : Function.Injective φ) {T : K₁ → List A} {S : K₂ → List A} (hS : ∀ k, S (φ k) = T k) (k : K₁)
    (w : List A) (k' : K₁) : Function.update S (φ k) w (φ k') = Function.update T k w k' := by
  by_cases h : k' = k
  · subst h; simp
  · rw [Function.update_of_ne h, Function.update_of_ne (hφ.ne h), hS]

variable {φ} in
/-- One statement: on stacks that agree along φ, the renamed statement ends at the same label with
the same local state, on
stacks that agree along φ, and it leaves the stacks outside the image of φ alone. -/
theorem stepAux_renK (hφ : Function.Injective φ) (q : TM2.Stmt (fun _ : K₁ => A) Λ σ) (v : σ) (T : K₁ → List A)
    (S : K₂ → List A) (hS : ∀ k, S (φ k) = T k) :
    (TM2.stepAux (renK φ q) v S).l = (TM2.stepAux q v T).l ∧ (TM2.stepAux (renK φ q) v S).var = (TM2.stepAux q v T).var ∧
      (∀ k, (TM2.stepAux (renK φ q) v S).stk (φ k) = (TM2.stepAux q v T).stk k) ∧
      ∀ k, (∀ a, φ a ≠ k) → (TM2.stepAux (renK φ q) v S).stk k = S k := by
  induction q generalizing v T S with
  | push k f q ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih v _ _ (agree_update hφ hS k (f v :: T k))
    simp only [renK, TM2.stepAux, hS]
    exact ⟨h1, h2, h3, fun k' hk' => (h4 k' hk').trans (Function.update_of_ne (hk' k).symm _ _)⟩
  | peek k f q ih =>
    simp only [renK, TM2.stepAux, hS]
    exact ih _ _ _ hS
  | pop k f q ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (f v (T k).head?) _ _ (agree_update hφ hS k (T k).tail)
    simp only [renK, TM2.stepAux, hS]
    exact ⟨h1, h2, h3, fun k' hk' => (h4 k' hk').trans (Function.update_of_ne (hk' k).symm _ _)⟩
  | load f q ih => exact ih _ _ _ hS
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [renK, TM2.stepAux]
    cases p v
    · exact ih₂ _ _ _ hS
    · exact ih₁ _ _ _ hS
  | goto l => exact ⟨rfl, rfl, hS, fun _ _ => rfl⟩
  | halt => exact ⟨rfl, rfl, hS, fun _ _ => rfl⟩

variable {φ} in
/-- Runs of a machine become runs of the renamed machine. -/
theorem run_renK (hφ : Function.Injective φ) {M : Λ → TM2.Stmt (fun _ : K₁ => A) Λ σ} :
    ∀ {n : ℕ} {l l' : Option Λ} {v v' : σ} {T T' : K₁ → List A}, Run (TM2.step M) ⟨l, v, T⟩ n ⟨l', v', T'⟩ →
      ∀ {S S' : K₂ → List A}, (∀ k, S (φ k) = T k) → (∀ k, S' (φ k) = T' k) → (∀ k, (∀ a, φ a ≠ k) → S' k = S k) →
        Run (TM2.step fun l => renK φ (M l)) ⟨l, v, S⟩ n ⟨l', v', S'⟩
  | 0, _, _, _, _, _, _, h, S, S', hS, hS', ho => by
    cases h
    have : S = S' := by
      funext k
      by_cases hk : ∃ a, φ a = k
      · obtain ⟨a, rfl⟩ := hk; rw [hS, hS']
      · exact (ho k fun a ha => hk ⟨a, ha⟩).symm
    subst this; exact rfl
  | n + 1, none, _, _, _, _, _, ⟨c, hc, _⟩, _, _, _, _, _ => by simp [TM2.step] at hc
  | n + 1, some l, l', v, v', T, T', ⟨c, hc, h⟩, S, S', hS, hS', ho => by
    simp only [TM2.step, Option.some.injEq] at hc
    subst hc
    obtain ⟨h1, h2, h3, h4⟩ := stepAux_renK hφ (M l) v T S hS
    refine ⟨TM2.stepAux (renK φ (M l)) v S, rfl, ?_⟩
    have := run_renK hφ (S := (TM2.stepAux (renK φ (M l)) v S).stk) (S' := S') h h3 hS'
      fun k hk => (ho k hk).trans (h4 k hk).symm
    rw [← h1, ← h2] at this
    exact this

/-- If S and S' agree with T and T' along φ and with each other outside the image of φ, a run of P
from T to T' becomes a
run of `P.ren φ` from S to S' with the same number of steps. -/
theorem Frag.ren_runs (hφ : Function.Injective φ) {P : Frag (fun _ : K₁ => A) σ} {v : σ} {T T' : K₁ → List A} {n : ℕ}
    (h : P.Runs v T n T') {S S' : K₂ → List A} (hS : ∀ k, S (φ k) = T k) (hS' : ∀ k, S' (φ k) = T' k)
    (ho : ∀ k, (∀ a, φ a ≠ k) → S' k = S k) : (P.ren φ).Runs v S n S' :=
  run_renK hφ h hS hS' ho

end Groundwork.TM

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/





/-! The one loop that handles data: pop one item (the code of a tree) off a stack, symbol by symbol,
and push its mirror
image on no, one or two other stacks. Open brackets are counted in unary on the counter stack (one
`R` for each open bracket)
above a sentinel `L`, so that nothing beneath the item, nor beneath the sentinel, is ever looked at.
The loop is written once,
for four stacks (source, two targets, counter) with two flags that say which targets are used; `mv`,
`mv2` and `drp` are that
loop on renamed stacks (TM/Rename.lean). -/



namespace Groundwork.TM

open Turing

/-- Source, two targets, counter. -/
inductive S4 | src | t1 | t2 | cnt
  deriving DecidableEq

/-- The labels of the loop. -/
inductive MvL | start | loop
  deriving DecidableEq

instance : Fintype MvL := ⟨{.start, .loop}, fun x => by cases x <;> simp⟩

/-- Statements of the loop. -/
abbrev St4 := TM2.Stmt (fun _ : S4 => Sym) MvL (Option Sym)

/-- Push on k if p. -/
def pushIf (p : Bool) (k : S4) (f : Option Sym → Sym) (q : St4) : St4 := if p then .push k f q else q

/-- Is the count back at the sentinel? Then remove it and halt; else go on. -/
def mvChk : St4 :=
  .peek .cnt (fun _ o => o) <|
    .branch (fun s => s == some .L) (.pop .cnt (fun _ _ => none) .halt) (.load (fun _ => none) <| .goto fun _ => .loop)

/-- The program: a sentinel on the counter; then pop a symbol, push its mirror image (on t1 if p₁,
on t2 if p₂), count. -/
def mvM (p₁ p₂ : Bool) : MvL → St4
  | .start => .push .cnt (fun _ => .L) <| .goto fun _ => .loop
  | .loop => .pop .src (fun _ o => o) <|
      .branch (fun s => s == some .L)
        (pushIf p₁ .t1 (fun _ => .R) <| pushIf p₂ .t2 (fun _ => .R) <| .push .cnt (fun _ => .R) <|
          .load (fun _ => none) <| .goto fun _ => .loop)
        (.branch (fun s => s == some .R)
          (pushIf p₁ .t1 (fun _ => .L) <| pushIf p₂ .t2 (fun _ => .L) <| .pop .cnt (fun s _ => s) mvChk)
          (pushIf p₁ .t1 (fun s => s.getD .L) <| pushIf p₂ .t2 (fun s => s.getD .L) mvChk))

/-- The loop as a fragment on four stacks. -/
def mvB (p₁ p₂ : Bool) : Frag (fun _ : S4 => Sym) (Option Sym) := ⟨MvL, .start, mvM p₁ p₂⟩

/-- The four stacks of the loop as work stacks. -/
def toStk (i j k : Stk) : S4 → Stk
  | .src => i
  | .t1 => j
  | .t2 => k
  | .cnt => .cnt

/-- A work stack other than i, j and the counter; it fills a target slot of the loop that is not
used. -/
def other (i j : Stk) : Stk :=
  if i ≠ .main ∧ j ≠ .main then .main else if i ≠ .a ∧ j ≠ .a then .a else .b

/-- Move one item from stack i to stack j, mirrored. -/
def mv (i j : Stk) : Fr := (mvB true false).ren (toStk i j (other i j))

/-- Move one item from stack i to the stacks j and k, mirrored. -/
def mv2 (i j k : Stk) : Fr := (mvB true true).ren (toStk i j k)

/-- Pop one item off stack i. -/
def drp (i : Stk) : Fr := (mvB false false).ren (toStk i (other i i) (other i (other i i)))

/-! ### The loop on its four stacks -/

/-- The contents of the four stacks. -/
def st4 (A B₁ B₂ C : List Sym) : S4 → List Sym
  | .src => A
  | .t1 => B₁
  | .t2 => B₂
  | .cnt => C

section
variable (A B₁ B₂ C W : List Sym)
@[simp] theorem st4_src : st4 A B₁ B₂ C .src = A := rfl
@[simp] theorem st4_t1 : st4 A B₁ B₂ C .t1 = B₁ := rfl
@[simp] theorem st4_t2 : st4 A B₁ B₂ C .t2 = B₂ := rfl
@[simp] theorem st4_cnt : st4 A B₁ B₂ C .cnt = C := rfl
@[simp] theorem upd4_src : Function.update (st4 A B₁ B₂ C) .src W = st4 W B₁ B₂ C := by
  funext k; cases k <;> simp [Function.update, st4]
@[simp] theorem upd4_t1 : Function.update (st4 A B₁ B₂ C) .t1 W = st4 A W B₂ C := by
  funext k; cases k <;> simp [Function.update, st4]
@[simp] theorem upd4_t2 : Function.update (st4 A B₁ B₂ C) .t2 W = st4 A B₁ W C := by
  funext k; cases k <;> simp [Function.update, st4]
@[simp] theorem upd4_cnt : Function.update (st4 A B₁ B₂ C) .cnt W = st4 A B₁ B₂ W := by
  funext k; cases k <;> simp [Function.update, st4]
end

/-- The word w on top of B if p, else B. -/
def putIf (p : Bool) (w B : List Sym) : List Sym := if p then w ++ B else B

section steps
variable (p₁ p₂ : Bool) (A B₁ B₂ C : List Sym)

private theorem step_start : TM2.step (mvM p₁ p₂) ⟨some .start, none, st4 A B₁ B₂ C⟩ =
    some ⟨some .loop, none, st4 A B₁ B₂ (.L :: C)⟩ := by
  simp [TM2.step, mvM, TM2.stepAux]

private theorem step_open : TM2.step (mvM p₁ p₂) ⟨some .loop, none, st4 (.L :: A) B₁ B₂ C⟩ =
    some ⟨some .loop, none, st4 A (putIf p₁ [.R] B₁) (putIf p₂ [.R] B₂) (.R :: C)⟩ := by
  cases p₁ <;> cases p₂ <;> simp [TM2.step, mvM, pushIf, putIf, TM2.stepAux]

private theorem step_bit_in (b : Bool) : TM2.step (mvM p₁ p₂) ⟨some .loop, none, st4 (.bit b :: A) B₁ B₂ (.R :: C)⟩ =
    some ⟨some .loop, none, st4 A (putIf p₁ [.bit b] B₁) (putIf p₂ [.bit b] B₂) (.R :: C)⟩ := by
  cases p₁ <;> cases p₂ <;> simp [TM2.step, mvM, mvChk, pushIf, putIf, TM2.stepAux]

private theorem step_close_in : TM2.step (mvM p₁ p₂) ⟨some .loop, none, st4 (.R :: A) B₁ B₂ (.R :: .R :: C)⟩ =
    some ⟨some .loop, none, st4 A (putIf p₁ [.L] B₁) (putIf p₂ [.L] B₂) (.R :: C)⟩ := by
  cases p₁ <;> cases p₂ <;> simp [TM2.step, mvM, mvChk, pushIf, putIf, TM2.stepAux]

private theorem step_bit_out (b : Bool) : TM2.step (mvM p₁ p₂) ⟨some .loop, none, st4 (.bit b :: A) B₁ B₂ (.L :: C)⟩ =
    some ⟨none, none, st4 A (putIf p₁ [.bit b] B₁) (putIf p₂ [.bit b] B₂) C⟩ := by
  cases p₁ <;> cases p₂ <;> simp [TM2.step, mvM, mvChk, pushIf, putIf, TM2.stepAux]

private theorem step_close_out : TM2.step (mvM p₁ p₂) ⟨some .loop, none, st4 (.R :: A) B₁ B₂ (.R :: .L :: C)⟩ =
    some ⟨none, none, st4 A (putIf p₁ [.L] B₁) (putIf p₂ [.L] B₂) C⟩ := by
  cases p₁ <;> cases p₂ <;> simp [TM2.step, mvM, mvChk, pushIf, putIf, TM2.stepAux]

end steps

private theorem putIf_nil (p : Bool) (B : List Sym) : putIf p (mirror (code .nil)) B = putIf p [.L] (putIf p [.R] B) := by
  cases p <;> simp [putIf, code, mirror, Sym.flip]

private theorem putIf_cons (p : Bool) (x y : V) (B : List Sym) : putIf p (mirror (code (.cons x y))) B =
    putIf p [.L] (putIf p (mirror (code y)) (putIf p (mirror (code x)) (putIf p [.R] B))) := by
  cases p <;> simp [putIf, code, mirror, Sym.flip]

private theorem code_cons_append (x y : V) (A : List Sym) : code (.cons x y) ++ A = .L :: (code x ++ (code y ++ (.R :: A))) := by
  simp [code]

private theorem length_code_cons (x y : V) : (code (.cons x y)).length = 1 + (code x).length + (code y).length + 1 := by
  simp [code]; omega

/-- Inside at least one open bracket, an item is moved and the loop goes on, the count as before. -/
theorem run_inside (p₁ p₂ : Bool) : ∀ (x : V) (A B₁ B₂ C : List Sym),
    Run (TM2.step (mvM p₁ p₂)) ⟨some .loop, none, st4 (code x ++ A) B₁ B₂ (.R :: C)⟩ (code x).length
      ⟨some .loop, none, st4 A (putIf p₁ (mirror (code x)) B₁) (putIf p₂ (mirror (code x)) B₂) (.R :: C)⟩
  | .bit b, A, B₁, B₂, C => Run.one (step_bit_in p₁ p₂ A B₁ B₂ C b)
  | .nil, A, B₁, B₂, C => by
    rw [putIf_nil, putIf_nil]
    exact (Run.one (step_open p₁ p₂ (.R :: A) B₁ B₂ (.R :: C))).trans (Run.one (step_close_in p₁ p₂ A _ _ C))
  | .cons x y, A, B₁, B₂, C => by
    have h1 := Run.one (step_open p₁ p₂ (code x ++ (code y ++ (.R :: A))) B₁ B₂ (.R :: C))
    have h2 := run_inside p₁ p₂ x (code y ++ (.R :: A)) (putIf p₁ [.R] B₁) (putIf p₂ [.R] B₂) (.R :: C)
    have h3 := run_inside p₁ p₂ y (.R :: A) (putIf p₁ (mirror (code x)) (putIf p₁ [.R] B₁))
      (putIf p₂ (mirror (code x)) (putIf p₂ [.R] B₂)) (.R :: C)
    have h4 := Run.one (step_close_in p₁ p₂ A (putIf p₁ (mirror (code y)) (putIf p₁ (mirror (code x)) (putIf p₁ [.R] B₁)))
      (putIf p₂ (mirror (code y)) (putIf p₂ (mirror (code x)) (putIf p₂ [.R] B₂))) C)
    rw [code_cons_append, putIf_cons, putIf_cons, length_code_cons]
    exact ((h1.trans h2).trans h3).trans h4

/-- The loop on its four stacks: one item leaves the source and its mirror image arrives on the
chosen targets, in
|code| + 1 steps; what lies beneath is not touched. -/
theorem mvB_runs (p₁ p₂ : Bool) (x : V) (A B₁ B₂ C : List Sym) :
    (mvB p₁ p₂).Runs none (st4 (code x ++ A) B₁ B₂ C) ((code x).length + 1)
      (st4 A (putIf p₁ (mirror (code x)) B₁) (putIf p₂ (mirror (code x)) B₂) C) := by
  have h0 := Run.one (step_start p₁ p₂ (code x ++ A) B₁ B₂ C)
  have key : Run (TM2.step (mvM p₁ p₂)) ⟨some .loop, none, st4 (code x ++ A) B₁ B₂ (.L :: C)⟩ (code x).length
      ⟨none, none, st4 A (putIf p₁ (mirror (code x)) B₁) (putIf p₂ (mirror (code x)) B₂) C⟩ := by
    cases x with
    | bit b => exact Run.one (step_bit_out p₁ p₂ A B₁ B₂ C b)
    | nil =>
      rw [putIf_nil, putIf_nil]
      exact (Run.one (step_open p₁ p₂ (.R :: A) B₁ B₂ (.L :: C))).trans (Run.one (step_close_out p₁ p₂ A _ _ C))
    | cons x y =>
      have h1 := Run.one (step_open p₁ p₂ (code x ++ (code y ++ (.R :: A))) B₁ B₂ (.L :: C))
      have h2 := run_inside p₁ p₂ x (code y ++ (.R :: A)) (putIf p₁ [.R] B₁) (putIf p₂ [.R] B₂) (.L :: C)
      have h3 := run_inside p₁ p₂ y (.R :: A) (putIf p₁ (mirror (code x)) (putIf p₁ [.R] B₁))
        (putIf p₂ (mirror (code x)) (putIf p₂ [.R] B₂)) (.L :: C)
      have h4 := Run.one (step_close_out p₁ p₂ A
        (putIf p₁ (mirror (code y)) (putIf p₁ (mirror (code x)) (putIf p₁ [.R] B₁)))
        (putIf p₂ (mirror (code y)) (putIf p₂ (mirror (code x)) (putIf p₂ [.R] B₂))) C)
      rw [code_cons_append, putIf_cons, putIf_cons, length_code_cons]
      exact ((h1.trans h2).trans h3).trans h4
  have h := h0.trans key
  rw [Nat.add_comm] at h
  exact h

/-! ### The loop on the work stacks -/

theorem toStk_injective {i j k : Stk} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : i ≠ .cnt) (hj : j ≠ .cnt)
    (hk : k ≠ .cnt) : Function.Injective (toStk i j k) := by
  intro a b h
  cases a <;> cases b <;>
    first
    | rfl
    | (simp only [toStk] at h
       first
       | exact absurd h (by assumption)
       | exact absurd h.symm (by assumption))

/-- The loop on the work stacks: source i, targets j and k, all different, and the counter. -/
theorem mvB_ren_runs (p₁ p₂ : Bool) {i j k : Stk} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : i ≠ .cnt)
    (hj : j ≠ .cnt) (hk : k ≠ .cnt) (x : V) {S : Stk → List Sym} {W : List Sym} (h : S i = code x ++ W) :
    ((mvB p₁ p₂).ren (toStk i j k)).Runs none S ((code x).length + 1)
      (Function.update (Function.update (Function.update S i W) j (putIf p₁ (mirror (code x)) (S j))) k
        (putIf p₂ (mirror (code x)) (S k))) := by
  refine Frag.ren_runs (toStk i j k) (toStk_injective hij hik hjk hi hj hk)
    (mvB_runs p₁ p₂ x W (S j) (S k) (S .cnt)) ?_ ?_ ?_
  · intro q
    cases q <;> simp [toStk, h]
  · intro q
    cases q <;> simp [toStk, hij, hik, hjk, hi.symm, hj.symm, hk.symm]
  · intro q hq
    have h1 : q ≠ i := fun e => hq .src e.symm
    have h2 : q ≠ j := fun e => hq .t1 e.symm
    have h3 : q ≠ k := fun e => hq .t2 e.symm
    simp [h1, h2, h3]

theorem other_ne (i j : Stk) : other i j ≠ i ∧ other i j ≠ j ∧ other i j ≠ .cnt := by
  cases i <;> cases j <;> simp [other]

/-- `mv i j` takes the item x off stack i and puts its mirror image on stack j, in |code x| + 1
steps; nothing else
changes. -/
theorem mv_runs {i j : Stk} (hij : i ≠ j) (hi : i ≠ .cnt) (hj : j ≠ .cnt) (x : V) {S : Stk → List Sym} {W : List Sym}
    (h : S i = code x ++ W) :
    (mv i j).Runs none S ((code x).length + 1) (Function.update (Function.update S i W) j (mirror (code x) ++ S j)) := by
  obtain ⟨h1, h2, h3⟩ := other_ne i j
  have r := mvB_ren_runs true false hij h1.symm h2.symm hi hj h3 x h
  have e : Function.update (Function.update (Function.update S i W) j (putIf true (mirror (code x)) (S j))) (other i j)
      (putIf false (mirror (code x)) (S (other i j))) =
      Function.update (Function.update S i W) j (mirror (code x) ++ S j) := by
    funext q
    by_cases hq : q = other i j
    · subst hq; simp [putIf, h1, h2]
    · simp [Function.update_apply, putIf, hq]
  rw [e] at r
  exact r

/-- The way back: a mirrored item becomes the item. -/
theorem mv_runs' {i j : Stk} (hij : i ≠ j) (hi : i ≠ .cnt) (hj : j ≠ .cnt) (x : V) {S : Stk → List Sym} {W : List Sym}
    (h : S i = mirror (code x) ++ W) :
    (mv i j).Runs none S ((code x).length + 1) (Function.update (Function.update S i W) j (code x ++ S j)) := by
  have r := mv_runs hij hi hj x.mir (S := S) (W := W) (by rw [code_mir]; exact h)
  rw [code_mir, mirror_mirror, length_mirror] at r
  exact r

/-- `mv2 i j k` takes the item x off stack i and puts its mirror image on both stacks j and k, in |code
x| + 1 steps. -/
theorem mv2_runs {i j k : Stk} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : i ≠ .cnt) (hj : j ≠ .cnt) (hk : k ≠ .cnt)
    (x : V) {S : Stk → List Sym} {W : List Sym} (h : S i = code x ++ W) :
    (mv2 i j k).Runs none S ((code x).length + 1)
      (Function.update (Function.update (Function.update S i W) j (mirror (code x) ++ S j)) k (mirror (code x) ++ S k)) :=
  mvB_ren_runs true true hij hik hjk hi hj hk x h

/-- `drp i` removes the item x from stack i in |code x| + 1 steps; nothing else changes. -/
theorem drp_runs {i : Stk} (hi : i ≠ .cnt) (x : V) {S : Stk → List Sym} {W : List Sym} (h : S i = code x ++ W) :
    (drp i).Runs none S ((code x).length + 1) (Function.update S i W) := by
  obtain ⟨h1, -, h3⟩ := other_ne i i
  obtain ⟨k1, k2, k3⟩ := other_ne i (other i i)
  have r := mvB_ren_runs false false h1.symm k1.symm k2.symm hi h3 k3 x h
  have e : Function.update (Function.update (Function.update S i W) (other i i)
      (putIf false (mirror (code x)) (S (other i i)))) (other i (other i i))
      (putIf false (mirror (code x)) (S (other i (other i i)))) = Function.update S i W := by
    funext q
    by_cases hq : q = other i (other i i)
    · subst hq; simp [putIf, k1]
    · by_cases hq' : q = other i i
      · subst hq'; simp [putIf, h1, hq]
      · simp [Function.update_apply, putIf, hq, hq']
  rw [e] at r
  exact r

end Groundwork.TM

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/




/-! The operations on the items on top of the main stack from which the fragments of Closure/ are
built, with bounds on their
numbers of steps: drop, duplicate, swap, make a pair, take a pair apart, push a constant,
park an item on stack a or b and fetch it back. The parking stacks are used above their contents and
left as they were. -/



namespace Groundwork.TM

open Turing

/-- Push the symbols of a word on the main stack, one after the other. -/
def pushSeq : List Sym → TM2.Stmt (fun _ : Stk => Sym) Empty (Option Sym)
  | [] => .halt
  | s :: w => .push .main (fun _ => s) (pushSeq w)

/-- Push a fixed word: afterwards it lies on top of the main stack, its first symbol on top. -/
def pushW (w : List Sym) : Fr := Frag.ofStmt (pushSeq w.reverse)

/-- Pop one symbol off the main stack and forget it. -/
def pop1 : Fr := Frag.ofStmt (.pop .main (fun _ _ => none) .halt)

/-- Drop the item on top. -/
def dropF : Fr := drp .main

/-- Duplicate the item on top. -/
def dupF : Fr := ((mv2 .main .a .b).seq (mv .a .main)).seq (mv .b .main)

/-- Exchange the two items on top. -/
def swapF : Fr := (((mv .main .a).seq (mv .main .b)).seq (mv .a .main)).seq (mv .b .main)

/-- The two items on top become one: their pair. -/
def consF : Fr :=
  (((((mv .main .a).seq (mv .main .b)).seq (pushW [.R])).seq (mv .b .main)).seq (mv .a .main)).seq (pushW [.L])

/-- A pair on top becomes its two items. -/
def unconsF : Fr :=
  (((((pop1).seq (mv .main .a)).seq (mv .main .b)).seq pop1).seq (mv .b .main)).seq (mv .a .main)

section
variable (x y : V) (M A B N : List Sym)

/-- What the pushing statement does: the word arrives reversed. -/
private theorem stepAux_pushSeq (w : List Sym) (v : Option Sym) :
    TM2.stepAux (pushSeq w) v (st M A B N) = ⟨none, v, st (w.reverse ++ M) A B N⟩ := by
  induction w generalizing M with
  | nil => rfl
  | cons s w ih => simp [pushSeq, TM2.stepAux, ih]

theorem pushW_within (w : List Sym) : (pushW w).Within (st M A B N) 1 (st (w ++ M) A B N) := by
  refine Frag.Within.of_runs (Frag.ofStmt_runs ?_)
  rw [stepAux_pushSeq, List.reverse_reverse]

theorem pop1_within (s : Sym) : pop1.Within (st (s :: M) A B N) 1 (st M A B N) := by
  refine Frag.Within.of_runs (Frag.ofStmt_runs ?_)
  simp [TM2.stepAux]

theorem dropF_within : dropF.Within (st (code x ++ M) A B N) ((code x).length + 1) (st M A B N) := by
  simpa [dropF] using Frag.Within.of_runs
    (drp_runs (i := .main) (by decide) x (S := st (code x ++ M) A B N) (W := M) rfl)

/-- Park the item on top of main on stack a (mirrored). -/
theorem toA_within : (mv .main .a).Within (st (code x ++ M) A B N) ((code x).length + 1)
    (st M (mirror (code x) ++ A) B N) := by
  simpa using Frag.Within.of_runs
    (mv_runs (i := .main) (j := .a) (by decide) (by decide) (by decide) x (S := st (code x ++ M) A B N) (W := M) rfl)

/-- Park the item on top of main on stack b (mirrored). -/
theorem toB_within : (mv .main .b).Within (st (code x ++ M) A B N) ((code x).length + 1)
    (st M A (mirror (code x) ++ B) N) := by
  simpa using Frag.Within.of_runs
    (mv_runs (i := .main) (j := .b) (by decide) (by decide) (by decide) x (S := st (code x ++ M) A B N) (W := M) rfl)

/-- Fetch an item back from stack a. -/
theorem fromA_within : (mv .a .main).Within (st M (mirror (code x) ++ A) B N) ((code x).length + 1)
    (st (code x ++ M) A B N) := by
  simpa using Frag.Within.of_runs
    (mv_runs' (i := .a) (j := .main) (by decide) (by decide) (by decide) x
      (S := st M (mirror (code x) ++ A) B N) (W := A) rfl)

/-- Fetch an item back from stack b. -/
theorem fromB_within : (mv .b .main).Within (st M A (mirror (code x) ++ B) N) ((code x).length + 1)
    (st (code x ++ M) A B N) := by
  simpa using Frag.Within.of_runs
    (mv_runs' (i := .b) (j := .main) (by decide) (by decide) (by decide) x
      (S := st M A (mirror (code x) ++ B) N) (W := B) rfl)

theorem dupF_within :
    dupF.Within (st (code x ++ M) A B N) (3 * (code x).length + 3) (st (code x ++ (code x ++ M)) A B N) := by
  have h1 : (mv2 .main .a .b).Within (st (code x ++ M) A B N) ((code x).length + 1)
      (st M (mirror (code x) ++ A) (mirror (code x) ++ B) N) := by
    simpa using Frag.Within.of_runs
      (mv2_runs (i := .main) (j := .a) (k := .b) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) x
        (S := st (code x ++ M) A B N) (W := M) rfl)
  have h2 := fromA_within x M A (mirror (code x) ++ B) N
  have h3 := fromB_within x (code x ++ M) A B N
  exact ((h1.seq h2).seq h3).mono (by omega)

theorem swapF_within : swapF.Within (st (code x ++ (code y ++ M)) A B N) (2 * ((code x).length + (code y).length) + 4)
    (st (code y ++ (code x ++ M)) A B N) := by
  have h1 := toA_within x (code y ++ M) A B N
  have h2 := toB_within y M (mirror (code x) ++ A) B N
  have h3 := fromA_within x M A (mirror (code y) ++ B) N
  have h4 := fromB_within y (code x ++ M) A B N
  exact (((h1.seq h2).seq h3).seq h4).mono (by omega)

theorem consF_within : consF.Within (st (code x ++ (code y ++ M)) A B N) (2 * ((code x).length + (code y).length) + 6)
    (st (code (.cons x y) ++ M) A B N) := by
  have h1 := toA_within x (code y ++ M) A B N
  have h2 := toB_within y M (mirror (code x) ++ A) B N
  have h3 := pushW_within M (mirror (code x) ++ A) (mirror (code y) ++ B) N [.R]
  have h4 := fromB_within y ([.R] ++ M) (mirror (code x) ++ A) B N
  have h5 := fromA_within x (code y ++ ([.R] ++ M)) A B N
  have h6 := pushW_within (code x ++ (code y ++ ([.R] ++ M))) A B N [.L]
  have e : [Sym.L] ++ (code x ++ (code y ++ ([.R] ++ M))) = code (.cons x y) ++ M := by simp [code]
  rw [e] at h6
  exact (((((h1.seq h2).seq h3).seq h4).seq h5).seq h6).mono (by omega)

theorem unconsF_within : unconsF.Within (st (code (.cons x y) ++ M) A B N) (2 * ((code x).length + (code y).length) + 6)
    (st (code x ++ (code y ++ M)) A B N) := by
  have h1 := pop1_within (code x ++ (code y ++ (.R :: M))) A B N .L
  have e : Sym.L :: (code x ++ (code y ++ (.R :: M))) = code (.cons x y) ++ M := by simp [code]
  rw [e] at h1
  have h2 := toA_within x (code y ++ (.R :: M)) A B N
  have h3 := toB_within y (.R :: M) (mirror (code x) ++ A) B N
  have h4 := pop1_within M (mirror (code x) ++ A) (mirror (code y) ++ B) N .R
  have h5 := fromB_within y M (mirror (code x) ++ A) B N
  have h6 := fromA_within x (code y ++ M) A B N
  exact (((((h1.seq h2).seq h3).seq h4).seq h5).seq h6).mono (by omega)

end

end Groundwork.TM

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/






/-! Polynomial bounds: functions ℕ → ℕ below c·(n+1)^c for some c, and their closure properties. -/



namespace Groundwork

/-- t is below a polynomial. -/
def PB (t : ℕ → ℕ) : Prop := ∃ c : ℕ, ∀ n, t n ≤ c * (n + 1) ^ c

namespace PB

variable {t s : ℕ → ℕ}

/-- The bound a·(n+1)^b grows with a and with b. -/
theorem bound_le {a b a' b' n : ℕ} (ha : a ≤ a') (hb : b ≤ b') : a * (n + 1) ^ b ≤ a' * (n + 1) ^ b' :=
  Nat.mul_le_mul ha (Nat.pow_le_pow_right (Nat.succ_pos n) hb)

/-- A bound of this form put into another one is again below a bound of this form. -/
theorem bound_comp (c c' n : ℕ) : c * (c' * (n + 1) ^ c' + 1) ^ c ≤ (c * (c' + 1) ^ c) * (n + 1) ^ (c' * c) := by
  have h1 : 1 ≤ (n + 1) ^ c' := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have h2 : c' * (n + 1) ^ c' + 1 ≤ (c' + 1) * (n + 1) ^ c' := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left h1 _
  calc c * (c' * (n + 1) ^ c' + 1) ^ c ≤ c * ((c' + 1) * (n + 1) ^ c') ^ c :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 c)
    _ = (c * (c' + 1) ^ c) * (n + 1) ^ (c' * c) := by rw [Nat.mul_pow, ← pow_mul, Nat.mul_assoc]

theorem const (a : ℕ) : PB fun _ => a := by
  exact ⟨a, fun n => Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos n))⟩

theorem id' : PB fun n => n := by
  refine ⟨1, fun n => ?_⟩
  rw [pow_one, Nat.one_mul]
  exact Nat.le_succ n

theorem add (ht : PB t) (hs : PB s) : PB fun n => t n + s n := by
  obtain ⟨c, hc⟩ := ht
  obtain ⟨c', hc'⟩ := hs
  refine ⟨c + c', fun n => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add ((hc n).trans (bound_le le_rfl (Nat.le_add_right _ _)))
    ((hc' n).trans (bound_le le_rfl (Nat.le_add_left _ _)))

theorem mul (ht : PB t) (hs : PB s) : PB fun n => t n * s n := by
  obtain ⟨c, hc⟩ := ht
  obtain ⟨c', hc'⟩ := hs
  refine ⟨c * c' + (c + c'), fun n => ?_⟩
  calc t n * s n ≤ c * (n + 1) ^ c * (c' * (n + 1) ^ c') := Nat.mul_le_mul (hc n) (hc' n)
    _ = c * c' * (n + 1) ^ (c + c') := by rw [pow_add]; ring
    _ ≤ _ := bound_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

theorem pow (ht : PB t) (k : ℕ) : PB fun n => t n ^ k := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => simpa only [pow_succ] using ih.mul ht

theorem comp (ht : PB t) (hs : PB s) : PB fun n => t (s n) := by
  obtain ⟨c, hc⟩ := ht
  obtain ⟨c', hc'⟩ := hs
  refine ⟨c * (c' + 1) ^ c + c' * c, fun n => ?_⟩
  calc t (s n) ≤ c * (s n + 1) ^ c := hc _
    _ ≤ c * (c' * (n + 1) ^ c' + 1) ^ c :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (hc' n)) c)
    _ ≤ (c * (c' + 1) ^ c) * (n + 1) ^ (c' * c) := bound_comp c c' n
    _ ≤ _ := bound_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

/-- The bound c·(n+1)^c is itself below a polynomial, and it is monotone in n. -/
theorem mono_bound (c : ℕ) : PB (fun n => c * (n + 1) ^ c) ∧ Monotone fun n => c * (n + 1) ^ c := by
  exact ⟨⟨c, fun _ => le_rfl⟩, fun _ _ h => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) c)⟩

end PB

end Groundwork

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/







/-! How the data of the algorithm are written as trees, hence as words on a stack. There is no
decoding: the machines are only
ever asked to turn the word of a value into the word of another value. -/



namespace Groundwork

open TM

/-- Data as trees. -/
class Enc (α : Type) where
  /-- the tree of a value -/
  toV : α → V

open Enc

instance : Enc Unit := ⟨fun _ => .nil⟩
instance : Enc Bool := ⟨.bit⟩
instance {α β : Type} [Enc α] [Enc β] : Enc (α × β) := ⟨fun p => .cons (toV p.1) (toV p.2)⟩
instance {α : Type} [Enc α] : Enc (List α) := ⟨fun l => l.foldr (fun x v => .cons (toV x) v) .nil⟩
instance {α : Type} [Enc α] : Enc (Option α) := ⟨fun o => o.elim .nil fun x => .cons (toV x) .nil⟩
instance {α β : Type} [Enc α] [Enc β] : Enc (α ⊕ β) :=
  ⟨fun s => s.elim (fun x => .cons (.bit false) (toV x)) fun y => .cons (.bit true) (toV y)⟩
/-- A number is the list of its binary digits, lowest first, no leading zero; 0 is the empty list. -/
instance : Enc ℕ := ⟨fun n => toV (Nat.bits n)⟩
/-- An integer is «negative?» and its absolute value. -/
instance : Enc ℤ := ⟨fun z => toV (decide (z < 0), z.natAbs)⟩

/-- The word that stands for x on a stack. -/
def wd {α : Type} [Enc α] (x : α) : List Sym := code (toV x)

/-- The length of the word of x. -/
def len {α : Type} [Enc α] (x : α) : ℕ := (wd x).length

end Groundwork

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/




/-! The words of the constructors, their lengths, and `Carried` for every type former: the word of a
value is linear in its
size. -/



namespace Groundwork

open TM Enc

variable {α β : Type} [Enc α] [Enc β]

theorem wd_pair (a : α) (b : β) : wd (a, b) = .L :: (wd a ++ wd b ++ [.R]) := rfl
theorem wd_nil : wd ([] : List α) = [.L, .R] := rfl
theorem wd_cons (a : α) (l : List α) : wd (a :: l) = .L :: (wd a ++ wd l ++ [.R]) := rfl
theorem wd_none : wd (none : Option α) = [.L, .R] := rfl
theorem wd_some (a : α) : wd (some a) = .L :: (wd a ++ [.L, .R] ++ [.R]) := rfl
theorem wd_inl (a : α) : wd (Sum.inl a : α ⊕ β) = .L :: ([.bit false] ++ wd a ++ [.R]) := rfl
theorem wd_inr (b : β) : wd (Sum.inr b : α ⊕ β) = .L :: ([.bit true] ++ wd b ++ [.R]) := rfl
theorem wd_bool (b : Bool) : wd b = [.bit b] := rfl
/-- An integer is written as the pair of its sign (`true` if negative) and its absolute value. -/
theorem wd_int (z : ℤ) : wd z = wd (decide (z < 0), z.natAbs) := rfl

theorem len_pair (a : α) (b : β) : len (a, b) = len a + len b + 2 := by
  simp only [len, wd_pair, List.length_cons, List.length_append, List.length_nil]
theorem len_nil : len ([] : List α) = 2 := rfl
theorem len_cons (a : α) (l : List α) : len (a :: l) = len a + len l + 2 := by
  simp only [len, wd_cons, List.length_cons, List.length_append, List.length_nil]
/-- The word of `none` is a pair of brackets. -/
theorem len_none : len (none : Option α) = 2 := rfl
/-- The word of `some a` adds four brackets to the word of `a`. -/
theorem len_some (a : α) : len (some a) = len a + 4 := by
  simp only [len, wd_some, List.length_cons, List.length_append, List.length_nil]
/-- The word of a left injection adds a tag bit and two brackets. -/
theorem len_inl (a : α) : len (Sum.inl a : α ⊕ β) = len a + 3 := by
  simp only [len, wd_inl, List.length_cons, List.length_append, List.length_nil]; omega
/-- The word of a right injection adds a tag bit and two brackets. -/
theorem len_inr (b : β) : len (Sum.inr b : α ⊕ β) = len b + 3 := by
  simp only [len, wd_inr, List.length_cons, List.length_append, List.length_nil]; omega
/-- The word of a list has the words of its entries, two brackets for each entry and two more at the
end. -/
theorem len_list (l : List α) : len l = (l.map fun a => len a + 2).sum + 2 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [len_cons, ih, List.map_cons, List.sum_cons]; omega
/-- The words of `l` and `l'` together have two symbols more than the word of `l ++ l'`. -/
theorem len_append (l l' : List α) : len (l ++ l') + 2 = len l + len l' := by
  induction l with
  | nil => rw [List.nil_append, len_nil]; omega
  | cons a l ih => rw [List.cons_append, len_cons, len_cons]; omega
/-- A list has at most as many entries as its word has symbols. -/
theorem length_le_len (l : List α) : l.length ≤ len l := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih => rw [len_cons, List.length_cons]; omega
/-- The word of an entry is no longer than the word of the list. -/
theorem len_le_of_mem {a : α} {l : List α} (h : a ∈ l) : len a ≤ len l := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [len_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega
/-- The word of a list has at least its two brackets. -/
theorem two_le_len_list (l : List α) : 2 ≤ len l := by
  rw [len_list]; omega
theorem len_drop_le (l : List α) (k : ℕ) : len (l.drop k) ≤ len l := by
  have h := len_append (l.take k) (l.drop k)
  rw [List.take_append_drop] at h
  have := two_le_len_list (l.take k)
  omega
/-- A truth value is one symbol. -/
theorem len_bool (b : Bool) : len b = 1 := rfl
/-- The one value of `Unit` is a pair of brackets. -/
theorem len_unit (u : Unit) : len u = 2 := rfl
/-- A list of truth values takes three symbols for each entry and two more at the end. -/
theorem len_bools (w : List Bool) : len w = 3 * w.length + 2 := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [len_cons, ih, List.length_cons, len_bool]; omega
/-- A list over `Unit` takes four symbols for each entry and two more at the end. -/
theorem len_units (w : List Unit) : len w = 4 * w.length + 2 := by
  induction w with
  | nil => rfl
  | cons u w ih => rw [len_cons, ih, List.length_cons, len_unit]; omega
/-- A natural number takes three symbols for each binary digit and two more at the end. -/
theorem len_nat (n : ℕ) : len n = 3 * Nat.size n + 2 := by
  rw [← Nat.size_eq_bits_len, ← len_bools]; rfl
/-- An integer takes the word of its absolute value, a sign bit and two brackets. -/
theorem len_int (z : ℤ) : len z = 3 * Nat.size z.natAbs + 5 := by
  have h : len z = len (decide (z < 0), z.natAbs) := rfl
  rw [h, len_pair, len_bool, len_nat]; omega
/-- A larger natural number has a word at least as long. -/
theorem len_nat_mono {m n : ℕ} (h : m ≤ n) : len m ≤ len n := by
  rw [len_nat, len_nat]; have := Nat.size_le_size h; omega
end Groundwork

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/







/-! Polynomial time on Mathlib's multi-stack machines, defined here from Mathlib alone. `PolyT f`:
some fragment turns the word
of x, on top of the main stack, into the word of f x, within c·(len x + 1)^c steps, and leaves alone
whatever lies beneath it
and on the other three stacks. Because of this frame all fragments can share the same stacks, and
closure under composition,
pairing, case distinction and folds is proved by gluing fragments. `PolyT` is a proposition: the
fragment is hidden under an
existential quantifier, so the proposition `PolyT f` names no fragment; fragments are defined in TM/
and Closure/, glued
together in the proofs of the closure lemmas, and assembled into one machine by `exists_tm`.

What is not asked: nothing is ever decoded, the fragment must behave correctly only on words of
values, and the tree of a
value (`Enc`) need not determine the value. For the states of a computation, the encoding is chosen
by whoever proves
`IsPolyT`. None of this can weaken the end theorem, which does not mention `PolyT`: `Sat3.InTimeTM`
is about one of Mathlib's
machines, started on the bits of `Sat3.enc φ`. `exists_tm` (Machine/Host.lean) builds that machine
out of the fragments and
proves that it runs to the output bit within a polynomial times the number of steps of the stepped
computation, whatever
encoding was chosen: the machine itself writes the word of the input from the raw bits, it reads the
answer off the word of
an optional bit, which does determine the bit, and `Carried` ties the length of the words of the
states to the size in which
the files of proof/machines/StepMachines/ bound them. -/



namespace Groundwork

open TM

/-- f is computed in polynomial time on top of the main stack: for some constant c, one fragment
turns the word of x, with
any M beneath it on the main stack and any contents A, B, N of the other three stacks, into the word
of f x with the same M,
A, B, N, in at most c·(len x + 1)^c steps; and the word of f x has at most c·(len x + 1)^c symbols.
The definition says
nothing about words that are not words of values. -/
def PolyT {α β : Type} [Enc α] [Enc β] (f : α → β) : Prop :=
  ∃ (P : Fr) (c : ℕ),
    (∀ (x : α) (M A B N : List Sym), ∃ n ≤ c * (len x + 1) ^ c,
      P.Runs none (st (wd x ++ M) A B N) n (st (wd (f x) ++ M) A B N)) ∧
    ∀ x, len (f x) ≤ c * (len x + 1) ^ c

/-- How to prove PolyT: a fragment, a polynomial bound on its steps, a polynomial bound on the
length of the result. -/
theorem PolyT.of {α β : Type} [Enc α] [Enc β] {f : α → β} (P : Fr) {t s : ℕ → ℕ} (ht : PB t) (hs : PB s)
    (h : ∀ (x : α) (M A B N : List Sym), P.Within (st (wd x ++ M) A B N) (t (len x)) (st (wd (f x) ++ M) A B N))
    (hl : ∀ x, len (f x) ≤ s (len x)) : PolyT f := by
  obtain ⟨c, hc⟩ := ht
  obtain ⟨c', hc'⟩ := hs
  refine ⟨P, c + c', fun x M A B N => ?_, fun x => ?_⟩
  · obtain ⟨n, hn, hr⟩ := h x M A B N
    exact ⟨n, (hn.trans (hc _)).trans (PB.bound_le (Nat.le_add_right _ _) (Nat.le_add_right _ _)), hr⟩
  · exact ((hl x).trans (hc' _)).trans (PB.bound_le (Nat.le_add_left _ _) (Nat.le_add_left _ _))

/-- How to use PolyT: one monotone polynomial bound for the steps and for the length of the result. -/
theorem PolyT.elim {α β : Type} [Enc α] [Enc β] {f : α → β} (h : PolyT f) : ∃ (P : Fr) (t : ℕ → ℕ), PB t ∧ Monotone t ∧
    (∀ (x : α) (M A B N : List Sym), P.Within (st (wd x ++ M) A B N) (t (len x)) (st (wd (f x) ++ M) A B N)) ∧
    ∀ x, len (f x) ≤ t (len x) := by
  obtain ⟨P, c, h1, h2⟩ := h
  exact ⟨P, fun n => c * (n + 1) ^ c, (PB.mono_bound c).1, (PB.mono_bound c).2, h1, h2⟩

/-- PolyT passes to a function with the same values. -/
theorem PolyT.congr {α β : Type} [Enc α] [Enc β] {f g : α → β} (h : PolyT f) (e : ∀ x, f x = g x) : PolyT g := by
  obtain rfl : f = g := funext e
  exact h

/-- Only words matter: if φ keeps the words of the inputs, and the words of g's values are those of
f ∘ φ, then g is
polynomial-time, computed by the same fragment as f. The types may differ. -/
theorem PolyT.of_wd {α β α' β' : Type} [Enc α] [Enc β] [Enc α'] [Enc β'] {f : α → β} (hf : PolyT f) {g : α' → β'}
    (φ : α' → α) (hφ : ∀ x, wd (φ x) = wd x) (hg : ∀ x, wd (g x) = wd (f (φ x))) : PolyT g := by
  obtain ⟨P, c, h1, h2⟩ := hf
  refine ⟨P, c, fun x M A B N => ?_, fun x => ?_⟩
  · have := h1 (φ x) M A B N
    simpa only [len, hφ, hg] using this
  · have := h2 (φ x)
    simpa only [len, hφ, hg] using this

/-- The number f x is computed in polynomial time in unary: as a list of that length. -/
def Unary {α : Type} [Enc α] (f : α → ℕ) : Prop := PolyT fun x => List.replicate (f x) ()

end Groundwork

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/





/-! Closure of the class `PolyT` under identity, constants, composition, pairing, projections and
the constructors of
Option, sums and lists. Every public lemma is in the form that the tactic `fun_prop` uses. -/



namespace Groundwork.PolyT

open TM Enc

variable {α β γ δ ε : Type} [Enc α] [Enc β] [Enc γ] [Enc δ] [Enc ε]

/-! The operations of the machine on the words of values. -/

section ops
variable (M A B N : List Sym)

private theorem dropW (x : α) : dropF.Within (st (wd x ++ M) A B N) (len x + 1) (st M A B N) :=
  dropF_within (toV x) M A B N

private theorem dupW (x : α) :
    dupF.Within (st (wd x ++ M) A B N) (3 * len x + 3) (st (wd x ++ (wd x ++ M)) A B N) :=
  dupF_within (toV x) M A B N

private theorem swapW (x : α) (y : β) :
    swapF.Within (st (wd x ++ (wd y ++ M)) A B N) (2 * (len x + len y) + 4) (st (wd y ++ (wd x ++ M)) A B N) :=
  swapF_within (toV x) (toV y) M A B N

private theorem consW (x : α) (y : β) :
    consF.Within (st (wd x ++ (wd y ++ M)) A B N) (2 * (len x + len y) + 6) (st (wd (x, y) ++ M) A B N) :=
  consF_within (toV x) (toV y) M A B N

private theorem unconsW (x : α) (y : β) :
    unconsF.Within (st (wd (x, y) ++ M) A B N) (2 * (len x + len y) + 6) (st (wd x ++ (wd y ++ M)) A B N) :=
  unconsF_within (toV x) (toV y) M A B N

end ops

/-- a·t + b is below a polynomial if t is. -/
private theorem pb_lin (a b : ℕ) {t : ℕ → ℕ} (ht : PB t) : PB fun n => a * t n + b :=
  ((PB.const a).mul ht).add (PB.const b)

theorem id' : PolyT (fun x : α => x) :=
  PolyT.of (pushW []) (PB.const 1) PB.id' (fun x M A B N => pushW_within (wd x ++ M) A B N []) fun _ => le_rfl
/-- Drop x; push the word of b. -/
theorem const (b : β) : PolyT (fun _ : α => b) :=
  PolyT.of (dropF.seq (pushW (wd b))) (t := fun n => n + 1 + 1) (s := fun _ => len b)
    ((PB.id'.add (PB.const 1)).add (PB.const 1)) (PB.const _)
    (fun x M A B N => (dropW M A B N x).seq (pushW_within M A B N (wd b))) fun _ => le_rfl
/-- Run the fragment of g, then that of f. -/
theorem comp {f : β → γ} {g : α → β} (hf : PolyT f) (hg : PolyT g) : PolyT (fun x => f (g x)) := by
  obtain ⟨P, t, ht, mt, hP, lP⟩ := hf.elim
  obtain ⟨Q, s, hs, -, hQ, lQ⟩ := hg.elim
  refine PolyT.of (Q.seq P) (t := fun n => s n + t (s n)) (s := fun n => t (s n)) (hs.add (ht.comp hs)) (ht.comp hs)
    (fun x M A B N => ?_) fun x => ?_
  · exact (hQ x M A B N).seq ((hP (g x) M A B N).mono (mt (lQ x)))
  · exact (lP (g x)).trans (mt (lQ x))
/-- Duplicate x; f on the copy on top; exchange; g on x, now on top; exchange; make the pair. -/
theorem prodMk {f : α → β} {g : α → γ} (hf : PolyT f) (hg : PolyT g) : PolyT (fun x => (f x, g x)) := by
  obtain ⟨P, t, ht, -, hP, lP⟩ := hf.elim
  obtain ⟨Q, s, hs, -, hQ, lQ⟩ := hg.elim
  refine PolyT.of (((((dupF.seq P).seq swapF).seq Q).seq swapF).seq consF)
    (t := fun n => (3 * n + 3) + t n + (2 * (t n + n) + 4) + s n + (2 * (s n + t n) + 4) + (2 * (t n + s n) + 6))
    (s := fun n => t n + s n + 2)
    ((((((pb_lin 3 3 PB.id').add ht).add (pb_lin 2 4 (ht.add PB.id'))).add hs).add (pb_lin 2 4 (hs.add ht))).add
      (pb_lin 2 6 (ht.add hs)))
    ((ht.add hs).add (PB.const 2)) (fun x M A B N => ?_) fun x => ?_
  · have h := (((((dupW M A B N x).seq (hP x (wd x ++ M) A B N)).seq (swapW M A B N (f x) x)).seq
      (hQ x (wd (f x) ++ M) A B N)).seq (swapW M A B N (g x) (f x))).seq (consW M A B N (f x) (g x))
    refine h.mono ?_
    have h1 := lP x
    have h2 := lQ x
    omega
  · have h1 := lP x
    have h2 := lQ x
    rw [len_pair]
    omega

private theorem fst0 : PolyT (fun p : β × γ => p.1) := by
  refine PolyT.of ((unconsF.seq swapF).seq dropF) (t := fun n => (2 * n + 6) + (2 * n + 4) + (n + 1)) (s := fun n => n)
    (((pb_lin 2 6 PB.id').add (pb_lin 2 4 PB.id')).add (PB.id'.add (PB.const 1))) PB.id' ?_ ?_
  · rintro ⟨a, b⟩ M A B N
    have h := ((unconsW M A B N a b).seq (swapW M A B N a b)).seq (dropW (wd a ++ M) A B N b)
    refine h.mono ?_
    have h1 := len_pair a b
    omega
  · rintro ⟨a, b⟩
    have h1 := len_pair a b
    change len a ≤ len (a, b)
    omega

private theorem snd0 : PolyT (fun p : β × γ => p.2) := by
  refine PolyT.of (unconsF.seq dropF) (t := fun n => (2 * n + 6) + (n + 1)) (s := fun n => n)
    ((pb_lin 2 6 PB.id').add (PB.id'.add (PB.const 1))) PB.id' ?_ ?_
  · rintro ⟨a, b⟩ M A B N
    have h := (unconsW M A B N a b).seq (dropW (wd b ++ M) A B N a)
    refine h.mono ?_
    have h1 := len_pair a b
    omega
  · rintro ⟨a, b⟩
    have h1 := len_pair a b
    change len b ≤ len (a, b)
    omega

theorem fst {f : α → β × γ} (hf : PolyT f) : PolyT (fun x => (f x).1) :=
  comp fst0 hf
theorem snd {f : α → β × γ} (hf : PolyT f) : PolyT (fun x => (f x).2) :=
  comp snd0 hf

/-! Constructors. Each of them is written as a pair. -/
theorem some' {f : α → β} (hf : PolyT f) : PolyT (fun x => some (f x)) :=
  of_wd (prodMk hf (const ())) id (fun _ => rfl) fun _ => rfl
theorem inl' {f : α → β} (hf : PolyT f) : PolyT (fun x => (Sum.inl (f x) : β ⊕ γ)) :=
  of_wd (prodMk (const false) hf) id (fun _ => rfl) fun _ => rfl
theorem inr' {f : α → γ} (hf : PolyT f) : PolyT (fun x => (Sum.inr (f x) : β ⊕ γ)) :=
  of_wd (prodMk (const true) hf) id (fun _ => rfl) fun _ => rfl
theorem cons' {f : α → β} {l : α → List β} (hf : PolyT f) (hl : PolyT l) : PolyT (fun x => f x :: l x) :=
  of_wd (prodMk hf hl) id (fun _ => rfl) fun _ => rfl

end Groundwork.PolyT

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/




/-! Closure of polynomial time under case distinctions on Bool, Option, sums and lists; the branches
may use the context x.
Two fragments do all the work: one takes a sum apart and goes on according to its tag, the other
puts a tag on a list that
tells whether it is empty. All else follows by composition, because a fragment sees the tree of a
value and not its type. -/



namespace Groundwork.PolyT

open TM Turing

variable {α β γ δ ε : Type} [Enc α] [Enc β] [Enc γ] [Enc δ] [Enc ε]

/-! ### A choice between two fragments -/

/-- The head statement leads to the label b; then the fragment for b runs. -/
theorem within_branch {q : TM2.Stmt (fun _ : Stk => Sym) Bool (Option Sym)} {P Q : Fr} {S S₁ S' : Stk → List Sym} {t : ℕ}
    (b : Bool) (h : TM2.stepAux q none S = ⟨some b, none, S₁⟩) (hb : (bif b then P else Q).Within S₁ t S') :
    (Frag.branch q P Q).Within S (t + 1) S' := by
  obtain ⟨n, hn, hr⟩ := hb
  cases b
  · exact ⟨n + 1, by omega, Frag.branch_runs_false h hr⟩
  · exact ⟨n + 1, by omega, Frag.branch_runs_true h hr⟩

/-- Pop the bit on top of the main stack and go to the label of that name. -/
def tagHead : TM2.Stmt (fun _ : Stk => Sym) Bool (Option Sym) :=
  .pop .main (fun _ o => o) <|
    .branch (fun s => s == some (.bit true)) (.load (fun _ => none) <| .goto fun _ => true)
      (.load (fun _ => none) <| .goto fun _ => false)

theorem tagHead_eq (b : Bool) (M A B N : List Sym) :
    TM2.stepAux tagHead none (st (.bit b :: M) A B N) = ⟨some b, none, st M A B N⟩ := by
  have h : (some (Sym.bit false) == some (Sym.bit true)) = false := by decide
  cases b <;> simp [tagHead, TM2.stepAux, h]

/-- Case distinction on a sum, without context. -/
theorem sumCore {f : β → δ} {g : γ → δ} (hf : PolyT f) (hg : PolyT g) : PolyT (fun s : β ⊕ γ => s.elim f g) := by
  obtain ⟨P, t, htp, htm, hP, hPl⟩ := hf.elim
  obtain ⟨Q, q, hqp, hqm, hQ, hQl⟩ := hg.elim
  -- the tag true stands for inr, so g's fragment Q is the branch of the label true
  refine PolyT.of (unconsF.seq (Frag.branch tagHead Q P)) (t := fun n => (2 * n + 6) + (t n + q n + 1))
    (s := fun n => t n + q n) ?_ (htp.add hqp) (fun x M A B N => ?_) (fun x => ?_)
  · exact (((PB.const 2).mul PB.id').add (PB.const 6)).add ((htp.add hqp).add (PB.const 1))
  · cases x with
    | inl y =>
      have hl : len (Sum.inl y : β ⊕ γ) = len y + 3 := by simp [len, wd, Enc.toV, code]
      have c1 := unconsF_within (.bit false) (Enc.toV y) M A B N
      have c2 := within_branch (P := Q) (Q := P) false (tagHead_eq false (wd y ++ M) A B N) (hP y M A B N)
      refine (c1.seq c2).mono ?_
      have h1 : (code (.bit false)).length = 1 := rfl
      have h2 : (code (Enc.toV y)).length = len y := rfl
      have h3 : t (len y) ≤ t (len y + 3) := htm (by omega)
      simp only [hl, h1, h2]
      omega
    | inr z =>
      have hl : len (Sum.inr z : β ⊕ γ) = len z + 3 := by simp [len, wd, Enc.toV, code]
      have c1 := unconsF_within (.bit true) (Enc.toV z) M A B N
      have c2 := within_branch (P := Q) (Q := P) true (tagHead_eq true (wd z ++ M) A B N) (hQ z M A B N)
      refine (c1.seq c2).mono ?_
      have h1 : (code (.bit true)).length = 1 := rfl
      have h2 : (code (Enc.toV z)).length = len z := rfl
      have h3 : q (len z) ≤ q (len z + 3) := hqm (by omega)
      simp only [hl, h1, h2]
      omega
  · cases x with
    | inl y =>
      have hl : len (Sum.inl y : β ⊕ γ) = len y + 3 := by simp [len, wd, Enc.toV, code]
      have h3 : t (len y) ≤ t (len y + 3) := htm (by omega)
      have h4 := hPl y
      simp only [hl, Sum.elim_inl]
      omega
    | inr z =>
      have hl : len (Sum.inr z : β ⊕ γ) = len z + 3 := by simp [len, wd, Enc.toV, code]
      have h3 : q (len z) ≤ q (len z + 3) := hqm (by omega)
      have h4 := hQl z
      simp only [hl, Sum.elim_inr]
      omega

/-! ### Is the list empty? -/

/-- Look at the second symbol of the item on top of the main stack: a closing bracket means that the
item is ⟨⟩ (label false),
anything else that it is a pair (label true). The stack is left as it was (the first symbol, an
opening bracket, is popped
and pushed back). -/
def nilHead : TM2.Stmt (fun _ : Stk => Sym) Bool (Option Sym) :=
  .pop .main (fun _ _ => none) <| .peek .main (fun _ o => o) <| .push .main (fun _ => .L) <|
    .branch (fun s => s == some .R) (.load (fun _ => none) <| .goto fun _ => false)
      (.load (fun _ => none) <| .goto fun _ => true)

theorem nilHead_nil (M A B N : List Sym) :
    TM2.stepAux nilHead none (st (.L :: .R :: M) A B N) = ⟨some false, none, st (.L :: .R :: M) A B N⟩ := by
  simp [nilHead, TM2.stepAux]

theorem nilHead_cons (x : V) (M A B N : List Sym) :
    TM2.stepAux nilHead none (st (.L :: (code x ++ M)) A B N) = ⟨some true, none, st (.L :: (code x ++ M)) A B N⟩ := by
  cases x <;> simp [nilHead, TM2.stepAux, code]

/-- Put the tag b on the item on top of the main stack. -/
def tagF (b : Bool) : Fr := (pushW [.bit b]).seq consF

theorem tagF_within (b : Bool) (x : V) (M A B N : List Sym) :
    (tagF b).Within (st (code x ++ M) A B N) (2 * (code x).length + 9) (st (code (.cons (.bit b) x) ++ M) A B N) := by
  have c1 := pushW_within (code x ++ M) A B N [.bit b]
  have c2 := consF_within (.bit b) x M A B N
  refine (c1.seq c2).mono ?_
  have h1 : (code (.bit b)).length = 1 := rfl
  omega

/-- A list is empty, or it has a first element and a rest. -/
def listSplit : List β → Unit ⊕ β × List β
  | [] => .inl ()
  | e :: r => .inr (e, r)

theorem listSplit_poly : PolyT (listSplit : List β → Unit ⊕ β × List β) := by
  refine PolyT.of (Frag.branch nilHead (tagF true) (tagF false)) (t := fun n => 2 * n + 9 + 1) (s := fun n => n + 3)
    ?_ ?_ (fun l M A B N => ?_) (fun l => ?_)
  · exact (((PB.const 2).mul PB.id').add (PB.const 9)).add (PB.const 1)
  · exact PB.id'.add (PB.const 3)
  · cases l with
    | nil => exact within_branch false (nilHead_nil M A B N) (tagF_within false .nil M A B N)
    | cons e r =>
      have h := nilHead_cons (Enc.toV e) (wd r ++ [.R] ++ M) A B N
      have e0 : wd (e :: r) ++ M = .L :: (code (Enc.toV e) ++ (wd r ++ [.R] ++ M)) := by
        simp [wd, Enc.toV, code]
      have c := tagF_within true (Enc.toV (e :: r)) M A B N
      rw [← e0] at h
      exact within_branch true h c
  · cases l with
    | nil => simp [len, wd, Enc.toV, code, listSplit]
    | cons e r => simp [len, wd, Enc.toV, code, listSplit]; omega

/-! ### The case distinctions -/

/-- Case distinction on a Boolean c x; both branches see the context x. -/
theorem cond' {c : α → Bool} {f g : α → β} (hc : PolyT c) (hf : PolyT f) (hg : PolyT g) :
    PolyT (fun x => bif c x then f x else g x) := by
  have h1 : PolyT (fun p : Bool × α => (bif p.1 then Sum.inr p.2 else Sum.inl p.2 : α ⊕ α)) :=
    of_wd (f := fun p : Bool × α => p) id' id (fun _ => rfl) (fun p => by rcases p with ⟨_ | _, x⟩ <;> rfl)
  exact (comp (sumCore hg hf) (comp h1 (prodMk hc id'))).congr (fun x => by dsimp only; cases c x <;> rfl)
/-- The same for `if … then … else` on a decidable proposition c x. -/
theorem ite' {c : α → Prop} [DecidablePred c] {f g : α → β} (hc : PolyT fun x => decide (c x)) (hf : PolyT f)
    (hg : PolyT g) : PolyT (fun x => if c x then f x else g x) :=
  (cond' hc hf hg).congr (fun x => by by_cases h : c x <;> simp [h])
/-- Case distinction on a sum s x; each branch sees the context x and what lies under the tag. -/
theorem sumElim {s : α → β ⊕ γ} {f : α → β → δ} {g : α → γ → δ} (hs : PolyT s)
    (hf : PolyT fun p : α × β => f p.1 p.2) (hg : PolyT fun p : α × γ => g p.1 p.2) :
    PolyT (fun x => (s x).elim (f x) (g x)) := by
  -- a sum is a pair of a bit and a tree; hand the context to what lies under the tag
  let _ : Enc V := ⟨id⟩
  have hd : PolyT (fun p : (β ⊕ γ) × α =>
      (p.1.elim (fun y => Sum.inl (p.2, y)) (fun z => Sum.inr (p.2, z)) : α × β ⊕ α × γ)) :=
    of_wd (f := fun q : (Bool × V) × α => (q.1.1, (q.2, q.1.2))) (by exact prodMk (fst (fst id')) (prodMk (snd id') (snd (fst id'))))
      (fun p => ((p.1.elim (fun _ => false) (fun _ => true), p.1.elim Enc.toV Enc.toV), p.2))
      (fun p => by rcases p with ⟨y | z, x⟩ <;> rfl) (fun p => by rcases p with ⟨y | z, x⟩ <;> rfl)
  exact (comp (sumCore hf hg) (comp hd (prodMk hs id'))).congr (fun x => by dsimp only; cases s x <;> rfl)
/-- Case distinction on a list l x: it is empty, or it has a first element and a rest; both branches
see the context x. -/
theorem listCases {l : α → List β} {d : α → γ} {f : α → β → List β → γ} (hl : PolyT l) (hd : PolyT d)
    (hf : PolyT fun p : α × β × List β => f p.1 p.2.1 p.2.2) :
    PolyT (fun x => match l x with | [] => d x | e :: r => f x e r) :=
  (sumElim (f := fun x _ => d x) (g := fun x q => f x q.1 q.2) (comp listSplit_poly hl) (comp hd (fst id')) hf).congr
    (fun x => by cases l x <;> rfl)
/-- Case distinction on an option o x; both branches see the context x. -/
theorem optionElim {o : α → Option β} {d : α → γ} {f : α → β → γ} (ho : PolyT o) (hd : PolyT d)
    (hf : PolyT fun p : α × β => f p.1 p.2) : PolyT (fun x => (o x).elim (d x) (f x)) := by
  -- an option has the tree of the list of its elements
  have h1 : PolyT (fun x => (o x).toList) :=
    of_wd ho id (fun _ => rfl) (fun x => by show wd (o x).toList = wd (o x); cases o x <;> rfl)
  have h2 : PolyT fun p : α × β × List β => f p.1 p.2.1 :=
    comp (g := fun p : α × β × List β => (p.1, p.2.1)) hf (by exact prodMk (fst id') (fst (snd id')))
  exact (listCases (f := fun x e _ => f x e) h1 hd h2).congr (fun x => by cases o x <;> rfl)

end Groundwork.PolyT

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/





/-! Closure of polynomial time under folds over lists; a fold is the only form of loop that the
certificates of polynomial time provide. The function folded may use the context x.
The lengths of all intermediate values must be bounded by a polynomial in the length of x. -/



namespace Groundwork.PolyT

open TM Turing

variable {α β γ δ ε : Type} [Enc α] [Enc β] [Enc γ] [Enc δ] [Enc ε]

/-! ### The loop -/

/-- The head of the loop. On the main stack lies the word of a list, then the word of the state. If
the list is empty its word
is removed and the loop is left; else its opening bracket is removed and the body is entered. -/
def foldHead : TM2.Stmt (fun _ : Stk => Sym) Unit (Option Sym) :=
  .pop .main (fun _ _ => none) <| .pop .main (fun _ o => o) <|
    .branch (fun s => s == some .R) (.load (fun _ => none) .halt)
      (.push .main (fun s => s.getD .L) <| .load (fun _ => none) <| .goto fun _ => ())

/-- The body: park the first element on a and the rest of the list on b, remove the closing bracket,
fetch the element, pair it
with the state, apply P, fetch the rest of the list. -/
def foldBody (P : Fr) : Fr :=
  ((((((mv .main .a).seq (mv .main .b)).seq pop1).seq (mv .a .main)).seq consF).seq P).seq (mv .b .main)

/-- The loop: the head, then the body, again and again until the list is empty. -/
def foldLoop (P : Fr) : Fr := Frag.loop foldHead (foldBody P)

theorem code_ne_R (x : V) : ∃ s w, code x = s :: w ∧ (s == Sym.R) = false := by
  cases x with
  | nil => exact ⟨_, _, rfl, by decide⟩
  | bit b => exact ⟨_, _, rfl, by simp⟩
  | cons x y => exact ⟨_, _, rfl, by decide⟩

theorem foldHead_nil (M A B N : List Sym) :
    TM2.stepAux foldHead none (st (.L :: .R :: M) A B N) = ⟨none, none, st M A B N⟩ := by
  simp [foldHead, TM2.stepAux]

theorem foldHead_cons (x : V) (M A B N : List Sym) :
    TM2.stepAux foldHead none (st (.L :: (code x ++ M)) A B N) = ⟨some (), none, st (code x ++ M) A B N⟩ := by
  obtain ⟨s, w, e, hs⟩ := code_ne_R x
  simp [foldHead, TM2.stepAux, e, hs]

/-- The steps of one round: Lb bounds the length of the word of the list, Bd that of the states, t
the steps of P. -/
def roundT (t : ℕ → ℕ) (Lb Bd : ℕ) : ℕ := 6 * Lb + 2 * Bd + 12 + t (Lb + Bd + 2)

/-- The loop computes the fold. -/
theorem foldLoop_within {σ : Type} [Enc σ] {h : ε × σ → σ} {P : Fr} {t : ℕ → ℕ} (ht : Monotone t)
    (hP : ∀ (p : ε × σ) (M A B N : List Sym), P.Within (st (wd p ++ M) A B N) (t (len p)) (st (wd (h p) ++ M) A B N))
    (Lb Bd : ℕ) (M A B N : List Sym) : ∀ (l : List ε) (s : σ), len l ≤ Lb →
      (∀ k, len ((l.take k).foldl (fun s e => h (e, s)) s) ≤ Bd) →
      (foldLoop P).Within (st (wd l ++ (wd s ++ M)) A B N) (l.length * roundT t Lb Bd + 1)
        (st (wd (l.foldl (fun s e => h (e, s)) s) ++ M) A B N)
  | [], s, _, _ => by
    refine ⟨1, by simp, ?_⟩
    exact Frag.loop_runs_exit (foldHead_nil _ A B N)
  | e :: r, s, hL, hB => by
    have hs : len s ≤ Bd := by simpa using hB 0
    have hlc := len_cons e r
    have ih := foldLoop_within ht hP Lb Bd M A B N r (h (e, s)) (by omega) (fun k => by simpa using hB (k + 1))
    -- the body
    have b1 := toA_within (Enc.toV e) (wd r ++ (.R :: (wd s ++ M))) A B N
    have b2 := toB_within (Enc.toV r) (.R :: (wd s ++ M)) (mirror (wd e) ++ A) B N
    have b3 := pop1_within (wd s ++ M) (mirror (wd e) ++ A) (mirror (wd r) ++ B) N .R
    have b4 := fromA_within (Enc.toV e) (wd s ++ M) A (mirror (wd r) ++ B) N
    have b5 := consF_within (Enc.toV e) (Enc.toV s) M A (mirror (wd r) ++ B) N
    have b6 := hP (e, s) M A (mirror (wd r) ++ B) N
    have b7 := fromB_within (Enc.toV r) (wd (h (e, s)) ++ M) A B N
    obtain ⟨n, hn, hbody⟩ := (((((b1.seq b2).seq b3).seq b4).seq b5).seq b6).seq b7
    obtain ⟨m, hm, hrest⟩ := ih
    have hhead := foldHead_cons (Enc.toV e) (wd r ++ (.R :: (wd s ++ M))) A B N
    have e0 : wd (e :: r) ++ (wd s ++ M) = .L :: (code (Enc.toV e) ++ (wd r ++ (.R :: (wd s ++ M)))) := by
      simp only [wd_cons, List.cons_append, List.append_assoc]
      rfl
    refine ⟨1 + n + m, ?_, ?_⟩
    · have h1 : t (len (e, s)) ≤ t (Lb + Bd + 2) := ht (by rw [len_pair]; omega)
      have h2 : (code (Enc.toV e)).length = len e := rfl
      have h3 : (code (Enc.toV r)).length = len r := rfl
      have h4 : (code (Enc.toV s)).length = len s := rfl
      rw [h2, h3, h4] at hn
      have h5 : (e :: r).length * roundT t Lb Bd = r.length * roundT t Lb Bd + roundT t Lb Bd := by
        rw [List.length_cons, Nat.succ_mul]
      unfold roundT at h5 ⊢
      unfold roundT at hm
      omega
    · rw [e0]
      exact Frag.loop_runs_iter hhead hbody hrest

omit [Enc α] [Enc γ] [Enc ε] in
/-- The fold keeps the context in the first component of its state. -/
theorem foldl_ctx (g : α → γ → ε → γ) (x : α) : ∀ (l : List ε) (c : γ),
    l.foldl (fun (s : α × γ) e => (s.1, g s.1 s.2 e)) (x, c) = (x, l.foldl (g x) c)
  | [], _ => rfl
  | e :: r, c => by simp only [List.foldl_cons]; exact foldl_ctx g x r _

/-- The fold: if l, a and g are polynomial-time and a polynomial in len x bounds the lengths of all
intermediate values,
then x ↦ (l x).foldl (g x) (a x) is polynomial-time. -/
theorem foldl {l : α → List ε} {a : α → γ} {g : α → γ → ε → γ} (hl : PolyT l) (ha : PolyT a)
    (hg : PolyT fun p : α × γ × ε => g p.1 p.2.1 p.2.2)
    (hB : ∃ t, PB t ∧ ∀ x (k : ℕ), len (((l x).take k).foldl (g x) (a x)) ≤ t (len x)) :
    PolyT (fun x => (l x).foldl (g x) (a x)) := by
  obtain ⟨tB, htB, hB⟩ := hB
  -- the step on states (x, c), the start, the end
  have hh : PolyT fun p : ε × α × γ => (p.2.1, g p.2.1 p.2.2 p.1) :=
    prodMk (by exact fst (snd id')) (comp (g := fun p : ε × α × γ => (p.2.1, p.2.2, p.1)) hg (by exact prodMk (fst (snd id')) (prodMk (snd (snd id')) (fst id'))))
  have h0 : PolyT fun x => (l x, (x, a x)) := by exact prodMk hl (prodMk id' ha)
  have h1 : PolyT fun s : α × γ => s.2 := by exact snd id'
  obtain ⟨P, t, htp, htm, hP, -⟩ := hh.elim
  obtain ⟨Q, q, hqp, hqm, hQ, hQl⟩ := h0.elim
  obtain ⟨Z, z, hzp, hzm, hZ, -⟩ := h1.elim
  refine PolyT.of (((Q.seq unconsF).seq (foldLoop P)).seq Z)
    (t := fun n => q n + (2 * q n + 6) + (q n * roundT t (q n) (n + tB n + 2) + 1) + z (n + tB n + 2)) (s := tB)
    ?_ htB (fun x M A B N => ?_) (fun x => by simpa using hB x (l x).length)
  · unfold roundT
    have hb : PB fun n => n + tB n + 2 := (PB.id'.add htB).add (PB.const 2)
    exact (((hqp.add (((PB.const 2).mul hqp).add (PB.const 6))).add ((hqp.mul (((((PB.const 6).mul hqp).add
      ((PB.const 2).mul hb)).add (PB.const 12)).add (htp.comp ((hqp.add hb).add (PB.const 2))))).add (PB.const 1)))).add
      (hzp.comp hb)
  · have hlen := hQl x
    rw [len_pair, len_pair] at hlen
    have c1 := hQ x M A B N
    have c2 := unconsF_within (Enc.toV (l x)) (Enc.toV (x, a x)) M A B N
    have hst : ∀ k, len (((l x).take k).foldl (fun (s : α × γ) e => (s.1, g s.1 s.2 e)) (x, a x)) ≤ len x + tB (len x) + 2 := by
      intro k
      rw [foldl_ctx, len_pair]
      have := hB x k
      omega
    have c3 := foldLoop_within (h := fun p : ε × α × γ => (p.2.1, g p.2.1 p.2.2 p.1)) htm hP (q (len x))
      (len x + tB (len x) + 2) M A B N (l x) (x, a x) (by omega) hst
    rw [foldl_ctx] at c3
    have c4 := hZ (x, (l x).foldl (g x) (a x)) M A B N
    refine (((c1.seq c2).seq c3).seq c4).mono ?_
    have e1 : (code (Enc.toV (l x))).length = len (l x) := rfl
    have e2 : (code (Enc.toV (x, a x))).length = len (x, a x) := rfl
    have e3 : z (len (x, (l x).foldl (g x) (a x))) ≤ z (len x + tB (len x) + 2) := hzm (by
      rw [len_pair]; have := hB x (l x).length; simp only [List.take_length] at this; omega)
    have e4 : (l x).length * roundT t (q (len x)) (len x + tB (len x) + 2) ≤
        q (len x) * roundT t (q (len x)) (len x + tB (len x) + 2) :=
      Nat.mul_le_mul_right _ ((length_le_len _).trans (by omega))
    rw [e1, e2, len_pair]
    omega

/-- The fold when every step adds at most b(len x) to the length, b a polynomial bound. -/
theorem foldl_add {l : α → List ε} {a : α → γ} {g : α → γ → ε → γ} (hl : PolyT l) (ha : PolyT a)
    (hg : PolyT fun p : α × γ × ε => g p.1 p.2.1 p.2.2)
    (hB : ∃ b, PB b ∧ ∀ x c, ∀ e ∈ l x, len (g x c e) ≤ len c + b (len x)) :
    PolyT (fun x => (l x).foldl (g x) (a x)) := by
  obtain ⟨b, hb, hB⟩ := hB
  obtain ⟨-, tl, htl, -, -, hll⟩ := hl.elim
  obtain ⟨-, ta, hta, -, -, hla⟩ := ha.elim
  refine foldl hl ha hg ⟨fun n => ta n + tl n * b n, hta.add (htl.mul hb), fun x k => ?_⟩
  have key : ∀ (r : List ε) (c : γ), (∀ e ∈ r, e ∈ l x) → len (r.foldl (g x) c) ≤ len c + r.length * b (len x) := by
    intro r
    induction r with
    | nil => intro c _; simp
    | cons e r ih =>
      intro c hr
      have h1 := ih (g x c e) fun e' he' => hr e' (List.mem_cons_of_mem _ he')
      have h2 := hB x c e (hr e List.mem_cons_self)
      rw [List.foldl_cons, List.length_cons, Nat.succ_mul]
      omega
  have h1 := key ((l x).take k) (a x) fun e he => List.mem_of_mem_take he
  have h2 : ((l x).take k).length * b (len x) ≤ tl (len x) * b (len x) :=
    Nat.mul_le_mul_right _ (((List.length_take_le' _ _).trans (length_le_len _)).trans (hll x))
  have h3 := hla x
  change _ ≤ ta (len x) + tl (len x) * b (len x)
  omega

end Groundwork.PolyT

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/





/-! Closure lemmas for `PolyT`: if the arguments are computed in polynomial time, then so are
Boolean operations on them,
`decide` of propositions built from them with logical connectives, and equality tests (class `EqT`).
The lemmas are tagged for `fun_prop`, and each
is named after the function that it certifies. -/



namespace Groundwork.PolyT

variable {α β γ δ ε : Type} [Enc α] [Enc β] [Enc γ] [Enc δ] [Enc ε]

theorem and' {f g : α → Bool} (hf : PolyT f) (hg : PolyT g) :
    PolyT (fun x => f x && g x) := by
  exact (cond' hf hg (const false)).congr fun x => by cases f x <;> rfl

theorem or' {f g : α → Bool} (hf : PolyT f) (hg : PolyT g) :
    PolyT (fun x => f x || g x) := by
  exact (cond' hf (const true) hg).congr fun x => by cases f x <;> rfl

theorem not' {f : α → Bool} (hf : PolyT f) :
    PolyT (fun x => !f x) := by
  exact (cond' hf (const false) (const true)).congr fun x => by cases f x <;> rfl

theorem xor' {f g : α → Bool} (hf : PolyT f) (hg : PolyT g) :
    PolyT (fun x => f x ^^ g x) := by
  exact (cond' hf (not' hg) hg).congr fun x => by cases f x <;> cases g x <;> rfl

theorem toNat' {f : α → Bool} (hf : PolyT f) :
    PolyT (fun x => (f x).toNat) := by
  exact (cond' hf (const 1) (const 0)).congr fun x => by cases f x <;> rfl

theorem decide_eq_true {f : α → Bool} (hf : PolyT f) :
    PolyT (fun x => decide (f x = true)) := by
  exact hf.congr fun x => by cases f x <;> rfl

theorem decide_eq_false {f : α → Bool} (hf : PolyT f) :
    PolyT (fun x => decide (f x = false)) := by
  exact (not' hf).congr fun x => by cases f x <;> rfl

theorem decide_and {p q : α → Prop} [DecidablePred p] [DecidablePred q] (hp : PolyT fun x => decide (p x))
    (hq : PolyT fun x => decide (q x)) :
    PolyT (fun x => decide (p x ∧ q x)) := by
  exact (and' hp hq).congr fun x => (Bool.decide_and _ _).symm

theorem decide_or {p q : α → Prop} [DecidablePred p] [DecidablePred q] (hp : PolyT fun x => decide (p x))
    (hq : PolyT fun x => decide (q x)) :
    PolyT (fun x => decide (p x ∨ q x)) := by
  exact (or' hp hq).congr fun x => (Bool.decide_or _ _).symm

theorem decide_not {p : α → Prop} [DecidablePred p] (hp : PolyT fun x => decide (p x)) :
    PolyT (fun x => decide (¬ p x)) := by
  exact (not' hp).congr fun x => (_root_.decide_not (p := p x)).symm

/-- Equality on β can be tested in polynomial time. -/
class EqT (β : Type) [Enc β] [DecidableEq β] : Prop where
  eq : PolyT fun p : β × β => decide (p.1 = p.2)

theorem decide_eq [DecidableEq β] [EqT β] {f g : α → β} (hf : PolyT f) (hg : PolyT g) :
    PolyT (fun x => decide (f x = g x)) := by
  exact comp EqT.eq (prodMk hf hg)

theorem decide_ne [DecidableEq β] [EqT β] {f g : α → β} (hf : PolyT f) (hg : PolyT g) :
    PolyT (fun x => decide (f x ≠ g x)) := by
  exact decide_not (decide_eq hf hg)

/-- `==` in polynomial time. The `BEq` instance is a separate argument, lawful but not necessarily
the one made from
`DecidableEq`: the instances of Lean's core library on pairs, options and lists are not. `EqT` is
stated with `DecidableEq`. -/
theorem beq' [DecidableEq β] [EqT β] [BEq β] [LawfulBEq β] {f g : α → β} (hf : PolyT f) (hg : PolyT g) :
    PolyT (fun x => f x == g x) := by
  exact (decide_eq hf hg).congr fun x => (beq_eq_decide _ _).symm

/-- `!=` in polynomial time (`BEq` as for `beq'`). -/
theorem bne' [DecidableEq β] [EqT β] [BEq β] [LawfulBEq β] {f g : α → β} (hf : PolyT f) (hg : PolyT g) :
    PolyT (fun x => f x != g x) := by
  exact (not' (beq' hf hg)).congr fun _ => rfl

instance : EqT Bool :=
  ⟨(not' (xor' (fst id') (snd id'))).congr fun p => by rcases p with ⟨_ | _, _ | _⟩ <;> rfl⟩
instance : EqT Unit := ⟨(const true).congr fun _ => rfl⟩
instance [DecidableEq β] [DecidableEq γ] [EqT β] [EqT γ] : EqT (β × γ) :=
  ⟨(and' (decide_eq (fst (fst id')) (fst (snd id'))) (decide_eq (snd (fst id')) (snd (snd id')))).congr fun p => by
    rw [← Bool.decide_and]; exact decide_eq_decide.2 Prod.ext_iff.symm⟩
instance [DecidableEq β] [EqT β] : EqT (Option β) :=
  ⟨(optionElim (o := fun p : Option β × Option β => p.1) (d := fun p => p.2.elim true fun _ => false)
      (f := fun p a => p.2.elim false fun b => decide (a = b)) (fst id')
      (optionElim (f := fun _ _ => false) (snd id') (const true) (const false))
      (optionElim (o := fun q : (Option β × Option β) × β => q.1.2) (f := fun q b => decide (q.2 = b)) (snd (fst id'))
        (const false) (decide_eq (snd (fst id')) (snd id')))).congr fun p => by
    rcases p with ⟨_ | a, _ | b⟩ <;> simp⟩
instance [DecidableEq β] [DecidableEq γ] [EqT β] [EqT γ] : EqT (β ⊕ γ) :=
  ⟨(sumElim (s := fun p : (β ⊕ γ) × (β ⊕ γ) => p.1)
      (f := fun p a => p.2.elim (fun b => decide (a = b)) fun _ => false)
      (g := fun p a => p.2.elim (fun _ => false) fun b => decide (a = b)) (fst id')
      (sumElim (s := fun q : ((β ⊕ γ) × (β ⊕ γ)) × β => q.1.2) (f := fun q b => decide (q.2 = b)) (g := fun _ _ => false)
        (snd (fst id')) (decide_eq (snd (fst id')) (snd id')) (const false))
      (sumElim (s := fun q : ((β ⊕ γ) × (β ⊕ γ)) × γ => q.1.2) (f := fun _ _ => false) (g := fun q b => decide (q.2 = b))
        (snd (fst id')) (const false) (decide_eq (snd (fst id')) (snd id')))).congr fun p => by
    rcases p with ⟨a | a, b | b⟩ <;> simp⟩

end Groundwork.PolyT

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/




/-! Polynomial time for lists: reverse, append, foldr, map, filter, all, any, flatMap, filterMap,
find?. Each lemma tagged
`fun_prop` says that one function of `List` preserves `PolyT`. Everything comes from the fold. -/



namespace Groundwork.PolyT

variable {α β γ δ ε : Type} [Enc α] [Enc β] [Enc γ] [Enc δ] [Enc ε]

/-- The length of the result of a polynomial-time function has a monotone polynomial bound. -/
theorem len_bound {f : α → β} (hf : PolyT f) : ∃ t, PB t ∧ Monotone t ∧ ∀ x, len (f x) ≤ t (len x) := by
  obtain ⟨_, t, ht, hm, _, hlen⟩ := hf.elim
  exact ⟨t, ht, hm, hlen⟩

/-- A function of the context and of a member of a polynomial-time list has values of polynomial
length. -/
theorem len_bound_mem {f : α → β → γ} {l : α → List β} (hf : PolyT fun p : α × β => f p.1 p.2) (hl : PolyT l) :
    ∃ b, PB b ∧ ∀ x, ∀ e ∈ l x, len (f x e) ≤ b (len x) := by
  obtain ⟨t, ht, hm, hft⟩ := len_bound hf
  obtain ⟨s, hs, _, hls⟩ := len_bound hl
  refine ⟨fun n => t (n + s n + 2), ht.comp ((PB.id'.add hs).add (PB.const 2)), fun x e he => ?_⟩
  refine (hft (x, e)).trans (hm ?_)
  rw [len_pair]
  have := (len_le_of_mem he).trans (hls x)
  omega

/-- A two-argument function after polynomial-time arguments. -/
theorem comp₂ {f : α → β → γ} {a : δ → α} {b : δ → β} (hf : PolyT fun p : α × β => f p.1 p.2) (ha : PolyT a)
    (hb : PolyT b) : PolyT fun x => f (a x) (b x) :=
  PolyT.comp (f := fun p : α × β => f p.1 p.2) (g := fun x => (a x, b x)) hf (prodMk ha hb)

omit [Enc β] in
private theorem foldl_cons_eq (l acc : List β) : l.foldl (fun c e => e :: c) acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons e l ih => simp [ih]

/-- Pushing the members of one list, first to last, on another. -/
theorem reverseAppend {l l' : α → List β} (hl : PolyT l) (hl' : PolyT l') :
    PolyT (fun x => (l x).reverse ++ l' x) := by
  obtain ⟨s, hs, _, hls⟩ := len_bound hl
  have h : PolyT (fun x => (l x).foldl (fun c e => e :: c) (l' x)) := by
    refine foldl_add (g := fun _ c e => e :: c) hl hl' (by exact cons' (snd (snd id')) (fst (snd id'))) ⟨fun n => s n + 2, hs.add (PB.const 2), ?_⟩
    intro x c e he
    have := (len_le_of_mem he).trans (hls x)
    simp only [len_cons]
    omega
  exact h.congr fun x => foldl_cons_eq _ _

theorem reverse {l : α → List β} (hl : PolyT l) :
    PolyT (fun x => (l x).reverse) :=
  (reverseAppend hl (const [])).congr fun x => by simp

theorem append {l l' : α → List β} (hl : PolyT l) (hl' : PolyT l') :
    PolyT (fun x => l x ++ l' x) :=
  (reverseAppend (reverse hl) hl').congr fun x => by simp

/-- The fold from the right when the fold of every suffix of the list has length at most t(len x). -/
theorem foldr {l : α → List ε} {a : α → γ} {g : α → ε → γ → γ} (hl : PolyT l) (ha : PolyT a)
    (hg : PolyT fun p : α × ε × γ => g p.1 p.2.1 p.2.2)
    (hB : ∃ t, PB t ∧ ∀ x (k : ℕ), len (((l x).drop k).foldr (g x) (a x)) ≤ t (len x)) :
    PolyT (fun x => (l x).foldr (g x) (a x)) := by
  obtain ⟨t, ht, hB⟩ := hB
  have hg' : PolyT fun p : α × γ × ε => g p.1 p.2.2 p.2.1 :=
    PolyT.comp (f := fun p : α × ε × γ => g p.1 p.2.1 p.2.2) (g := fun p : α × γ × ε => (p.1, p.2.2, p.2.1)) hg
      (by exact prodMk (fst id') (prodMk (snd (snd id')) (fst (snd id'))))
  have h : PolyT (fun x => (l x).reverse.foldl (fun c e => g x e c) (a x)) := by
    refine foldl (g := fun x c e => g x e c) (reverse hl) ha hg' ⟨t, ht, fun x k => ?_⟩
    rw [List.take_reverse, List.foldl_reverse]
    exact hB x _
  exact h.congr fun x => by rw [List.foldl_reverse]

/-- The fold from the right when every step adds at most b(len x) to the length. -/
theorem foldr_add {l : α → List ε} {a : α → γ} {g : α → ε → γ → γ} (hl : PolyT l) (ha : PolyT a)
    (hg : PolyT fun p : α × ε × γ => g p.1 p.2.1 p.2.2)
    (hB : ∃ b, PB b ∧ ∀ x c, ∀ e ∈ l x, len (g x e c) ≤ len c + b (len x)) :
    PolyT (fun x => (l x).foldr (g x) (a x)) := by
  obtain ⟨b, hb, hB⟩ := hB
  have hg' : PolyT fun p : α × γ × ε => g p.1 p.2.2 p.2.1 :=
    PolyT.comp (f := fun p : α × ε × γ => g p.1 p.2.1 p.2.2) (g := fun p : α × γ × ε => (p.1, p.2.2, p.2.1)) hg
      (by exact prodMk (fst id') (prodMk (snd (snd id')) (fst (snd id'))))
  have h : PolyT (fun x => (l x).reverse.foldl (fun c e => g x e c) (a x)) :=
    foldl_add (g := fun x c e => g x e c) (reverse hl) ha hg'
      ⟨b, hb, fun x c e he => hB x c e (List.mem_reverse.1 he)⟩
  exact h.congr fun x => by rw [List.foldl_reverse]

theorem map {f : α → β → γ} {l : α → List β} (hf : PolyT fun p : α × β => f p.1 p.2) (hl : PolyT l) :
    PolyT (fun x => (l x).map (f x)) := by
  obtain ⟨b, hb, hfb⟩ := len_bound_mem hf hl
  have h : PolyT (fun x => (l x).foldr (fun e c => f x e :: c) []) := by
    refine foldr_add (g := fun x e c => f x e :: c) hl (const [])
      (cons' (comp₂ hf (by exact fst id') (by exact fst (snd id'))) (by exact snd (snd id'))) ⟨fun n => b n + 2, hb.add (PB.const 2), ?_⟩
    intro x c e he
    have := hfb x e he
    simp only [len_cons]
    omega
  exact h.congr fun x => by induction l x with
    | nil => rfl
    | cons e r ih => simp [ih]

theorem filter {f : α → β → Bool} {l : α → List β} (hf : PolyT fun p : α × β => f p.1 p.2) (hl : PolyT l) :
    PolyT (fun x => (l x).filter (f x)) := by
  obtain ⟨s, hs, _, hls⟩ := len_bound hl
  have h : PolyT (fun x => (l x).foldr (fun e c => bif f x e then e :: c else c) []) := by
    refine foldr_add (g := fun x e c => bif f x e then e :: c else c) hl (const [])
      (cond' (comp₂ hf (by exact fst id') (by exact fst (snd id'))) (by exact cons' (fst (snd id')) (snd (snd id'))) (by exact snd (snd id')))
      ⟨fun n => s n + 2, hs.add (PB.const 2), ?_⟩
    intro x c e he
    have := (len_le_of_mem he).trans (hls x)
    cases f x e
    · simp
    · simp only [cond_true, len_cons]
      omega
  exact h.congr fun x => by induction l x with
    | nil => rfl
    | cons e r ih => cases hfe : f x e <;> simp [ih, hfe]

theorem all {f : α → β → Bool} {l : α → List β} (hf : PolyT fun p : α × β => f p.1 p.2) (hl : PolyT l) :
    PolyT (fun x => (l x).all (f x)) := by
  have h : PolyT (fun x => (l x).foldr (fun e c => f x e && c) true) := by
    refine foldr_add (g := fun x e c => f x e && c) hl (const true)
      (and' (comp₂ hf (by exact fst id') (by exact fst (snd id'))) (by exact snd (snd id'))) ⟨fun _ => 0, PB.const 0, ?_⟩
    intro x c e _
    simp [len_bool]
  exact h.congr fun x => by induction l x with
    | nil => rfl
    | cons e r ih => simp [ih]

theorem any {f : α → β → Bool} {l : α → List β} (hf : PolyT fun p : α × β => f p.1 p.2) (hl : PolyT l) :
    PolyT (fun x => (l x).any (f x)) := by
  have h : PolyT (fun x => (l x).foldr (fun e c => f x e || c) false) := by
    refine foldr_add (g := fun x e c => f x e || c) hl (const false)
      (or' (comp₂ hf (by exact fst id') (by exact fst (snd id'))) (by exact snd (snd id'))) ⟨fun _ => 0, PB.const 0, ?_⟩
    intro x c e _
    simp [len_bool]
  exact h.congr fun x => by induction l x with
    | nil => rfl
    | cons e r ih => simp [ih]

theorem flatMap {f : α → β → List γ} {l : α → List β} (hf : PolyT fun p : α × β => f p.1 p.2) (hl : PolyT l) :
    PolyT (fun x => (l x).flatMap (f x)) := by
  obtain ⟨b, hb, hfb⟩ := len_bound_mem hf hl
  have h : PolyT (fun x => (l x).foldr (fun e c => f x e ++ c) []) := by
    refine foldr_add (g := fun x e c => f x e ++ c) hl (const [])
      (append (comp₂ hf (by exact fst id') (by exact fst (snd id'))) (by exact snd (snd id'))) ⟨b, hb, ?_⟩
    intro x c e he
    have := hfb x e he
    have := len_append (f x e) c
    omega
  exact h.congr fun x => by induction l x with
    | nil => rfl
    | cons e r ih => simp [ih]

theorem filterMap {f : α → β → Option γ} {l : α → List β} (hf : PolyT fun p : α × β => f p.1 p.2) (hl : PolyT l) :
    PolyT (fun x => (l x).filterMap (f x)) := by
  obtain ⟨b, hb, hfb⟩ := len_bound_mem hf hl
  have h : PolyT (fun x => (l x).foldr (fun e c => (f x e).elim c fun y => y :: c) []) := by
    refine foldr_add (g := fun x e c => (f x e).elim c fun y => y :: c) hl (const [])
      (optionElim (f := fun (p : α × β × List γ) y => y :: p.2.2) (comp₂ hf (by exact fst id') (by exact fst (snd id'))) (by exact snd (snd id'))
        (by exact cons' (snd id') (snd (snd (fst id'))))) ⟨b, hb, ?_⟩
    intro x c e he
    have := hfb x e he
    cases hfe : f x e with
    | none => simp
    | some y =>
      rw [hfe, len_some] at this
      simp only [Option.elim_some, len_cons]
      omega
  exact h.congr fun x => by induction l x with
    | nil => rfl
    | cons e r ih => cases hfe : f x e <;> simp [ih, hfe]

theorem find? {f : α → β → Bool} {l : α → List β} (hf : PolyT fun p : α × β => f p.1 p.2) (hl : PolyT l) :
    PolyT (fun x => (l x).find? (f x)) := by
  obtain ⟨s, hs, _, hls⟩ := len_bound hl
  have h : PolyT (fun x => (l x).foldr (fun e c => bif f x e then some e else c) none) := by
    refine foldr_add (g := fun x e c => bif f x e then some e else c) hl (const none)
      (cond' (comp₂ hf (by exact fst id') (by exact fst (snd id'))) (by exact some' (fst (snd id'))) (by exact snd (snd id')))
      ⟨fun n => s n + 4, hs.add (PB.const 4), ?_⟩
    intro x c e he
    have := (len_le_of_mem he).trans (hls x)
    cases f x e
    · simp
    · simp only [cond_true, len_some]
      omega
  exact h.congr fun x => by induction l x with
    | nil => rfl
    | cons e r ih => cases hfe : f x e <;> simp [ih, hfe]

end Groundwork.PolyT

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/




/-! Polynomial time for lists: heads and tails, flatten, zip, options, and equality of lists.
Every lemma tagged `fun_prop` says that the operation it is named after preserves `PolyT`. -/



namespace Groundwork.PolyT

variable {α β γ δ ε : Type} [Enc α] [Enc β] [Enc γ] [Enc δ] [Enc ε]

theorem flatten {l : α → List (List β)} (hl : PolyT l) :
    PolyT (fun x => (l x).flatten) :=
  (flatMap (f := fun _ b => b) (by exact snd id') hl).congr fun x => by simp

theorem isEmpty {l : α → List β} (hl : PolyT l) :
    PolyT (fun x => (l x).isEmpty) :=
  (listCases (d := fun _ => true) (f := fun _ _ _ => false) hl (by exact const true) (by exact const false)).congr
    fun x => by cases l x <;> rfl

theorem head? {l : α → List β} (hl : PolyT l) :
    PolyT (fun x => (l x).head?) :=
  (listCases (d := fun _ => none) (f := fun _ e _ => some e) hl (by exact const none) (by exact some' (fst (snd id')))).congr
    fun x => by cases l x <;> rfl

theorem headD {l : α → List β} {d : α → β} (hl : PolyT l) (hd : PolyT d) :
    PolyT (fun x => (l x).headD (d x)) :=
  (listCases (d := d) (f := fun _ e _ => e) hl hd (by exact fst (snd id'))).congr
    fun x => by cases l x <;> rfl

theorem tail {l : α → List β} (hl : PolyT l) :
    PolyT (fun x => (l x).tail) :=
  (listCases (d := fun _ => []) (f := fun _ _ r => r) hl (by exact const []) (by exact snd (snd id'))).congr
    fun x => by cases l x <;> rfl

theorem getLast? {l : α → List β} (hl : PolyT l) :
    PolyT (fun x => (l x).getLast?) :=
  (head? (reverse hl)).congr fun x => by simp

/-- One step of the zip: the state holds what is left of the second list and the pairs made so far,
last pair first. -/
def zipStep (s : List γ × List (β × γ)) (e : β) : List γ × List (β × γ) :=
  match s.1 with
  | [] => s
  | c :: r => (r, (e, c) :: s.2)

/-- The step of the zip is polynomial-time. -/
theorem zipStep_poly : PolyT fun p : (List γ × List (β × γ)) × β => zipStep p.1 p.2 :=
  (listCases (l := fun p : (List γ × List (β × γ)) × β => p.1.1) (d := fun p => p.1)
    (f := fun p c r => (r, (p.2, c) :: p.1.2)) (by exact fst (fst id')) (by exact fst id') (by exact prodMk (snd (snd id')) (cons' (prodMk (snd (fst id')) (fst (snd id'))) (snd (fst (fst id')))))).congr
    fun p => by rcases p with ⟨⟨_ | ⟨c, r⟩, acc⟩, e⟩ <;> rfl

omit [Enc β] [Enc γ] in
/-- What the fold of the step computes. -/
theorem foldl_zipStep (l : List β) (r : List γ) (acc : List (β × γ)) :
    l.foldl zipStep (r, acc) = (r.drop l.length, (l.zip r).reverse ++ acc) := by
  induction l generalizing r acc with
  | nil => simp
  | cons e l ih =>
    cases r with
    | nil => simpa [zipStep] using ih [] acc
    | cons c r => simpa [zipStep] using ih r ((e, c) :: acc)

/-- The zip is a fold of `zipStep`, then a reversal. -/
theorem zip {l : α → List β} {l' : α → List γ} (hl : PolyT l) (hl' : PolyT l') :
    PolyT (fun x => (l x).zip (l' x)) := by
  obtain ⟨_, t, ht, -, -, hlen⟩ := hl.elim
  have h : PolyT fun x => (l x).foldl zipStep (l' x, ([] : List (β × γ))) :=
    foldl_add (g := fun _ => zipStep) hl (by exact prodMk hl' (const []))
      (comp (g := fun p : α × (List γ × List (β × γ)) × β => (p.2.1, p.2.2)) zipStep_poly (by exact prodMk (fst (snd id')) (snd (snd id'))))
      ⟨fun n => t n + 2, ht.add (PB.const 2), by
        rintro x ⟨_ | ⟨c, r⟩, acc⟩ e he
        · exact Nat.le_add_right _ _
        · have h1 := len_le_of_mem he
          have h2 := hlen x
          change len (r, (e, c) :: acc) ≤ len (c :: r, acc) + (t (len x) + 2)
          rw [len_pair, len_pair, len_cons, len_cons, len_pair]
          omega⟩
  exact (reverse (snd h)).congr fun x => by simp [foldl_zipStep]

theorem optionMap {f : α → β → γ} {o : α → Option β} (hf : PolyT fun p : α × β => f p.1 p.2) (ho : PolyT o) :
    PolyT (fun x => (o x).map (f x)) :=
  (optionElim (d := fun _ => none) (f := fun x b => some (f x b)) ho (by exact const none) (by exact some' hf)).congr
    fun x => by cases o x <;> rfl

theorem optionBind {f : α → β → Option γ} {o : α → Option β} (hf : PolyT fun p : α × β => f p.1 p.2) (ho : PolyT o) :
    PolyT (fun x => (o x).bind (f x)) :=
  (optionElim (d := fun _ => none) (f := f) ho (by exact const none) hf).congr
    fun x => by cases o x <;> rfl

theorem optionGetD {o : α → Option β} {d : α → β} (ho : PolyT o) (hd : PolyT d) :
    PolyT (fun x => (o x).getD (d x)) :=
  (optionElim (d := d) (f := fun _ b => b) ho hd (by exact snd id')).congr
    fun x => by cases o x <;> rfl

theorem optionIsSome {o : α → Option β} (ho : PolyT o) :
    PolyT (fun x => (o x).isSome) :=
  (optionElim (d := fun _ => false) (f := fun _ _ => true) ho (by exact const false) (by exact const true)).congr
    fun x => by cases o x <;> rfl

theorem optionIsNone {o : α → Option β} (ho : PolyT o) :
    PolyT (fun x => (o x).isNone) :=
  (optionElim (d := fun _ => true) (f := fun _ _ => false) ho (by exact const true) (by exact const false)).congr
    fun x => by cases o x <;> rfl

/-- One step of the comparison of two lists: the state holds "equal so far" and what is left of the
second list. -/
def eqStep [DecidableEq β] (s : Bool × List β) (e : β) : Bool × List β :=
  match s.2 with
  | [] => (false, [])
  | c :: r => (s.1 && decide (e = c), r)

/-- The step of the comparison is polynomial-time. -/
theorem eqStep_poly [DecidableEq β] [EqT β] : PolyT fun p : (Bool × List β) × β => eqStep p.1 p.2 :=
  (listCases (l := fun p : (Bool × List β) × β => p.1.2) (d := fun _ => (false, []))
    (f := fun p c r => (p.1.1 && decide (p.2 = c), r)) (by exact snd (fst id')) (by exact const (false, [])) (by exact prodMk (and' (fst (fst (fst id'))) (decide_eq (snd (fst id')) (fst (snd id')))) (snd (snd id')))).congr
    fun p => by rcases p with ⟨⟨b, _ | ⟨c, r⟩⟩, e⟩ <;> rfl

omit [Enc β] in
/-- What the fold of the step computes. -/
theorem foldl_eqStep [DecidableEq β] (l r : List β) (b : Bool) :
    ((l.foldl eqStep (b, r)).1 && (l.foldl eqStep (b, r)).2.isEmpty) = (b && decide (l = r)) := by
  induction l generalizing r b with
  | nil => cases r <;> simp
  | cons e l ih =>
    cases r with
    | nil => simpa [eqStep] using ih [] false
    | cons c r => simpa [eqStep, Bool.and_assoc] using ih r (b && decide (e = c))

/-- Equality of lists is polynomial-time if equality of their elements is: a fold of `eqStep`. -/
instance [DecidableEq β] [EqT β] : EqT (List β) := ⟨by
  have hb : ∀ b : Bool, len b = 1 := fun _ => rfl
  have h : PolyT fun p : List β × List β => p.1.foldl eqStep (true, p.2) :=
    foldl_add (g := fun _ => eqStep) (by exact fst id') (by exact prodMk (const true) (snd id'))
      (comp (g := fun p : (List β × List β) × (Bool × List β) × β => (p.2.1, p.2.2)) eqStep_poly (by exact prodMk (fst (snd id')) (snd (snd id'))))
      ⟨fun _ => 0, PB.const 0, by
        rintro x ⟨b, _ | ⟨c, r⟩⟩ e -
        · change len (false, ([] : List β)) ≤ len (b, ([] : List β)) + 0
          rw [len_pair, len_pair, hb, hb]
        · change len (b && decide (e = c), r) ≤ len (b, c :: r) + 0
          rw [len_pair, len_pair, len_cons, hb, hb]
          omega⟩
  exact (and' (fst h) (isEmpty (snd h))).congr fun p => by simpa using foldl_eqStep p.1 p.2 true⟩

end Groundwork.PolyT

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/




/-! Polynomial time for binary numbers: digits, predecessor, sum, difference, comparison, min, max,
equality (`EqT ℕ`).

A number is written as the list of its binary digits, so a function into ℕ is polynomial-time as
soon as some word of digits of
its value is (`ofBits`; `bitsTrim` cuts off the leading zeros). Sum and difference are one and the
same walk, `bitRun`, computed
as a fold of `bitStep`: it goes through two words from the lowest digit and passes on a carry (or a
borrow); the last borrow of
a difference decides the comparison. -/



namespace Groundwork.PolyT

variable {α β γ δ ε : Type} [Enc α] [Enc β] [Enc γ] [Enc δ] [Enc ε]

/-! ### The value of a word of digits -/

/-- The number written by a word, lowest digit first; leading zeros are allowed. This is `ofWord` of
StepMachines/Prog/Chunks.lean
(see `foldr_bit` in Lib/List2.lean); the lemmas on digits are proved for `bval` because its
definition is a fold. -/
def bval (w : List Bool) : ℕ := w.foldr Nat.bit 0

theorem bval_nil : bval [] = 0 := rfl

theorem bval_cons (b : Bool) (w : List Bool) : bval (b :: w) = 2 * bval w + b.toNat := by
  simp [bval, Nat.bit_val]

/-- A word is worth its lowest digit plus twice the rest; an empty word counts as a zero digit. -/
theorem bval_eq (w : List Bool) : bval w = 2 * bval w.tail + (w.headD false).toNat := by
  cases w <;> simp [bval_cons, bval_nil]

theorem bval_bits (n : ℕ) : bval (Nat.bits n) = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [bval_nil]
  | bit b n h ih => rw [Nat.bits_append_bit _ _ h, bval_cons, ih, Nat.bit_val]

theorem bval_lt (w : List Bool) : bval w < 2 ^ w.length := by
  induction w with
  | nil => simp [bval_nil]
  | cons b w ih =>
    rw [bval_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

theorem eq_zero_of_bits_eq_nil {n : ℕ} (h : Nat.bits n = []) : n = 0 := by
  rw [← bval_bits n, h, bval_nil]

/-- The word without its leading zeros (which stand at its end). -/
def bitsTrim (w : List Bool) : List Bool :=
  w.foldr (fun b r => bif !b && r.isEmpty then [] else b :: r) []

theorem bitsTrim_cons (b : Bool) (w : List Bool) :
    bitsTrim (b :: w) = bif !b && (bitsTrim w).isEmpty then [] else b :: bitsTrim w := rfl

theorem bits_bval (w : List Bool) : Nat.bits (bval w) = bitsTrim w := by
  induction w with
  | nil => simp [bval_nil, bitsTrim]
  | cons b w ih =>
    rw [bitsTrim_cons, ← ih]
    by_cases h0 : bval w = 0
    · cases b
      · simp [bval_cons, h0]
      · have : bval (true :: w) = Nat.bit true (bval w) := rfl
        rw [this, Nat.bits_append_bit _ _ (fun _ => rfl)]; simp
    · have h1 : Nat.bits (bval w) ≠ [] := fun h => h0 (eq_zero_of_bits_eq_nil h)
      have : bval (b :: w) = Nat.bit b (bval w) := rfl
      have h2 : (Nat.bits (bval w)).isEmpty = false := by
        cases hh : Nat.bits (bval w) with
        | nil => exact absurd hh h1
        | cons _ _ => rfl
      rw [this, Nat.bits_append_bit _ _ (fun h => absurd h h0), h2, Bool.and_false, cond_false]

theorem length_bitsTrim_le (w : List Bool) : (bitsTrim w).length ≤ w.length := by
  induction w with
  | nil => simp [bitsTrim]
  | cons b w ih =>
    rw [bitsTrim_cons]
    cases h : (!b && (bitsTrim w).isEmpty) <;> simp
    omega

/-- A function into ℕ is polynomial-time if the word of its digits is: both are written in the same
way. -/
theorem of_bits {f : α → ℕ} (hf : PolyT fun x => Nat.bits (f x)) : PolyT f := hf

theorem bitsTrim' {w : α → List Bool} (hw : PolyT w) : PolyT (fun x => bitsTrim (w x)) := by
  obtain ⟨t, ht, _, hl⟩ := len_bound hw
  refine foldr (g := fun _ b r => bif !b && r.isEmpty then [] else b :: r) hw (const []) (by exact (
        cond' (and' (not' (fst (snd id'))) (isEmpty (snd (snd id')))) (const [])
            (cons' (fst (snd id')) (snd (snd id')))))
    ⟨t, ht, fun x k => ?_⟩
  refine le_trans ?_ (hl x)
  have h := length_bitsTrim_le ((w x).drop k)
  have h' : ((w x).drop k).length ≤ (w x).length := by simp
  change len (bitsTrim ((w x).drop k)) ≤ _
  rw [len_bools, len_bools]
  omega

/-- The converse of `of_bits`: the word of digits of a polynomial-time number is polynomial-time. -/
theorem bits {f : α → ℕ} (hf : PolyT f) :
    PolyT (fun x => Nat.bits (f x)) := hf

/-- The number written by a word, lowest digit first, is polynomial-time: the leading zeros are cut
off by `bitsTrim`. -/
theorem ofBits {w : α → List Bool} (hw : PolyT w) :
    PolyT (fun x => (w x).foldr Nat.bit 0) :=
  of_bits ((bitsTrim' hw).congr fun x => (bits_bval (w x)).symm)

theorem bval' {w : α → List Bool} (hw : PolyT w) : PolyT (fun x => bval (w x)) := ofBits hw

/-! ### One fold for sum and difference -/

/-- One step of the walk through two words u, v. The state is (carry, rest of u, rest of v, digits
written so far, last one
first); φ maps (carry, digit of u, digit of v) to (new carry, digit to write). A word that has run
out yields zeros. -/
def bitStep (φ : Bool × Bool × Bool → Bool × Bool) (s : Bool × List Bool × List Bool × List Bool) :
    Bool × List Bool × List Bool × List Bool :=
  ((φ (s.1, s.2.1.headD false, s.2.2.1.headD false)).1, s.2.1.tail, s.2.2.1.tail,
    (φ (s.1, s.2.1.headD false, s.2.2.1.headD false)).2 :: s.2.2.2)

/-- The walk through u and v with first carry c, one step for every entry of L: the last carry and
the digits written, lowest
first. -/
def bitRun (φ : Bool × Bool × Bool → Bool × Bool) : List Bool → Bool → List Bool → List Bool → Bool × List Bool
  | [], c, _, _ => (c, [])
  | _ :: L, c, u, v =>
    ((bitRun φ L (φ (c, u.headD false, v.headD false)).1 u.tail v.tail).1,
      (φ (c, u.headD false, v.headD false)).2 :: (bitRun φ L (φ (c, u.headD false, v.headD false)).1 u.tail v.tail).2)

theorem length_bitRun (φ : Bool × Bool × Bool → Bool × Bool) (L : List Bool) (c : Bool) (u v : List Bool) :
    (bitRun φ L c u v).2.length = L.length := by
  induction L generalizing c u v with
  | nil => rfl
  | cons e L ih => simp [bitRun, ih]

theorem foldl_bitStep (φ : Bool × Bool × Bool → Bool × Bool) (L : List Bool) (c : Bool) (u v out : List Bool) :
    (L.foldl (fun s _ => bitStep φ s) (c, u, v, out)).1 = (bitRun φ L c u v).1 ∧
      (L.foldl (fun s _ => bitStep φ s) (c, u, v, out)).2.2.2 = (bitRun φ L c u v).2.reverse ++ out := by
  induction L generalizing c u v out with
  | nil => simp [bitRun]
  | cons e L ih =>
    obtain ⟨h1, h2⟩ := ih (φ (c, u.headD false, v.headD false)).1 u.tail v.tail
      ((φ (c, u.headD false, v.headD false)).2 :: out)
    refine ⟨h1, ?_⟩
    refine h2.trans ?_
    simp [bitRun]

theorem bitRun' {φ : Bool × Bool × Bool → Bool × Bool} (hφ : PolyT φ) {L u v : α → List Bool} {c : α → Bool}
    (hL : PolyT L) (hc : PolyT c) (hu : PolyT u) (hv : PolyT v) :
    PolyT (fun x => bitRun φ (L x) (c x) (u x) (v x)) := by
  have h : PolyT (fun x => (L x).foldl (fun s _ => bitStep φ s) (c x, u x, v x, [])) := by
    refine foldl_add (g := fun _ s _ => bitStep φ s) hL (by exact prodMk hc (prodMk hu (prodMk hv (const [])))) (by unfold bitStep; exact (
          prodMk
              (fst
                (comp hφ
                  (prodMk (fst (fst (snd id')))
                    (prodMk (headD (fst (snd (fst (snd id')))) (const false))
                      (headD (fst (snd (snd (fst (snd id'))))) (const false))))))
              (prodMk (tail (fst (snd (fst (snd id')))))
                (prodMk (tail (fst (snd (snd (fst (snd id'))))))
                  (cons'
                    (snd
                      (comp hφ
                        (prodMk (fst (fst (snd id')))
                          (prodMk (headD (fst (snd (fst (snd id')))) (const false))
                            (headD (fst (snd (snd (fst (snd id'))))) (const false))))))
                    (snd (snd (snd (fst (snd id'))))))))))
      ⟨fun _ => 3, PB.const 3, fun x s e _ => ?_⟩
    have hb : ∀ b : Bool, len b = 1 := fun _ => rfl
    obtain ⟨c, u, v, out⟩ := s
    simp only [bitStep, len_pair, len_bools, hb, List.length_tail, List.length_cons]
    omega
  have h2 : PolyT (fun x => (((L x).foldl (fun s _ => bitStep φ s) (c x, u x, v x, [])).1,
      ((L x).foldl (fun s _ => bitStep φ s) (c x, u x, v x, [])).2.2.2.reverse)) := by exact prodMk (fst h) (reverse (snd (snd (snd h))))
  refine h2.congr fun x => ?_
  obtain ⟨h1, h2⟩ := foldl_bitStep φ (L x) (c x) (u x) (v x) []
  rw [h1, h2]; simp

/-! ### Sum -/

/-- Full adder: (carry, x, y) ↦ (new carry, digit). -/
def addφ (p : Bool × Bool × Bool) : Bool × Bool :=
  ((p.1 && p.2.1) || (p.1 && p.2.2) || (p.2.1 && p.2.2), p.1 ^^ p.2.1 ^^ p.2.2)

theorem addφ_spec (c x y : Bool) :
    2 * (addφ (c, x, y)).1.toNat + (addφ (c, x, y)).2.toNat = c.toNat + x.toNat + y.toNat := by
  cases c <;> cases x <;> cases y <;> rfl

theorem bval_bitRun_add (L : List Bool) (c : Bool) (u v : List Bool) (h : bval u + bval v + c.toNat < 2 ^ L.length) :
    bval (bitRun addφ L c u v).2 = bval u + bval v + c.toNat := by
  induction L generalizing c u v with
  | nil =>
    simp only [List.length_nil, pow_zero] at h
    simp only [bitRun, bval_nil]; omega
  | cons e L ih =>
    have hu := bval_eq u
    have hv := bval_eq v
    have hs := addφ_spec c (u.headD false) (v.headD false)
    rw [List.length_cons, pow_succ] at h
    have := ih (addφ (c, u.headD false, v.headD false)).1 u.tail v.tail (by omega)
    simp only [bitRun, bval_cons]
    omega

theorem bval_addRun (a b : ℕ) :
    bval (bitRun addφ (false :: (Nat.bits a ++ Nat.bits b)) false (Nat.bits a) (Nat.bits b)).2 = a + b := by
  have ha := bval_lt (Nat.bits a)
  have hb := bval_lt (Nat.bits b)
  rw [bval_bitRun_add]
  · simp [bval_bits]
  · rw [List.length_cons, List.length_append, pow_succ, pow_add]
    have h1 : 1 ≤ 2 ^ (Nat.bits a).length := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (Nat.bits b).length := Nat.one_le_two_pow
    simp only [Bool.toNat_false, add_zero]
    nlinarith

theorem add_aux {f g : α → ℕ} (hf : PolyT f) (hg : PolyT g) : PolyT (fun x => f x + g x) := by
  have hφ : PolyT addφ := by unfold addφ; exact (
        prodMk
            (or' (or' (and' (fst id') (fst (snd id'))) (and' (fst id') (snd (snd id')))) (and' (fst (snd id')) (snd (snd id'))))
            (bne' (bne' (fst id') (fst (snd id'))) (snd (snd id'))))
  have h := bitRun' hφ (L := fun x => false :: (Nat.bits (f x) ++ Nat.bits (g x))) (c := fun _ => false)
    (u := fun x => Nat.bits (f x)) (v := fun x => Nat.bits (g x)) (by exact cons' (const false) (append (bits hf) (bits hg))) (by exact const false) (by exact bits hf) (by exact bits hg)
  exact (bval' (snd h)).congr fun x => bval_addRun (f x) (g x)

/-! ### Difference and comparison -/

/-- Full subtractor for x - y - borrow: (borrow, x, y) ↦ (new borrow, digit). -/
def subφ (p : Bool × Bool × Bool) : Bool × Bool :=
  ((!p.2.1 && (p.2.2 || p.1)) || (p.2.2 && p.1), p.1 ^^ p.2.1 ^^ p.2.2)

theorem subφ_spec (c x y : Bool) :
    (subφ (c, x, y)).2.toNat + y.toNat + c.toNat = x.toNat + 2 * (subφ (c, x, y)).1.toNat := by
  cases c <;> cases x <;> cases y <;> rfl

theorem bval_bitRun_sub (L : List Bool) (c : Bool) (u v : List Bool) (hu : bval u < 2 ^ L.length)
    (hv : bval v < 2 ^ L.length) :
    bval (bitRun subφ L c u v).2 + bval v + c.toNat = bval u + 2 ^ L.length * (bitRun subφ L c u v).1.toNat := by
  induction L generalizing c u v with
  | nil =>
    simp only [List.length_nil, pow_zero] at hu hv ⊢
    simp only [bitRun, bval_nil]; omega
  | cons e L ih =>
    have hu' := bval_eq u
    have hv' := bval_eq v
    have hs := subφ_spec c (u.headD false) (v.headD false)
    rw [List.length_cons, pow_succ] at hu hv
    have := ih (subφ (c, u.headD false, v.headD false)).1 u.tail v.tail (by omega) (by omega)
    simp only [bitRun, bval_cons, List.length_cons, pow_succ]
    rw [mul_right_comm]
    omega

/-- The walk that subtracts b from a. -/
def subRun (a b : ℕ) : Bool × List Bool :=
  bitRun subφ (Nat.bits a ++ Nat.bits b) false (Nat.bits a) (Nat.bits b)

theorem subRun_spec (a b : ℕ) :
    (subRun a b).1 = decide (a < b) ∧ ((subRun a b).1 = false → bval (subRun a b).2 = a - b) := by
  have hle : ∀ p q : ℕ, 2 ^ p ≤ 2 ^ (p + q) := fun p q => Nat.pow_le_pow_right (by norm_num) (by omega)
  have ha : bval (Nat.bits a) < 2 ^ (Nat.bits a ++ Nat.bits b).length := by
    rw [List.length_append]; exact lt_of_lt_of_le (bval_lt _) (hle _ _)
  have hb : bval (Nat.bits b) < 2 ^ (Nat.bits a ++ Nat.bits b).length := by
    rw [List.length_append, add_comm]; exact lt_of_lt_of_le (bval_lt _) (hle _ _)
  have h := bval_bitRun_sub _ false _ _ ha hb
  have hl := bval_lt (subRun a b).2
  rw [subRun, length_bitRun] at hl
  rw [bval_bits] at h ha hb
  rw [bval_bits] at h
  change bval (subRun a b).2 + b + _ = a + _ * (subRun a b).1.toNat at h
  change bval (subRun a b).2 < _ at hl
  cases hc : (subRun a b).1
  · rw [hc] at h
    simp only [Bool.toNat_false, add_zero, mul_zero] at h
    refine ⟨?_, fun _ => by omega⟩
    symm; rw [decide_eq_false_iff_not]; omega
  · rw [hc] at h
    simp only [Bool.toNat_false, Bool.toNat_true, add_zero, mul_one] at h
    refine ⟨?_, fun h => by cases h⟩
    symm; rw [decide_eq_true_iff]; omega

theorem subRun' {f g : α → ℕ} (hf : PolyT f) (hg : PolyT g) : PolyT (fun x => subRun (f x) (g x)) := by
  have hφ : PolyT subφ := by unfold subφ; exact (
        prodMk
            (or' (and' (not' (fst (snd id'))) (or' (snd (snd id')) (fst id'))) (and' (snd (snd id')) (fst id')))
            (bne' (bne' (fst id') (fst (snd id'))) (snd (snd id'))))
  exact bitRun' hφ (L := fun x => Nat.bits (f x) ++ Nat.bits (g x)) (c := fun _ => false)
    (u := fun x => Nat.bits (f x)) (v := fun x => Nat.bits (g x)) (by exact append (bits hf) (bits hg)) (by exact const false) (by exact bits hf) (by exact bits hg)

theorem sub_aux {f g : α → ℕ} (hf : PolyT f) (hg : PolyT g) : PolyT (fun x => f x - g x) := by
  have h := subRun' hf hg
  have h2 : PolyT (fun x => bif (subRun (f x) (g x)).1 then 0 else bval (subRun (f x) (g x)).2) := by exact cond' (fst h) (const 0) (bval' (snd h))
  refine h2.congr fun x => ?_
  obtain ⟨h1, h3⟩ := subRun_spec (f x) (g x)
  cases hc : (subRun (f x) (g x)).1
  · simpa using h3 hc
  · rw [hc] at h1
    have : f x < g x := by simpa using h1.symm
    simp only [cond_true]; omega

theorem pred {f : α → ℕ} (hf : PolyT f) :
    PolyT (fun x => f x - 1) := sub_aux hf (const 1)

theorem add {f g : α → ℕ} (hf : PolyT f) (hg : PolyT g) :
    PolyT (fun x => f x + g x) := add_aux hf hg

theorem sub {f g : α → ℕ} (hf : PolyT f) (hg : PolyT g) :
    PolyT (fun x => f x - g x) := sub_aux hf hg

theorem decide_le {f g : α → ℕ} (hf : PolyT f) (hg : PolyT g) :
    PolyT (fun x => decide (f x ≤ g x)) := by
  refine (not' (fst (subRun' hg hf))).congr fun x => ?_
  rw [(subRun_spec (g x) (f x)).1]
  by_cases h : f x ≤ g x
  · simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_le h]

theorem decide_lt {f g : α → ℕ} (hf : PolyT f) (hg : PolyT g) :
    PolyT (fun x => decide (f x < g x)) :=
  (fst (subRun' hf hg)).congr fun x => (subRun_spec (f x) (g x)).1

theorem min' {f g : α → ℕ} (hf : PolyT f) (hg : PolyT g) :
    PolyT (fun x => min (f x) (g x)) := by
  have h : PolyT (fun x => if f x ≤ g x then f x else g x) := by exact ite' (decide_le hf hg) hf hg
  exact h.congr fun x => (Nat.min_def ..).symm

theorem max' {f g : α → ℕ} (hf : PolyT f) (hg : PolyT g) :
    PolyT (fun x => max (f x) (g x)) := by
  have h : PolyT (fun x => if f x ≤ g x then g x else f x) := by exact ite' (decide_le hf hg) hg hf
  exact h.congr fun x => (Nat.max_def ..).symm

instance : EqT ℕ := ⟨by
  have h : PolyT (fun p : ℕ × ℕ => decide (Nat.bits p.1 = Nat.bits p.2)) := by exact decide_eq (bits (fst id')) (bits (snd id'))
  refine h.congr fun p => ?_
  refine decide_eq_decide.mpr ⟨fun e => ?_, fun e => by rw [e]⟩
  rw [← bval_bits p.1, e, bval_bits]⟩

end Groundwork.PolyT

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/




/-! Polynomial time for binary numbers: size, log2, single bits, and numbers computed from a list
(length, sum, counts, index
of an element). -/



namespace Groundwork.PolyT

variable {α β γ δ ε : Type} [Enc α] [Enc β] [Enc γ] [Enc δ] [Enc ε]

/-! Helpers: how the number of binary digits grows, and the folds that compute the functions below. -/

private theorem size_succ_le (c : ℕ) : Nat.size (c + 1) ≤ Nat.size c + 1 := by
  rw [Nat.size_le, pow_succ]
  have := Nat.lt_size_self c
  omega

private theorem size_add_le (c e : ℕ) : Nat.size (c + e) ≤ Nat.size c + Nat.size e + 1 := by
  rw [Nat.size_le]
  have h1 := Nat.lt_size_self c
  have h2 := Nat.lt_size_self e
  have h3 : 2 ^ Nat.size c ≤ 2 ^ (Nat.size c + Nat.size e) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ Nat.size e ≤ 2 ^ (Nat.size c + Nat.size e) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]
  omega

private theorem size_le_self (n : ℕ) : Nat.size n ≤ n := Nat.size_le.2 Nat.lt_two_pow_self

private theorem foldl_succ_eq {β : Type} (l : List β) (n : ℕ) : l.foldl (fun c _ => c + 1) n = n + l.length := by
  induction l generalizing n with
  | nil => rfl
  | cons e r ih => rw [List.foldl_cons, ih, List.length_cons]; omega

private theorem foldl_add_eq (l : List ℕ) (n : ℕ) : l.foldl (fun c e => c + e) n = n + l.sum := by
  induction l generalizing n with
  | nil => rfl
  | cons e r ih => rw [List.foldl_cons, ih, List.sum_cons]; omega

private theorem foldr_idxOf_eq {β : Type} [DecidableEq β] [BEq β] [LawfulBEq β] (a : β) (w : List β) :
    w.foldr (fun e c => if e = a then 0 else c + 1) 0 = w.idxOf a := by
  induction w with
  | nil => rfl
  | cons e r ih => simp [List.idxOf_cons, ih]

private theorem foldl_testBit_eq (i : ℕ) (w : List Bool) (c : ℕ) (r : Bool) :
    (w.foldl (fun (s : ℕ × Bool) e => (s.1 + 1, if s.1 = i then e else s.2)) (c, r)).2
      = if i < c then r else w.getD (i - c) r := by
  induction w generalizing c r with
  | nil => simp
  | cons e w ih =>
    rw [List.foldl_cons, ih]
    rcases lt_trichotomy i c with h | h | h
    · have h1 : i < c + 1 := by omega
      have h2 : c ≠ i := by omega
      simp [h, h1, h2]
    · subst h
      simp
    · have h1 : ¬ i < c + 1 := by omega
      have h2 : c ≠ i := by omega
      have h3 : ¬ i < c := by omega
      obtain ⟨d, rfl⟩ : ∃ d, i = c + 1 + d := ⟨i - (c + 1), by omega⟩
      have h4 : c + 1 + d - c = d + 1 := by omega
      simp [h1, h2, h3, h4]

private theorem log2_eq_size_sub (n : ℕ) : Nat.log2 n = Nat.size n - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · have hs : 0 < Nat.size n := Nat.size_pos.2 h
    rw [Nat.log2_eq_iff (by omega)]
    refine ⟨Nat.lt_size.1 (by omega), ?_⟩
    have := Nat.lt_size_self n
    rwa [Nat.sub_add_cancel hs]

/-- The length of a list, in binary: a fold that adds 1 for every element. -/
theorem length {l : α → List β} (hl : PolyT l) :
    PolyT (fun x => (l x).length) := by
  have h : PolyT (fun x => (l x).foldl (fun c _ => c + 1) 0) := by
    refine foldl_add (g := fun _ c _ => c + 1) hl (by exact const 0) (by exact add (fst (snd id')) (const 1)) ⟨fun _ => 3, PB.const 3, ?_⟩
    intro x c e _
    show len (c + 1) ≤ len c + 3
    have := size_succ_le c
    rw [len_nat, len_nat]
    omega
  exact h.congr fun x => by rw [foldl_succ_eq, Nat.zero_add]

/-- The number of binary digits of a number: the length of its list of digits. -/
theorem size' {f : α → ℕ} (hf : PolyT f) :
    PolyT (fun x => Nat.size (f x)) :=
  (length (bits hf)).congr fun x => Nat.size_eq_bits_len (f x)

/-- The binary logarithm, rounded down: the number of binary digits minus 1. -/
theorem log2' {f : α → ℕ} (hf : PolyT f) :
    PolyT (fun x => Nat.log2 (f x)) :=
  (pred (size' hf)).congr fun x => (log2_eq_size_sub (f x)).symm

/-- Bit number `g x` of `f x`: a fold over the binary digits that carries the position and the bit
found so far. -/
theorem testBit {f g : α → ℕ} (hf : PolyT f) (hg : PolyT g) :
    PolyT (fun x => (f x).testBit (g x)) := by
  have h : PolyT (fun x => (Nat.bits (f x)).foldl
      (fun (s : ℕ × Bool) e => (s.1 + 1, if s.1 = g x then e else s.2)) (0, false)) := by
    refine foldl_add (g := fun x (s : ℕ × Bool) e => (s.1 + 1, if s.1 = g x then e else s.2)) (bits hf) (by exact const (0, false))
      (by exact (
            prodMk (add (fst (fst (snd id'))) (const 1))
                (ite' (decide_eq (fst (fst (snd id'))) (comp hg (fst id'))) (snd (snd id')) (snd (fst (snd id')))))) ⟨fun _ => 3, PB.const 3, ?_⟩
    rintro x ⟨c, r⟩ e _
    show len (c + 1, if c = g x then e else r) ≤ len (c, r) + 3
    have := size_succ_le c
    have hb : ∀ b : Bool, len b = 1 := fun _ => rfl
    rw [len_pair, len_pair, len_nat, len_nat, hb, hb]
    omega
  refine (snd h).congr fun x => ?_
  rw [foldl_testBit_eq, Nat.testBit_eq_inth]
  simp [List.getI_eq_getElem?_getD]

/-- The sum of a list of numbers: a fold that adds the elements. -/
theorem sum {l : α → List ℕ} (hl : PolyT l) :
    PolyT (fun x => (l x).sum) := by
  obtain ⟨_, t, ht, -, -, hlen⟩ := hl.elim
  have h : PolyT (fun x => (l x).foldl (fun c e => c + e) 0) := by
    refine foldl_add (g := fun _ c e => c + e) hl (by exact const 0) (by exact add (fst (snd id')) (snd (snd id')))
      ⟨fun n => t n + 1, ht.add (PB.const 1), ?_⟩
    intro x c e he
    show len (c + e) ≤ len c + (t (len x) + 1)
    have h1 := len_le_of_mem he
    have h2 := hlen x
    have h3 := size_add_le c e
    rw [len_nat] at h1
    rw [len_nat, len_nat]
    omega
  exact h.congr fun x => by rw [foldl_add_eq, Nat.zero_add]

/-- The number of elements that pass a test: the length of the filtered list. -/
theorem countP {f : α → β → Bool} {l : α → List β} (hf : PolyT fun p : α × β => f p.1 p.2) (hl : PolyT l) :
    PolyT (fun x => (l x).countP (f x)) :=
  (length (filter hf hl)).congr fun _ => List.countP_eq_length_filter.symm

/-- The number of occurrences of an element: `countP` with the test of equality (`BEq` as for
`PolyT.beq'`). -/
theorem count [DecidableEq β] [EqT β] [BEq β] [LawfulBEq β] {l : α → List β} {b : α → β} (hb : PolyT b)
    (hl : PolyT l) : PolyT (fun x => (l x).count (b x)) :=
  (countP (f := fun x e => decide (e = b x)) (by exact decide_eq (snd id') (comp hb (fst id'))) hl).congr fun x => by
    rw [List.count]
    exact congrArg (fun p => List.countP p (l x)) (funext fun e => (beq_eq_decide e (b x)).symm)

/-- The index of the first occurrence of an element (the length of the list if there is none): a
fold from the right (`BEq` as
for `PolyT.beq'`). -/
theorem idxOf [DecidableEq β] [EqT β] [BEq β] [LawfulBEq β] {l : α → List β} {b : α → β} (hb : PolyT b)
    (hl : PolyT l) : PolyT (fun x => (l x).idxOf (b x)) := by
  obtain ⟨_, t, ht, -, -, hlen⟩ := hl.elim
  have h : PolyT (fun x => (l x).foldr (fun e c => if e = b x then 0 else c + 1) 0) := by
    refine foldr (g := fun x e c => if e = b x then 0 else c + 1) hl (by exact const 0) (by exact ite' (decide_eq (fst (snd id')) (comp hb (fst id'))) (const 0) (add (snd (snd id')) (const 1)))
      ⟨fun n => 3 * t n + 2, ((PB.const 3).mul ht).add (PB.const 2), ?_⟩
    intro x k
    show len (((l x).drop k).foldr (fun e c => if e = b x then 0 else c + 1) 0) ≤ 3 * t (len x) + 2
    rw [foldr_idxOf_eq, len_nat]
    have h1 : ((l x).drop k).idxOf (b x) ≤ ((l x).drop k).length := List.idxOf_le_length
    have h2 : ((l x).drop k).length ≤ (l x).length := by rw [List.length_drop]; omega
    have h3 := size_le_self (((l x).drop k).idxOf (b x))
    have h4 := length_le_len (l x)
    have h5 := hlen x
    omega
  exact h.congr fun x => foldr_idxOf_eq (b x) (l x)

end Groundwork.PolyT

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/





/-! Polynomial time for lists indexed by numbers: drop, take and lookup at a binary position; range
with a unary
length; words of binary digits and chunks. -/



namespace Groundwork.PolyT

variable {α β γ δ ε : Type} [Enc α] [Enc β] [Enc γ] [Enc δ] [Enc ε]

/-- The loop behind drop: a counter that goes down and a list that loses its head as long as the
counter is positive. -/
private theorem foldl_drop {ε β : Type} (m : List ε) (n : ℕ) (l : List β) :
    m.foldl (fun (s : ℕ × List β) (_ : ε) => (s.1 - 1, if s.1 = 0 then s.2 else s.2.tail)) (n, l)
      = (n - m.length, l.drop (min n m.length)) := by
  induction m generalizing n l with
  | nil => simp
  | cons e m ih =>
    rw [List.foldl_cons, ih]
    cases n with
    | zero => simp
    | succ n => simp

private theorem drop_min_length {β : Type} (n : ℕ) (l : List β) : l.drop (min n l.length) = l.drop n := by
  rcases Nat.le_total n l.length with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, List.drop_length, List.drop_eq_nil_of_le h]

theorem drop {n : α → ℕ} {l : α → List β} (hn : PolyT n) (hl : PolyT l) :
    PolyT (fun x => (l x).drop (n x)) := by
  have h : PolyT fun x => (l x).foldl
      (fun (s : ℕ × List β) (_ : β) => (s.1 - 1, if s.1 = 0 then s.2 else s.2.tail)) (n x, l x) := by
    refine foldl_add (g := fun _ (s : ℕ × List β) (_ : β) => (s.1 - 1, if s.1 = 0 then s.2 else s.2.tail))
      hl (by exact prodMk hn hl) (by exact (
            prodMk (sub (fst (fst (snd id'))) (const 1))
                (ite' (decide_eq (fst (fst (snd id'))) (const 0)) (snd (fst (snd id'))) (tail (snd (fst (snd id'))))))) ⟨fun _ => 0, PB.const 0, ?_⟩
    rintro x ⟨k, r⟩ e -
    have h1 : len (k - 1) ≤ len k := len_nat_mono (Nat.sub_le k 1)
    have h2 : len (if k = 0 then r else r.tail) ≤ len r := by
      split_ifs
      · exact le_rfl
      · rw [← List.drop_one]; exact len_drop_le r 1
    simp only [len_pair]
    omega
  exact h.snd.congr fun x => by rw [foldl_drop, drop_min_length]

theorem take {n : α → ℕ} {l : α → List β} (hn : PolyT n) (hl : PolyT l) :
    PolyT (fun x => (l x).take (n x)) := by
  have h : PolyT fun x => ((l x).reverse.drop ((l x).length - n x)).reverse := by exact reverse (drop (sub (length hl) hn) (reverse hl))
  exact h.congr fun x => by
    have := List.take_reverse (xs := (l x).reverse) (i := n x)
    simpa using this.symm

theorem getElem? {n : α → ℕ} {l : α → List β} (hl : PolyT l) (hn : PolyT n) :
    PolyT (fun x => (l x)[n x]?) := by
  have h : PolyT fun x => ((l x).drop (n x)).head? := by exact head? (drop hn hl)
  exact h.congr fun x => List.head?_drop

theorem getD {n : α → ℕ} {l : α → List β} {d : α → β} (hl : PolyT l) (hn : PolyT n) (hd : PolyT d) :
    PolyT (fun x => (l x).getD (n x) (d x)) := by
  have h : PolyT fun x => ((l x)[n x]?).getD (d x) := by exact optionGetD (getElem? hl hn) hd
  exact h.congr fun x => List.getD_eq_getElem?_getD.symm

/-- The loop behind range: append the length. -/
private theorem foldl_range {ε : Type} (m : List ε) (j : ℕ) :
    m.foldl (fun (a : List ℕ) (_ : ε) => a ++ [a.length]) (List.range j) = List.range (j + m.length) := by
  induction m generalizing j with
  | nil => simp
  | cons e m ih =>
    rw [List.foldl_cons, List.length_range, ← List.range_succ, ih, List.length_cons]
    congr 1; omega

private theorem len_range_le {m M : ℕ} (h : m ≤ M) : len (List.range m) ≤ m * (3 * M + 4) + 2 := by
  induction m with
  | zero => simp [len_nil]
  | succ m ih =>
    have h1 := ih (by omega)
    have h2 := len_append (List.range m) [m]
    have h3 : len [m] = len m + 4 := by rw [len_cons, len_nil]
    have h4 : Nat.size m ≤ m := Nat.size_le.2 Nat.lt_two_pow_self
    rw [List.range_succ, Nat.succ_mul]
    rw [h3, len_nat] at h2
    omega

/-- The length must be given in unary, since the result is that long. -/
theorem range {n : α → ℕ} (hn : Unary n) :
    PolyT (fun x => List.range (n x)) := by
  have hn' : PolyT fun x => List.replicate (n x) () := hn
  obtain ⟨-, t, ht, -, -, hlen⟩ := hn'.elim
  have h : PolyT fun x => (List.replicate (n x) ()).foldl
      (fun (a : List ℕ) (_ : Unit) => a ++ [a.length]) (List.range 0) := by
    refine foldl (g := fun _ (a : List ℕ) (_ : Unit) => a ++ [a.length]) hn' (by exact const (List.range 0)) (by exact append (fst (snd id')) (cons' (length (fst (snd id'))) (const [])))
      ⟨fun N => t N * (3 * t N + 4) + 2, (ht.mul (((PB.const 3).mul ht).add (PB.const 4))).add (PB.const 2), ?_⟩
    intro x k
    rw [foldl_range]
    have h1 : 0 + ((List.replicate (n x) ()).take k).length ≤ t (len x) := by
      have := length_le_len (List.replicate (n x) ())
      have := hlen x
      have := List.length_take_le' k (List.replicate (n x) ())
      omega
    exact (len_range_le h1).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ h1) 2)
  exact h.congr fun x => by rw [foldl_range]; simp

end Groundwork.PolyT

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/




/-! Polynomial time for binary numbers: product, quotient, remainder, powers. Product, quotient and
remainder are each one fold
over the binary digits, and a power with a unary exponent is one fold over a list of that length. In
every round the
intermediate values grow by at most a polynomial in the length of the input. -/



namespace Groundwork.PolyT

variable {α β γ δ ε : Type} [Enc α] [Enc β] [Enc γ] [Enc δ] [Enc ε]

/-! ### Lengths of sums, doubles and products -/

/-- The word of c + c + z is longer than those of c and z together by at most 4. -/
theorem len_dbl_add_le (c z : ℕ) : len (c + c + z) ≤ len c + len z + 4 := by
  have h : Nat.size (c + c + z) ≤ Nat.size c + Nat.size z + 2 := by
    rw [Nat.size_le]
    have hc := Nat.lt_size_self c
    have hz := Nat.lt_size_self z
    have h1 : 2 ^ Nat.size c ≤ 2 ^ (Nat.size c + Nat.size z) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ Nat.size z ≤ 2 ^ (Nat.size c + Nat.size z) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (Nat.size c + Nat.size z + 2) = 4 * 2 ^ (Nat.size c + Nat.size z) := by ring
    omega
  simp only [len_nat]
  omega

/-- A number that is at most 2c + 1 has at most one binary digit more than c. -/
theorem len_le_of_le_dbl {a c : ℕ} (h : a ≤ c + c + 1) : len a ≤ len c + 3 := by
  have h' : Nat.size a ≤ Nat.size c + 1 := by
    rw [Nat.size_le]
    have hc := Nat.lt_size_self c
    have h3 : 2 ^ (Nat.size c + 1) = 2 * 2 ^ Nat.size c := by ring
    omega
  simp only [len_nat]
  omega

/-- The word of a product is at most as long as the words of the factors together. -/
theorem len_mul_le (a b : ℕ) : len (a * b) ≤ len a + len b := by
  have h : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
    rw [Nat.size_le, pow_add]
    exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)
  simp only [len_nat]
  omega

/-! ### Product -/

/-- The product, read off the binary digits of the second factor from the top: double, and add m if
the digit is 1. -/
theorem foldr_bits_mul (m n : ℕ) :
    (Nat.bits n).foldr (fun b acc => acc + acc + bif b then m else 0) 0 = m * n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h, List.foldr_cons, ih]
    cases b <;> simp [Nat.bit] <;> ring

/-- The product of two numbers in binary is polynomial-time. -/
theorem mul {f g : α → ℕ} (hf : PolyT f) (hg : PolyT g) :
    PolyT (fun x => f x * g x) := by
  obtain ⟨_, t, ht, _, _, hlen⟩ := hf.elim
  have h : PolyT (fun x => (Nat.bits (g x)).reverse.foldl (fun acc b => acc + acc + bif b then f x else 0) 0) := by
    refine foldl_add (l := fun x => (Nat.bits (g x)).reverse) (a := fun _ => 0)
      (g := fun x acc b => acc + acc + bif b then f x else 0) (by exact reverse (bits hg)) (by exact const 0) (by exact add (add (fst (snd id')) (fst (snd id'))) (cond' (snd (snd id')) (comp hf (fst id')) (const 0)))
      ⟨fun n => t n + 4, ht.add (PB.const 4), fun x c e _ => ?_⟩
    have h1 := len_dbl_add_le c (bif e then f x else 0)
    have h2 : len (bif e then f x else 0) ≤ len (f x) := len_nat_mono (by cases e <;> simp)
    have h3 := hlen x
    show len (c + c + bif e then f x else 0) ≤ len c + (t (len x) + 4)
    omega
  exact h.congr fun x => by rw [List.foldl_reverse]; exact foldr_bits_mul _ _

end Groundwork.PolyT

namespace RoutingWiring
open RoutingTransducer Turing RoutingPairing
open Computability.Γ'

abbrev Poly (ea : X → List A) (eb : Y → List A) (f : X → Y) :=
  Nonempty (TM2ComputableInPolyTime ea eb f)

def copySpec (emit : A → List A) : Spec A A Unit :=
  ⟨(),fun _ a => ((),emit a),fun _ => []⟩

theorem copy_walk (emit : A → List A) (s : List A) :
    walk (copySpec emit) () s = ((),s.flatMap emit) := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [walk,copySpec] at ih ⊢; rw [ih]

theorem identity (ea : X → List A) : Poly ea ea id :=
  ⟨computable (copySpec (fun a => [a])) false (by intro x; change (walk (copySpec (fun a => [a])) () (ea x)).2++[] = ea x; rw [copy_walk]; simp)⟩

inductive Part | tag | payload | rest deriving DecidableEq
instance : Fintype Part := ⟨{.tag,.payload,.rest}, by intro x; cases x <;> simp⟩
def stream (l r : Bool) (mid : List A) : Spec A A Part where
  initial := .tag
  read
    | .tag, .bra => (.rest,mid)
    | .tag, _ => (.payload,[])
    | .payload, a => (.tag,if l then [a] else [])
    | .rest, a => (.rest,if r then [a] else [])
  tail _ := []

theorem stream_rest (l r : Bool) (mid s : List A) :
    walk (stream l r mid) .rest s = (.rest,if r then s else []) := by
  induction s with
  | nil => cases r <;> rfl
  | cons a s ih => cases r <;> simp_all [walk,stream]

theorem stream_pair (l r : Bool) (mid a b : List A) :
    walk (stream l r mid) .tag (delimit a++b) =
      (.rest,(if l then a else [])++mid++(if r then b else [])) := by
  induction a with
  | nil =>
    change ((walk (stream l r mid) .rest b).1,mid++(walk (stream l r mid) .rest b).2) = _
    rw [stream_rest]; cases l <;> rfl
  | cons a xs ih =>
    change ((walk (stream l r mid) .tag (delimit xs++b)).1,
      []++((if l then [a] else [])++(walk (stream l r mid) .tag (delimit xs++b)).2)) = _
    rw [ih]; cases l <;> rfl

theorem stream_run (l r : Bool) (mid a b : List A) :
    run (stream l r mid) (delimit a++b) = (if l then a else [])++mid++(if r then b else []) := by
  change (walk (stream l r mid) .tag _).2++[] = _
  rw [stream_pair,List.append_nil]

theorem projectFirst (ea : X → List A) (eb : Y → List A) :
    Poly (pair ea eb) ea Prod.fst :=
  ⟨computable (stream true false []) false (by rintro ⟨x,y⟩; simp [pair,stream_run])⟩
theorem projectSecond (ea : X → List A) (eb : Y → List A) :
    Poly (pair ea eb) eb Prod.snd :=
  ⟨computable (stream false true []) false (by rintro ⟨x,y⟩; simp [pair,stream_run])⟩
theorem rawPair (ea : X → List A) (eb : Y → List A) :
    Poly (pair ea eb) (fun p => ea p.1 ++ bra :: eb p.2) id :=
  ⟨computable (stream true true [bra]) false (by rintro ⟨x,y⟩; simp [pair,stream_run])⟩

inductive Drop | tag | test | tagVal | val | copy deriving DecidableEq
instance : Fintype Drop := ⟨{.tag,.test,.tagVal,.val,.copy}, by intro x; cases x <;> simp⟩
def dropOuter : Spec A A Drop where
  initial := .tag
  read
    | .tag, _ => (.test,[])
    | .test, .bra => (.copy,[])
    | .test, _ => (.tagVal,[])
    | .tagVal, _ => (.val,[])
    | .val, _ => (.tag,[])
    | .copy, a => (.copy,[a])
  tail _ := []

theorem drop_copy (s : List A) : walk dropOuter .copy s = (.copy,s) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change ((walk dropOuter .copy s).1,[a]++(walk dropOuter .copy s).2)=_
    rw [ih]; rfl

theorem drop_walk (a b c : List A) :
    walk dropOuter .tag (delimit (delimit a++b)++c) = (.copy,delimit b++c) := by
  induction a with
  | nil =>
    change ((walk dropOuter .copy (delimit b++c)).1, (walk dropOuter .copy (delimit b++c)).2) = _
    exact drop_copy _
  | cons a as ih => exact ih

theorem repack (ea : X → List A) (eb : Y → List A) (ec : Z → List A) :
    Poly (pair (pair ea eb) ec) (pair eb ec) (fun p => (p.1.2,p.2)) :=
  ⟨computable dropOuter false (by
    rintro ⟨⟨x,y⟩,z⟩
    change (walk dropOuter .tag (delimit (delimit (ea x)++ eb y)++ ec z)).2++[] = _
    rw [drop_walk,List.append_nil]; rfl)⟩
end RoutingWiring

namespace RoutingWiring
open RoutingTransducer RoutingPairing Turing
open Computability.Γ'



theorem compose {ea : X → List α} {eb : Y → List β} {ec : Z → List γ}
    {f : X → Y} {g : Y → Z} (hf : Nonempty (TM2ComputableInPolyTime ea eb f))
    (hg : Nonempty (TM2ComputableInPolyTime eb ec g)) :
    Nonempty (TM2ComputableInPolyTime ea ec (fun x => g (f x))) := by
  obtain ⟨a⟩ := hf; obtain ⟨b⟩ := hg
  exact PvsNP.tm2ComputableInPolyTime_comp a b

theorem withOutput {ea : X → List A} {eb : Y → List A} {ec : Z → List A}
    {f : X → Y} {h : X×Y → Z} (hf : Poly ea eb f) (hh : Poly (pair ea eb) ec h) :
    Poly ea ec (fun x => h (x,f x)) := by
  obtain ⟨a⟩ := hf; obtain ⟨b⟩ := hh
  exact ⟨combComputable a b⟩

theorem pairFns {ea : X → List A} {eb : Y → List A} {ec : Z → List A}
    {f : X → Y} {g : X → Z} (hf : Poly ea eb f) (hg : Poly ea ec g) :
    Poly ea (pair eb ec) (fun x => (f x,g x)) :=
  withOutput hf (withOutput (compose (projectFirst ea eb) hg) (repack ea eb ec))


end RoutingWiring

namespace ForestFragment
open Groundwork Groundwork.TM Turing

def physical (P : Fr) : FinTM2 where
  K := Stk
  k₀ := .main
  k₁ := .main
  Γ := fun _ => Sym
  Λ := P.Λ
  ΛFin := P.fin
  main := P.entry
  σ := Option Sym
  initialState := none
  m := P.m

theorem initial (P : Fr) (s : List Sym) :
    initList (physical P) s = ⟨some P.entry,none,st s [] [] []⟩ := by
  unfold initList; congr 1; funext i; cases i <;> rfl
theorem finalCfg (P : Fr) (s : List Sym) :
    haltList (physical P) s = ⟨none,none,st s [] [] []⟩ := by
  unfold haltList; congr 1; funext i; cases i <;> rfl

theorem poly_host {α β : Type} [Enc α] [Enc β] {f : α → β} (hf : PolyT f) :
    Nonempty (TM2ComputableInPolyTime wd wd f) := by
  obtain ⟨P,c,run,_⟩ := hf
  refine ⟨{ tm := physical P
            inputAlphabet := Equiv.refl Sym
            outputAlphabet := Equiv.refl Sym
            time := Polynomial.C c*(Polynomial.X+1)^c
            outputsFun := ?_ }⟩
  intro x
  apply Classical.choice
  obtain ⟨k,cost,ok⟩ := run x [] [] [] []
  refine ⟨{steps:=k,evals_in_steps:=?_,steps_le_m:=?_}⟩
  · have h := Run.iterate ok
    simp only [List.append_nil] at h
    change (flip Option.bind (TM2.step P.m))^[k]
      (some (initList (physical P) (List.map id (wd x)))) =
      some (haltList (physical P) (List.map id (wd (f x))))
    have orig : (flip Option.bind (TM2.step P.m))^[k]
        (some (initList (physical P) (wd x))) = some (haltList (physical P) (wd (f x))) := by
      rw [initial,finalCfg]; exact h
    exact (congrArg₂ (fun u v : List Sym => (flip Option.bind (TM2.step P.m))^[k]
      (some (initList (physical P) u)) = some (haltList (physical P) v))
      (List.map_id (wd x)) (List.map_id (wd (f x)))).mpr orig
  · simpa [len] using cost
end ForestFragment


namespace ForestWire
open Groundwork Groundwork.TM RoutingTransducer RoutingPairing Turing
abbrev Tok := Option Bool
def tok : A → Tok
  | .bit b => some b
  | _ => none
def untok : Tok → A
  | some b => .bit b
  | none => .comma

def pre (a : A) : List Sym := .L :: wd (tok a)
def frame (a b : List A) : List Sym := a.flatMap pre ++ [.L,.R] ++ List.replicate b.length .R
theorem copies_tail (n : ℕ) (x : Sym) : List.replicate (n+1) x = List.replicate n x ++ [x] := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (x :: ·) ih
theorem frame_self (s : List A) : frame s s = wd (s.map tok) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change frame (a::s) (a::s) = .L :: (wd (tok a) ++ wd (s.map tok) ++ [.R])
    rw [← ih]
    simp [frame,pre,copies_tail,List.append_assoc]

inductive InPhase | tag | payload | rest deriving DecidableEq
instance : Fintype InPhase := ⟨{.tag,.payload,.rest},by intro q; cases q <;> simp⟩
def pack : Spec A Sym InPhase where
  initial := .tag
  read
    | .tag, .bra => (.rest,[.L,.R])
    | .tag, _ => (.payload,[])
    | .payload, a => (.tag,pre a)
    | .rest, _ => (.rest,[.R])
  tail _ := []
theorem pack_rest (b : List A) :
    walk pack .rest b = (.rest,List.replicate b.length .R) := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    change ((walk pack .rest b).1,[.R]++(walk pack .rest b).2)=_
    rw [ih]; rfl
theorem pack_pair (a b : List A) : walk pack .tag (delimit a ++ b) = (.rest,frame a b) := by
  induction a with
  | nil =>
    change ((walk pack .rest b).1,[.L,.R]++(walk pack .rest b).2)=_
    rw [pack_rest]; rfl
  | cons a as ih =>
    change ((walk pack .tag (delimit as++b)).1,[]++(pre a++(walk pack .tag (delimit as++b)).2))=_
    rw [ih]; simp [frame,List.append_assoc]
theorem packed (ea : X → List A) : Nonempty (TM2ComputableInPolyTime
    (pair ea ea) (fun p : X×X => frame (ea p.1) (ea p.2)) id) := by
  letI : Inhabited Sym := ⟨.L⟩
  refine ⟨computable pack false ?_⟩
  rintro ⟨x,y⟩
  change (walk pack .tag (delimit (ea x) ++ ea y)).2++[]=_
  rw [pack_pair,List.append_nil]; rfl

inductive OutPhase | tag | head | item | skip1 | skip2 | skip3 | done deriving DecidableEq
instance : Fintype OutPhase := ⟨{.tag,.head,.item,.skip1,.skip2,.skip3,.done},by intro q; cases q <;> simp⟩
def unpack : Spec Sym A OutPhase where
  initial := .tag
  read
    | .tag, _ => (.head,[])
    | .head, .L => (.item,[])
    | .head, _ => (.done,[])
    | .item, .bit b => (.skip1,[.bit b])
    | .item, _ => (.tag,[.comma])
    | .skip1, _ => (.skip2,[])
    | .skip2, _ => (.skip3,[])
    | .skip3, _ => (.tag,[])
    | .done, _ => (.done,[])
  tail _ := []
theorem unpack_done (t : List Sym) : walk unpack .done t = (.done,[]) := by
  induction t with
  | nil => rfl
  | cons a t ih => exact ih
theorem unpack_list (s : List Tok) (tail : List Sym) :
    walk unpack .tag (wd s ++ tail) = (.done,s.map untok) := by
  induction s generalizing tail with
  | nil => exact unpack_done tail
  | cons a s ih =>
    change walk unpack .tag ((.L :: (wd a ++ wd s ++ [.R])) ++ tail) = _
    simp only [List.cons_append,List.append_assoc,List.singleton_append]
    cases a with
    | none =>
      change ((walk unpack .tag (wd s ++ .R::tail)).1,[.comma] ++ (walk unpack .tag (wd s ++ .R::tail)).2)=_
      rw [ih]; rfl
    | some b =>
      change ((walk unpack .tag (wd s ++ .R::tail)).1,[.bit b] ++ (walk unpack .tag (wd s ++ .R::tail)).2)=_
      rw [ih]; rfl
theorem unpacked : Nonempty (TM2ComputableInPolyTime (fun s : List Tok => wd s)
    (fun s => s.map untok) id) := by
  refine ⟨computable unpack false ?_⟩
  intro s
  have h := unpack_list s []
  simp only [List.append_nil] at h
  change (walk unpack .tag (wd s)).2 ++ [] = _
  rw [h,List.append_nil]; rfl
end ForestWire


namespace ForestWire
open Groundwork Groundwork.TM RoutingPairing RoutingWiring Turing

theorem output_congr {ea : X → List α} {eb : Y → List β} {ec : Z → List β} {f : X → Y} {g : X → Z}
    (hm : Nonempty (TM2ComputableInPolyTime ea eb f)) (eq : ∀ x, eb (f x)=ec (g x)) :
    Nonempty (TM2ComputableInPolyTime ea ec g) := by
  obtain ⟨m⟩ := hm
  exact ⟨⟨m.toTM2ComputableAux,m.time,fun x => eq x ▸ m.outputsFun x⟩⟩

theorem tokens_in (ea : X → List A) : Nonempty (TM2ComputableInPolyTime ea
    (fun l : List Tok => wd l) (fun x => (ea x).map tok)) :=
  output_congr (compose (pairFns (identity ea) (identity ea)) (packed ea)) (fun x => frame_self (ea x))

theorem via_tokens (ea : X → List A) (eb : Y → List A) (g : X → Y)
    (f : List Tok → List Tok) (hf : PolyT f)
    (eq : ∀ x, (f ((ea x).map tok)).map untok=eb (g x)) :
    Nonempty (TM2ComputableInPolyTime ea eb g) :=
  output_congr (compose (compose (tokens_in ea) (ForestFragment.poly_host hf)) unpacked) eq
end ForestWire

namespace OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.Selector

def arc (I : RoutingInput) (a b : ℕ) : Bool :=
  if ha : a < I.order then
    if hb : b < I.order then I.adjacency ⟨a, ha⟩ ⟨b, hb⟩ else false
  else false

theorem arc_iff (I : RoutingInput) (a b : ℕ) : arc I a b = true ↔
    ∃ u v : Fin I.order, u.val = a ∧ v.val = b ∧ I.graph.Adj u v := by
  constructor
  · intro h
    unfold arc at h
    split at h <;> try contradiction
    rename_i ha
    split at h <;> try contradiction
    rename_i hb
    exact ⟨⟨a,ha⟩, ⟨b,hb⟩, rfl, rfl, h⟩
  · rintro ⟨u,v,rfl,rfl,h⟩
    change I.adjacency u v = true at h
    simpa [arc, u.isLt, v.isLt] using h

def validPath (I : RoutingInput) (p : List ℕ) : Bool :=
  decide p.Nodup && (p.zip p.tail).all (fun e => arc I e.1 e.2) &&
    I.demands.any (fun d => decide (p.head? = some d.1.val ∧ p.getLast? = some d.2.val))

theorem validPath_iff (I : RoutingInput) (p : List ℕ) :
    validPath I p = true ↔ RoutesDemand I p := by
  simp only [validPath, RoutesDemand, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, arc_iff, and_assoc]
  constructor
  · rintro ⟨hn, he, hd⟩
    exact ⟨hn, fun a b h => he (a,b) h, hd⟩
  · rintro ⟨hn, he, hd⟩
    exact ⟨hn, fun ⟨a,b⟩ h => he a b h, hd⟩

def separate (p q : List ℕ) : Bool :=
  (p.zip p.tail).all (fun e => decide (e ∉ q.zip q.tail ∧ e.swap ∉ q.zip q.tail))

theorem separate_iff (p q : List ℕ) :
    separate p q = true ↔ Disjoint (pathEdges p) (pathEdges q) := by
  rw [Set.disjoint_left]
  simp only [separate, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h e hp hq
    change e ∈ p.zip p.tail ∨ e.swap ∈ p.zip p.tail at hp
    change e ∈ q.zip q.tail ∨ e.swap ∈ q.zip q.tail at hq
    rcases hp with h1 | h1
    · exact hq.elim (h e h1).1 (h e h1).2
    · exact hq.elim (by simpa using (h e.swap h1).2) (h e.swap h1).1
  · intro h e he
    exact ⟨fun hq => h (Or.inl he) (Or.inl hq), fun hq => h (Or.inl he) (Or.inr hq)⟩

def valid (I : RoutingInput) : List (List ℕ) → Bool
  | [] => true
  | p :: ps => validPath I p && ps.all (separate p) && valid I ps

theorem valid_iff (I : RoutingInput) (ps : List (List ℕ)) :
    valid I ps = true ↔ Feasible I ps := by
  induction ps with
  | nil => simp [valid, Feasible]
  | cons p ps ih =>
    simp only [valid, Bool.and_eq_true, validPath_iff, List.all_eq_true, separate_iff, ih,
      Feasible, List.forall_mem_cons, List.pairwise_cons]
    tauto

def clean (I : RoutingInput) (ps : List (List ℕ)) := if valid I ps then ps else []

theorem clean_spec (I : RoutingInput) (ps : List (List ℕ)) :
    Feasible I (clean I ps) ∧ (Feasible I ps → clean I ps = ps) := by
  by_cases h : valid I ps = true
  · simp [clean, h, (valid_iff I ps).mp h]
  · have h' := mt (valid_iff I ps).mpr h
    constructor
    · simp [clean, h, Feasible]
    · exact fun hf => (h' hf).elim

def pick (I : RoutingInput) (a b : List (List ℕ)) : List (List ℕ) :=
  let x := clean I a
  let y := clean I b
  if x.length ≤ y.length then y else x

theorem pick_spec (I : RoutingInput) (a b : List (List ℕ)) :
    Feasible I (pick I a b) ∧ (Feasible I a → a.length ≤ (pick I a b).length) ∧
    (Feasible I b → b.length ≤ (pick I a b).length) := by
  obtain ⟨hx,ha⟩ := clean_spec I a
  obtain ⟨hy,hb⟩ := clean_spec I b
  unfold pick
  dsimp only
  split
  · rename_i h
    exact ⟨hy, fun h' => ha h' ▸ h, fun h' => by rw [hb h']⟩
  · rename_i h
    exact ⟨hx, fun h' => by rw [ha h'], fun h' => hb h' ▸ (Nat.le_of_lt (Nat.lt_of_not_ge h))⟩

end OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.Selector



namespace OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.ForestPacking
open Selector
abbrev Path := List ℕ
abbrev Routes := List Path
abbrev Edge := ℕ × ℕ

theorem single_hit (paths : Routes) (e : Edge)
    (pair : paths.Pairwise (fun p q => Disjoint (pathEdges p) (pathEdges q)))
    (hit : ∀ p ∈ paths, e ∈ pathEdges p) : paths.length ≤ 1 := by
  cases paths with
  | nil => simp
  | cons p ps =>
    cases ps with
    | nil => simp
    | cons q qs =>
      have h := (List.pairwise_cons.mp pair).1 q (by simp)
      exact False.elim (Set.disjoint_left.mp h (hit p (by simp)) (hit q (by simp)))

theorem filtered_parts (p : Path → Bool) (l : Routes) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [List.filter_cons,h] <;> omega

theorem two_hits (paths : Routes) (e f : Edge)
    (pair : paths.Pairwise (fun p q => Disjoint (pathEdges p) (pathEdges q)))
    (hit : ∀ p ∈ paths, e ∈ pathEdges p ∨ f ∈ pathEdges p) : paths.length ≤ 2 := by
  classical
  let test := fun p => decide (e ∈ pathEdges p)
  have one := single_hit (paths.filter test) e (pair.filter _) (by simp [test])
  have other := single_hit (paths.filter (fun p => !test p)) f (pair.filter _) (by
    intro p hp
    have hh := List.mem_filter.mp hp
    exact (hit p hh.1).resolve_left (by simpa [test] using hh.2))
  have hh := filtered_parts (p:=test) (l:=paths)
  omega

def select : Routes → Routes
  | [] => []
  | p::ps => p :: select (ps.filter (separate p))
termination_by ps => ps.length
decreasing_by simpa using Nat.lt_succ_of_le (List.length_filter_le _ _)

def TwoEdges (p : Path) (xs : Routes) : Prop :=
  ∃ e f : Edge, ∀ q ∈ xs, ¬ Disjoint (pathEdges p) (pathEdges q) →
    e ∈ pathEdges q ∨ f ∈ pathEdges q

def Ordered : Routes → Prop
  | [] => True
  | p::ps => TwoEdges p (p::ps) ∧ Ordered ps

theorem twoEdges_mono {p : Path} {xs ys : Routes} (h : TwoEdges p xs)
    (hsub : ∀ q ∈ ys, q ∈ xs) : TwoEdges p ys := by
  obtain ⟨e,f,h⟩ := h
  exact ⟨e,f,fun q hq => h q (hsub q hq)⟩

theorem ordered_filter (t : Path → Bool) (xs : Routes) (h : Ordered xs) : Ordered (xs.filter t) := by
  induction xs with
  | nil => trivial
  | cons p xs ih =>
    obtain ⟨hp,hxs⟩ := h
    cases ht : t p with
    | false => simpa [ht] using ih hxs
    | true =>
      simp only [List.filter_cons,ht,↓reduceIte]
      refine ⟨twoEdges_mono hp ?_,ih hxs⟩
      intro q hq
      rcases List.mem_cons.mp hq with eq | hm
      · exact List.mem_cons.mpr (.inl eq)
      · exact List.mem_cons.mpr (.inr (List.mem_filter.mp hm).1)

theorem select_subset (xs : Routes) : ∀ p ∈ select xs, p ∈ xs := by
  match xs with
  | [] => simp [select]
  | p::ps =>
    rw [select]
    intro q hq
    rcases List.mem_cons.mp hq with eq | hq
    · exact List.mem_cons.mpr (.inl eq)
    · exact List.mem_cons.mpr (.inr (List.mem_filter.mp (select_subset _ q hq)).1)
termination_by xs.length
decreasing_by simpa using Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem select_feasible (I : RoutingInput) (xs : Routes) (legal : ∀ p ∈ xs, RoutesDemand I p) :
    Feasible I (select xs) := by
  refine ⟨fun p hp => legal p (select_subset xs p hp),?_⟩
  match xs with
  | [] => simp [select]
  | p::ps =>
    rw [select,List.pairwise_cons]
    constructor
    · intro q hq
      exact (separate_iff _ _).mp (List.mem_filter.mp (select_subset _ q hq)).2
    · exact (select_feasible I _ (fun q hq => legal q (List.mem_cons_of_mem p (List.mem_filter.mp hq).1))).2
termination_by xs.length
decreasing_by simpa using Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem select_bound (xs opt : Routes) (order : Ordered xs)
    (pair : opt.Pairwise (fun p q => Disjoint (pathEdges p) (pathEdges q)))
    (cover : ∀ q ∈ opt, q ∈ xs)
    (nonemptyEdge : ∀ q ∈ opt, (pathEdges q).Nonempty) :
    opt.length ≤ 2*(select xs).length := by
  match xs with
  | [] =>
    have hn : opt = [] := by cases opt with
      | nil => rfl
      | cons q qs => exact False.elim (List.not_mem_nil (cover q (by simp)))
    simp [hn]
  | p::ps =>
    obtain ⟨hp,hr⟩ := order
    obtain ⟨e,f,he⟩ := hp
    let good := separate p
    have hbad : (opt.filter (fun q => !good q)).length ≤ 2 := by
      apply two_hits _ e f (pair.filter _)
      intro q hq
      obtain ⟨hm,ht⟩ := List.mem_filter.mp hq
      exact he q (cover q hm) (by intro hd; have b := (separate_iff _ _).mpr hd; simp [good,b] at ht)
    have rest := select_bound (ps.filter good) (opt.filter good) (ordered_filter good ps hr)
      (pair.filter _) (by
        intro q hq
        obtain ⟨hm,ht⟩ := List.mem_filter.mp hq
        refine List.mem_filter.mpr ⟨?_,ht⟩
        rcases List.mem_cons.mp (cover q hm) with eq | h
        · subst q
          obtain ⟨a,ha⟩ := nonemptyEdge p hm
          exact False.elim (Set.disjoint_left.mp ((separate_iff p p).mp ht) ha ha)
        · exact h) (fun q hq => nonemptyEdge q (List.mem_filter.mp hq).1)
    have hh := filtered_parts (p:=good) (l:=opt)
    rw [select,List.length_cons]
    change opt.length ≤ 2*((select (ps.filter good)).length+1)
    rw [← hh]
    exact (Nat.add_le_add rest hbad).trans (by omega)
termination_by xs.length
decreasing_by simpa using Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem routed_has_edge {I : RoutingInput} {p : Path} (h : RoutesDemand I p) :
    (pathEdges p).Nonempty := by
  obtain ⟨_,_,d,hd,hs,ht⟩ := h
  cases p with
  | nil => simp at hs
  | cons a tail =>
    cases tail with
    | nil =>
      have eq : d.1 = d.2 := Fin.ext (by simpa using hs.symm.trans ht)
      exact False.elim (I.distinctTerminals d hd eq)
    | cons b bs =>
      exact ⟨(a,b),Or.inl (by simp)⟩

theorem greedy_approx (I : RoutingInput) (xs : Routes) (horder : Ordered xs)
    (legal : ∀ p ∈ xs, RoutesDemand I p) (all : ∀ p, RoutesDemand I p → p ∈ xs) :
    Feasible I (select xs) ∧ ∀ ps, Feasible I ps → ps.length ≤ 2*(select xs).length :=
  ⟨select_feasible I xs legal,fun ps h => select_bound xs ps horder h.2
    (fun q hq => all q (h.1 q hq)) (fun q hq => routed_has_edge (h.1 q hq))⟩

end OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.ForestPacking


namespace OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.ForestWidth
open SimpleGraph

def Coherent (T : SimpleGraph B) (bag : B → Finset V) : Prop :=
  ∀ (x : V) (i j : B) (p : T.Walk i j), p.IsPath → x ∈ bag i → x ∈ bag j →
    ∀ t ∈ p.support, x ∈ bag t

theorem coherence {T : SimpleGraph B} (tree : T.IsTree) (bag : B → Finset V)
    (con : ∀ x, (T.induce {i | x ∈ bag i}).Connected) : Coherent T bag := by
  intro x i j p hp hi hj t ht
  let S : Set B := {i | x ∈ bag i}
  let e : T.induce S ↪g T := Embedding.induce S
  obtain ⟨q,hq⟩ := (con x).exists_isPath (⟨i,hi⟩ : S) ⟨j,hj⟩
  have equal : p = q.map e.toHom := congrArg Subtype.val
    ((tree.isAcyclic.subsingleton_path i j).elim ⟨p,hp⟩ ⟨q.map e.toHom,hq.map e.injective⟩)
  have hm : t ∈ q.support.map e.toHom := by
    rw [← Walk.support_map]; exact equal ▸ ht
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hm
  exact v.property

theorem coherent_induce (T : SimpleGraph B) (bag : B → Finset V) (h : Coherent T bag) (S : Set B) :
    Coherent (T.induce S) (fun i => bag i.val) := by
  let e : T.induce S ↪g T := Embedding.induce S
  intro x i j p hp hi hj t ht
  apply h x i.val j.val (p.map e.toHom) (hp.map e.injective) hi hj t.val
  have hm : (e.toHom t) ∈ p.support.map e.toHom := List.mem_map.mpr ⟨t,ht,rfl⟩
  rw [← Walk.support_map] at hm
  exact hm

def Covers (G : SimpleGraph V) (S : Set V) (bag : B → Finset V) :=
  ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t
def TwoCore (G : SimpleGraph V) (S : Set V) :=
  ∀ u ∈ S, ∀ v : V, ∃ w ∈ S, G.Adj u w ∧ w ≠ v

theorem another_bag {G : SimpleGraph V} {S : Set V} (core : TwoCore G S) (bag : B → Finset V)
    (small : ∀ t, (bag t).card ≤ 2) (cov : Covers G S bag)
    {u v : V} (hu : u ∈ S) (uv : G.Adj u v) (z : B) (huz : u ∈ bag z) (hvz : v ∈ bag z) :
    ∃ t ≠ z, u ∈ bag t := by
  classical
  obtain ⟨w,hw,uw,wv⟩ := core u hu v
  obtain ⟨t,hut,hwt⟩ := cov u hu w hw uw
  refine ⟨t,?_,hut⟩
  rintro rfl
  have hsub : ({u,v,w} : Finset V) ⊆ bag t := by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro huz (And.intro hvz hwt)
  have h := (Finset.card_le_card hsub).trans (small t)
  simp [uv.ne,uw.ne,wv.symm] at h

theorem leaf_in_parent {T : SimpleGraph B} (tree : T.IsTree) (bag : B → Finset V)
    (coh : Coherent T bag) {z b : B} (unique : ∀ w, T.Adj z w → w=b)
    {x : V} (hz : x ∈ bag z) (other : ∃ t ≠ z, x ∈ bag t) : x ∈ bag b := by
  obtain ⟨t,ht,xt⟩ := other
  obtain ⟨p,hp⟩ := tree.connected.exists_isPath z t
  have hn := Walk.not_nil_of_ne (p:=p) ht.symm
  rw [← unique p.snd (p.adj_snd hn)]
  exact coh x z t p hp hz xt p.snd (List.mem_of_mem_tail (p.snd_mem_tail_support hn))

theorem no_core {V : Type} (G : SimpleGraph V) (S : Set V) (non : S.Nonempty) (core : TwoCore G S)
    {B : Type} [Fintype B] (T : SimpleGraph B) (tree : T.IsTree) (bag : B → Finset V)
    (small : ∀ t, (bag t).card ≤ 2) (cov : Covers G S bag) (coh : Coherent T bag) : False := by
  classical
  cases subsingleton_or_nontrivial B with
  | inl trivial =>
    obtain ⟨u,hu⟩ := non
    obtain ⟨v,hv,uv,_⟩ := core u hu u
    obtain ⟨t,hut,hvt⟩ := cov u hu v hv uv
    obtain ⟨t',hne,_⟩ := another_bag core bag small cov hu uv t hut hvt
    exact hne (trivial.elim t' t)
  | inr nt =>
    letI := nt
    obtain ⟨z,hz⟩ := tree.exists_vert_degree_one_of_nontrivial
    obtain ⟨b,zb,hb⟩ := degree_eq_one_iff_existsUnique_adj.mp hz
    let K : Set B := {z}ᶜ
    have hT : (T.induce K).IsTree :=
      ⟨tree.connected.induce_compl_singleton_of_degree_eq_one hz,tree.isAcyclic.induce K⟩
    have hcov : Covers G S (fun t : K => bag t.val) := by
      intro u hu v hv uv
      obtain ⟨t,hut,hvt⟩ := cov u hu v hv uv
      by_cases h : t=z
      · subst t
        refine ⟨⟨b,zb.ne.symm⟩,?_,?_⟩
        · exact leaf_in_parent tree bag coh hb hut (another_bag core bag small cov hu uv z hut hvt)
        · exact leaf_in_parent tree bag coh hb hvt (another_bag core bag small cov hv uv.symm z hvt hut)
      · exact ⟨⟨t,h⟩,hut,hvt⟩
    exact no_core G S non core (T.induce K) hT (fun t => bag t.val)
      (fun t => small t.val) hcov (coherent_induce _ _ coh K)
termination_by Fintype.card B
decreasing_by
  classical
  exact Fintype.card_subtype_lt (p:=fun i => i ∈ K) (x:=z) (by simp [K])

theorem forest_of_width_one (I : RoutingInput) (h : HasTreewidthAtMost I 1) : I.graph.IsAcyclic := by
  classical
  obtain ⟨m,T,bag,tree,small,_,edges,con⟩ := h
  intro v p cyc
  let S := p.toSubgraph.verts
  have core : TwoCore I.graph S := by
    intro u hu v
    have hcard := cyc.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp hu)
    obtain ⟨a,ha,b,hb,ab⟩ := (Set.one_lt_ncard (p.toSubgraph.neighborSet u).toFinite).mp (show 1 < _ by omega)
    change p.toSubgraph.Adj u a at ha
    change p.toSubgraph.Adj u b at hb
    by_cases av : a=v
    · exact ⟨b,p.toSubgraph.edge_vert hb.symm,p.toSubgraph.adj_sub hb,by simpa [← av] using ab.symm⟩
    · exact ⟨a,p.toSubgraph.edge_vert ha.symm,p.toSubgraph.adj_sub ha,av⟩
  exact no_core I.graph S ⟨v,p.mem_verts_toSubgraph.mpr p.start_mem_support⟩ core T tree bag
    small (fun u _ v _ uv => edges u v uv) (coherence tree bag con)

end OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.ForestWidth


namespace OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.ForestWidth
open SimpleGraph

def leafAt (I : RoutingInput) (rem : Finset (Fin I.order)) (v : Fin I.order) :=
  (rem.filter fun w => I.adjacency v w).card ≤ 1

instance (I : RoutingInput) (rem : Finset (Fin I.order)) (v : Fin I.order) :
    Decidable (leafAt I rem v) := by unfold leafAt; infer_instance

theorem frontier (I : RoutingInput) (h : HasTreewidthAtMost I 1)
    (s : Finset (Fin I.order)) (non : s.Nonempty) : ∃ v ∈ s, leafAt I s v := by
  classical
  by_contra! hn
  obtain ⟨m,T,bag,tree,small,_,edge,con⟩ := h
  apply no_core I.graph (↑s : Set (Fin I.order)) (show (↑s : Set (Fin I.order)).Nonempty from non) ?_ T tree bag small
    (fun u _ v _ huv => edge u v huv) (coherence tree bag con)
  intro u hu v
  have htwo : 1 < (s.filter fun w => I.adjacency u w).card := Nat.lt_of_not_ge (hn u hu)
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp htwo
  obtain ⟨ha,ua⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb,ub⟩ := Finset.mem_filter.mp hb
  by_cases av : a=v
  · exact ⟨b,hb,ub,by simpa [av] using ab.symm⟩
  · exact ⟨a,ha,ua,av⟩

def choose (I : RoutingInput) (s : Finset (Fin I.order)) (hs : s.Nonempty) : Fin I.order :=
  if h : (s.filter (leafAt I s)).Nonempty then (s.filter (leafAt I s)).min' h else s.min' hs

theorem chosen_mem (I : RoutingInput) (s : Finset (Fin I.order)) (hs : s.Nonempty) :
    choose I s hs ∈ s := by
  unfold choose; split
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).1
  · exact Finset.min'_mem _ _

theorem chosen_leaf (I : RoutingInput) (h : HasTreewidthAtMost I 1)
    (s : Finset (Fin I.order)) (hs : s.Nonempty) : leafAt I s (choose I s hs) := by
  obtain ⟨v,hv,hl⟩ := frontier I h s hs
  have non : (s.filter (leafAt I s)).Nonempty := ⟨v,Finset.mem_filter.mpr ⟨hv,hl⟩⟩
  simp only [choose,dif_pos non]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

def peel (I : RoutingInput) (s : Finset (Fin I.order)) : List (Fin I.order) :=
  if h : s.Nonempty then choose I s h :: peel I (s.erase (choose I s h)) else []
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem (chosen_mem I s h)

theorem peel_members (I : RoutingInput) (s : Finset (Fin I.order)) (w : Fin I.order) :
    w ∈ peel I s ↔ w ∈ s := by
  rw [peel]
  split
  · rename_i hs
    rw [List.mem_cons,peel_members,Finset.mem_erase]
    have hz := chosen_mem I s hs
    by_cases eq : w = choose I s hs <;> simp_all
  · rename_i hs
    simp_all
termination_by s.card
decreasing_by apply Finset.card_erase_lt_of_mem (chosen_mem I s _)

theorem peel_nodup (I : RoutingInput) (s : Finset (Fin I.order)) : (peel I s).Nodup := by
  rw [peel]; split
  · simp only [List.nodup_cons,peel_members,Finset.notMem_erase,not_false_eq_true,true_and]
    apply peel_nodup
  · simp
termination_by s.card
decreasing_by apply Finset.card_erase_lt_of_mem (chosen_mem I s _)

def HasOneLater (I : RoutingInput) : List (Fin I.order) → Prop
  | [] => True
  | v::vs => (∀ a ∈ vs, ∀ b ∈ vs, I.graph.Adj v a → I.graph.Adj v b → a=b) ∧ HasOneLater I vs

theorem peel_later (I : RoutingInput) (h : HasTreewidthAtMost I 1) (s : Finset (Fin I.order)) :
    HasOneLater I (peel I s) := by
  rw [peel]; split
  · rename_i hs
    refine ⟨?_,peel_later I h _⟩
    intro a ha b hb va vb
    have ha' := (Finset.mem_erase.mp ((peel_members I _ _).mp ha)).2
    have hb' := (Finset.mem_erase.mp ((peel_members I _ _).mp hb)).2
    exact Finset.card_le_one.mp (chosen_leaf I h s hs)
      a (Finset.mem_filter.mpr ⟨ha',va⟩) b (Finset.mem_filter.mpr ⟨hb',vb⟩)
  · trivial
termination_by s.card
decreasing_by apply Finset.card_erase_lt_of_mem (chosen_mem I s _)

end OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.ForestWidth


namespace OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.ForestWidth

theorem later_unique (I : RoutingInput) (vs : List (Fin I.order)) (h : HasOneLater I vs)
    {u a b : Fin I.order} (hu : u ∈ vs) (ha : a ∈ vs) (hb : b ∈ vs)
    (ua : I.graph.Adj u a) (ub : I.graph.Adj u b) (ra : vs.idxOf u < vs.idxOf a)
    (rb : vs.idxOf u < vs.idxOf b) : a=b := by
  induction vs with
  | nil => simp at hu
  | cons z zs ih =>
    have a_ne : z≠a := by rintro rfl; simp at ra
    have b_ne : z≠b := by rintro rfl; simp at rb
    have am : a∈zs := List.mem_cons.mp ha |>.resolve_left a_ne.symm
    have bm : b∈zs := List.mem_cons.mp hb |>.resolve_left b_ne.symm
    obtain ⟨hz,tail⟩ := h
    rcases List.mem_cons.mp hu with eq | um
    · subst u; exact hz a am b bm ua ub
    · by_cases zu : z=u
      · subst u; exact hz a am b bm ua ub
      · exact ih tail um am bm (by simpa [List.idxOf_cons,zu,a_ne] using ra) (by simpa [List.idxOf_cons,zu,b_ne] using rb)

def vertices (I : RoutingInput) := peel I Finset.univ
theorem listed (I : RoutingInput) (v : Fin I.order) : v ∈ vertices I :=
  (peel_members _ _ _).2 (Finset.mem_univ _)

def rank (I : RoutingInput) (v : ℕ) : ℕ :=
  if h : v<I.order then (vertices I).idxOf ⟨v,h⟩ else (vertices I).length+v

theorem rank_val (I : RoutingInput) (v : Fin I.order) : rank I v.val = (vertices I).idxOf v := by
  simp [rank,v.isLt]

theorem rank_inj (I : RoutingInput) : Function.Injective (rank I) := by
  intro u v eq
  by_cases hu : u<I.order <;> by_cases hv : v<I.order
  · exact congrArg Fin.val ((List.idxOf_inj (listed I ⟨u,hu⟩)).mp (by simpa [rank,hu,hv] using eq))
  · have hl := List.idxOf_lt_length_of_mem (listed I ⟨u,hu⟩)
    simp [rank,hu,hv] at eq; omega
  · have hl := List.idxOf_lt_length_of_mem (listed I ⟨v,hv⟩)
    simp [rank,hu,hv] at eq; omega
  · simpa [rank,hu,hv] using eq

def nextSet (I : RoutingInput) (v : Fin I.order) : Finset (Fin I.order) :=
  Finset.univ.filter (fun w => I.adjacency v w && decide (rank I v.val < rank I w.val))
def parent (I : RoutingInput) (n : ℕ) : ℕ :=
  if h : n<I.order then
    let s := nextSet I ⟨n,h⟩
    if non : s.Nonempty then (s.min' non).val else n
  else n

theorem parent_of_edge (I : RoutingInput) (h : HasTreewidthAtMost I 1) {v w : Fin I.order}
    (hw : I.graph.Adj v w) (lt : rank I v.val < rank I w.val) : parent I v.val = w.val := by
  have hw' : I.adjacency v w = true := hw
  have mem : w ∈ nextSet I v := by simp [nextSet,hw',lt]
  have non : (nextSet I v).Nonempty := ⟨w,mem⟩
  let b := (nextSet I v).min' non
  have hb : b ∈ nextSet I v := Finset.min'_mem _ _
  have hh := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hb).2
  have eq := later_unique I (vertices I) (peel_later I h Finset.univ)
    (listed I v) (listed I b) (listed I w) (show I.graph.Adj v b from hh.1) hw
    (by simpa [rank_val] using of_decide_eq_true hh.2) (by simpa [rank_val] using lt)
  simpa [parent,v.isLt,non,b] using congrArg Fin.val eq

end OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.ForestWidth


namespace OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.ForestPacking

theorem edge_step {u v a b : ℕ} (xs : List ℕ) :
    (u,v) ∈ pathEdges (a::b::xs) ↔
      (u=a ∧ v=b) ∨ (u=b ∧ v=a) ∨ (u,v) ∈ pathEdges (b::xs) := by
  simp only [pathEdges,Set.mem_setOf_eq,List.tail_cons,List.zip_cons_cons,List.mem_cons,
    Prod.swap_prod_mk,Prod.mk.injEq]
  tauto

theorem edge_vertices {p : Path} {u v : ℕ} (h : (u,v)∈pathEdges p) : u∈p ∧ v∈p := by
  rcases h with h | h
  · exact ⟨List.of_mem_zip h |>.1,List.mem_of_mem_tail (List.of_mem_zip h).2⟩
  · exact ⟨List.mem_of_mem_tail (List.of_mem_zip h).2,(List.of_mem_zip h).1⟩

theorem edge_symm {p : Path} {u v : ℕ} (h : (u,v)∈pathEdges p) : (v,u)∈pathEdges p :=
  h.elim Or.inr Or.inl

theorem edge_lift {p : Path} {u v a : ℕ} (h : (u,v)∈pathEdges p) : (u,v)∈pathEdges (a::p) := by
  cases p with
  | nil => simp [pathEdges] at h
  | cons b xs => exact (edge_step _).2 (.inr (.inr h))

theorem head_neighbor {p : Path} {a y : ℕ} (nd : (a::p).Nodup) (h : (y,a)∈pathEdges (a::p)) :
    y=p.headD a := by
  cases p with
  | nil => simp [pathEdges] at h
  | cons b bs =>
    obtain ⟨ha,_⟩ := List.nodup_cons.mp nd
    rcases (edge_step _).mp h with ⟨_,eq⟩ | ⟨eq,_⟩ | h
    · exfalso; exact ha (by simp [eq])
    · exact eq
    · exact False.elim (ha (edge_vertices h).2)

theorem two_neighbors (p : Path) (nd : p.Nodup) (x : ℕ) :
    ∃ a b, ∀ y, (y,x)∈pathEdges p → y=a ∨ y=b := by
  induction p with
  | nil => exact ⟨x,x,by simp [pathEdges]⟩
  | cons a ps ih =>
    by_cases ax : x=a
    · subst x; exact ⟨ps.headD a,a,fun y h => Or.inl (head_neighbor nd h)⟩
    cases ps with
    | nil => exact ⟨x,x,by simp [pathEdges]⟩
    | cons b bs =>
      obtain ⟨_,ht⟩ := List.nodup_cons.mp nd
      by_cases bx : x=b
      · subst x
        refine ⟨a,bs.headD b,fun y h => ?_⟩
        rcases (edge_step _).mp h with ⟨eq,_⟩ | ⟨_,eq⟩ | h
        · exact .inl eq
        · exact False.elim (ax eq)
        · exact .inr (head_neighbor ht h)
      · obtain ⟨l,r,hr⟩ := ih ht
        refine ⟨l,r,fun y h => ?_⟩
        rcases (edge_step _).mp h with ⟨_,eq⟩ | ⟨_,eq⟩ | h
        · exact (bx eq).elim
        · exact (ax eq).elim
        · exact hr y h

def score (r : ℕ → ℕ) : Path → ℕ
  | [] => 0
  | a::ps => max (r a) (score r ps)

theorem below_score (r : ℕ → ℕ) {p : Path} {x : ℕ} (mem : x∈p) : r x ≤ score r p := by
  induction p with
  | nil => simp at mem
  | cons a ps ih =>
    rcases List.mem_cons.mp mem with h | h
    · subst x; exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

def Forward (r P : ℕ → ℕ) (p : Path) :=
  ∀ u v, (u,v) ∈ pathEdges p → r u < r v → P u=v

def Climbs (r P : ℕ → ℕ) (p : Path) :=
  ∀ x ∈ p, r x < score r p → r x < r (P x) ∧ (x,P x)∈pathEdges p

theorem climbs_of_forward (r P : ℕ → ℕ) (inj : Function.Injective r)
    (p : Path) (nd : p.Nodup) (dir : Forward r P p) : Climbs r P p := by
  induction p with
  | nil => simp [Climbs]
  | cons a ps ih =>
    obtain ⟨fresh,nt⟩ := List.nodup_cons.mp nd
    have up := ih nt (fun u v h => dir u v (edge_lift h))
    intro x hx low
    cases ps with
    | nil => have eq : x=a := by simpa using hx
             simp [eq,score] at low
    | cons b bs =>
      let t := b::bs
      have ab : (a,b)∈pathEdges (a::t) := (edge_step _).2 (Or.inl ⟨rfl,rfl⟩)
      have hm : r b ≤ score r t := below_score r (List.mem_cons_self ..)
      have diff : r a ≠ r b := fun eq => fresh (by simp [inj eq])
      have down (ba : r b < r a) : score r t = r b := by
        by_contra hn
        have lt : r b < score r t := by omega
        have h := (up b (List.mem_cons_self ..) lt).2
        have eq := dir b a (edge_symm ab) ba
        exact fresh (eq ▸ (edge_vertices h).2)
      change r x < max (r a) (score r t) at low
      rcases List.mem_cons.mp hx with eq | hmemb
      · subst x
        have lt : r a < r b := by by_contra h; have := down (by omega); omega
        rw [dir a b ab lt]; exact ⟨lt,ab⟩
      · by_cases xl : r x < score r t
        · obtain ⟨h1,h2⟩ := up x hmemb xl
          exact ⟨h1,edge_lift h2⟩
        · have le : r x ≤ score r t := below_score r hmemb
          have ba : r b < r a := by omega
          have eq : x=b := inj ((le_antisymm le (Nat.le_of_not_lt xl)).trans (down ba))
          subst x
          rw [dir b a (edge_symm ab) ba]; exact ⟨ba,edge_symm ab⟩

end OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.ForestPacking


namespace OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.ForestPacking

theorem attained (r : ℕ → ℕ) (a : ℕ) (s : Path) : ∃ x∈a::s, r x = score r (a::s) := by
  induction s generalizing a with
  | nil => exact ⟨a,by simp,by simp [score]⟩
  | cons b bs ih =>
    obtain ⟨z,hz,hv⟩ := ih b
    by_cases h : r a ≤ score r (b::bs)
    · exact ⟨z,List.mem_cons_of_mem _ hz,hv.trans (max_eq_right h).symm⟩
    · exact ⟨a,by simp, (max_eq_left (le_of_not_ge h)).symm⟩

theorem edge_distinct {p : Path} {u v : ℕ} (nd : p.Nodup) (h : (u,v)∈pathEdges p) : u≠v := by
  induction p with
  | nil => simp [pathEdges] at h
  | cons a ps ih =>
    cases ps with
    | nil => simp [pathEdges] at h
    | cons b bs =>
      obtain ⟨ha,nd'⟩ := List.nodup_cons.mp nd
      rcases (edge_step _).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | h
      · intro eq; exact ha (by simp [eq])
      · intro eq; exact ha (by simp [eq])
      · exact ih nd' h

theorem climb_together (r P : ℕ → ℕ) {p q : Path} (pc : Climbs r P p) (qc : Climbs r P q)
    (ord : score r p ≤ score r q) (x : ℕ) (xp : x∈p) (xq : x∈q) (low : r x < score r p) :
    ∃ u v, (u,v)∈pathEdges p ∧ (u,v)∈pathEdges q ∧ r v=score r p := by
  obtain ⟨lt,hp⟩ := pc x xp low
  have hq := (qc x xq (lt_of_lt_of_le low ord)).2
  have mp := (edge_vertices hp).2
  by_cases hit : r (P x) = score r p
  · exact ⟨x,P x,hp,hq,hit⟩
  · exact climb_together r P pc qc ord (P x) mp (edge_vertices hq).2
      (lt_of_le_of_ne (below_score r mp) hit)
termination_by score r p-r x
decreasing_by omega

theorem conflict_hits (r P : ℕ → ℕ) (inj : Function.Injective r) (p : Path) (nd : p.Nodup)
    (pc : Climbs r P p) : ∃ a b : Edge, ∀ q : Path, Climbs r P q → score r p ≤ score r q →
      ¬ Disjoint (pathEdges p) (pathEdges q) → a∈pathEdges q ∨ b∈pathEdges q := by
  cases p with
  | nil => exact ⟨(0,0),(0,0),by simp [pathEdges]⟩
  | cons h ps =>
    obtain ⟨z,_,top⟩ := attained r h ps
    obtain ⟨a,b,hab⟩ := two_neighbors (h::ps) nd z
    refine ⟨(a,z),(b,z),fun q qc ord conflict => ?_⟩
    obtain ⟨⟨u,v⟩,ep,eq⟩ := Set.not_disjoint_iff.mp conflict
    have sp := edge_vertices ep
    have sq := edge_vertices eq
    have ne := edge_distinct nd ep
    have ex : ∃ x∈h::ps, x∈q ∧ r x < score r (h::ps) := by
      by_cases hw : r u < r v
      · exact ⟨u,sp.1,sq.1,lt_of_lt_of_le hw (below_score r sp.2)⟩
      · have diff : r v ≠ r u := fun hh => ne (inj hh.symm)
        exact ⟨v,sp.2,sq.2,lt_of_lt_of_le (lt_of_le_of_ne (le_of_not_gt hw) diff) (below_score r sp.1)⟩
    obtain ⟨x,hx,hqx,lx⟩ := ex
    obtain ⟨w,t,wp,wq,ht⟩ := climb_together r P pc qc ord x hx hqx lx
    have tz := inj (ht.trans top.symm)
    subst t
    rcases hab w wp with rfl | rfl
    · exact Or.inl wq
    · exact Or.inr wq

end OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.ForestPacking


namespace OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.ForestPacking
open ForestWidth Selector

theorem forward_routed (I : RoutingInput) (h : HasTreewidthAtMost I 1) {p : Path}
    (route : RoutesDemand I p) : Forward (rank I) (parent I) p := by
  intro u v e lt
  rcases e with e | e
  · obtain ⟨a,b,ua,vb,ab⟩ := route.2.1 u v e
    subst u; subst v; exact parent_of_edge I h ab lt
  · obtain ⟨a,b,ua,vb,ab⟩ := route.2.1 v u e
    subst u; subst v; exact parent_of_edge I h ab.symm lt

def segment (P : ℕ → ℕ) (x : ℕ) : ℕ → Path
  | 0 => []
  | k+1 => x::segment P (P x) k

theorem chain_segment (P : ℕ → ℕ) (s : Path) (x : ℕ) (hd : s.head?=some x)
    (chain : s.IsChain (fun a b => P a=b)) : s=segment P x s.length := by
  induction s generalizing x with
  | nil => simp at hd
  | cons a t ih =>
    have ax : a=x := by simpa using hd
    subst x; cases t with
    | nil => rfl
    | cons b bs =>
      obtain ⟨ab,ht⟩ := List.isChain_cons_cons.mp chain
      change a::b::bs = a :: segment P (P a) (b::bs).length
      exact congrArg (List.cons a) (ab ▸ ih b rfl ht)

theorem descending (r P : ℕ → ℕ) (inj : Function.Injective r) (a : ℕ) (s : Path)
    (nd : (a::s).Nodup) (dir : Forward r P (a::s)) (peak : score r (a::s)=r a) :
    (a::s).IsChain (fun x y => P y=x) := by
  induction s generalizing a with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨ha,nt⟩ := List.nodup_cons.mp nd
    have ab : (a,b)∈pathEdges (a::b::bs) := (edge_step _).2 (.inl ⟨rfl,rfl⟩)
    have ba : r b < r a := by
      have le := below_score r (p:=a::b::bs) (x:=b) (by simp)
      have ne : r b ≠ r a := fun eq => ha (by simp [← inj eq])
      exact lt_of_le_of_ne (peak ▸ le) ne
    have par := dir b a (edge_symm ab) ba
    have sub : Forward r P (b::bs) := fun u v hv => dir u v (edge_lift hv)
    apply List.isChain_cons_cons.mpr
    refine ⟨par,ih b nt sub ?_⟩
    apply le_antisymm _ (below_score r (List.mem_cons_self ..))
    by_contra! rise
    have climb := climbs_of_forward r P inj _ nt sub b (List.mem_cons_self ..) rise
    exact ha (par ▸ (edge_vertices climb.2).2)

theorem split_segments (r P : ℕ → ℕ) (inj : Function.Injective r) (a : ℕ) (t : Path)
    (nd : (a::t).Nodup) (dir : Forward r P (a::t)) (v : ℕ) (last : (a::t).getLast?=some v) :
    ∃ i j, i+j=(a::t).length ∧ a::t=segment P a i ++ (segment P v j).reverse := by
  induction t generalizing a with
  | nil => refine ⟨1,0,rfl,rfl⟩
  | cons b bs ih =>
    have ab : (a,b)∈pathEdges (a::b::bs) := (edge_step _).2 (.inl ⟨rfl,rfl⟩)
    obtain ⟨fresh,nt⟩ := List.nodup_cons.mp nd
    have sub : Forward r P (b::bs) := fun u v hv => dir u v (edge_lift hv)
    by_cases rise : r a < r b
    · have last' : (b::bs).getLast?=some v := by simpa using last
      obtain ⟨i,j,len,eq⟩ := ih b nt sub last'
      refine ⟨i+1,j,by simp_all; omega,?_⟩
      change a::_ = a::(segment P (P a) i ++ _)
      rw [dir a b ab rise,← eq]
    · have down : r b < r a := lt_of_le_of_ne (le_of_not_gt rise) (fun eq => fresh (by simp [← inj eq]))
      have top : score r (a::b::bs)=r a := by
        change max _ _=_
        apply max_eq_left
        by_contra! hi
        have move := climbs_of_forward r P inj _ nt sub b (List.mem_cons_self ..) (lt_trans down hi)
        exact fresh ((dir b a (edge_symm ab) down) ▸ (edge_vertices move.2).2)
      have ch := descending r P inj a (b::bs) nd dir top
      have rc : (a::b::bs).reverse.IsChain (fun x y => P x=y) := List.isChain_reverse.mpr ch
      have rep := chain_segment P (a::b::bs).reverse v (by rw [List.head?_reverse]; exact last) rc
      refine ⟨0,(a::b::bs).length,by simp,?_⟩
      simpa [segment] using congrArg List.reverse rep

theorem route_length (I : RoutingInput) {p : Path} (h : RoutesDemand I p) : p.length ≤ I.order := by
  have all {a : ℕ} (s : Path) (ha : a<I.order)
      (steps : ∀ u v, (u,v)∈(a::s).zip s → u<I.order ∧ v<I.order) :
      ∀ x∈a::s, x<I.order := by
    induction s generalizing a with
    | nil => simpa using ha
    | cons b bs ih =>
      have hb := (steps a b (by simp)).2
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact ha
      · exact ih hb (fun u v he => steps u v (by simp [he])) x h
  obtain ⟨nd,edges,d,_,hd,_⟩ := h
  cases p with
  | nil => simp
  | cons a s =>
    have ha : a=d.1.val := by simpa using hd
    have small := all s (ha ▸ d.1.isLt) (by
      intro u v e; obtain ⟨i,j,rfl,rfl,_⟩ := edges u v e; exact ⟨i.isLt,j.isLt⟩)
    have sub : (a::s).toFinset ⊆ Finset.range I.order := by intro x hx; exact Finset.mem_range.mpr (small x (List.mem_toFinset.mp hx))
    simpa only [List.toFinset_card_of_nodup nd,Finset.card_range] using Finset.card_le_card sub

end OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.ForestPacking


namespace OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.ForestPacking
open ForestWidth Selector

def pairPaths (I : RoutingInput) (d : Fin I.order × Fin I.order) : Routes :=
  (List.range (I.order+1)).flatMap fun i =>
    (List.range (I.order+1)).map fun j => segment (parent I) d.1.val i ++
      (segment (parent I) d.2.val j).reverse
def rawPaths (I : RoutingInput) := I.demands.flatMap (pairPaths I)
def before (I : RoutingInput) (p q : Path) := decide (score (rank I) p ≤ score (rank I) q)
def orderedPaths (I : RoutingInput) := ((rawPaths I).filter (validPath I)).mergeSort (before I)
def forestRoute (I : RoutingInput) := select (orderedPaths I)

theorem flat_length {α β : Type} (xs : List α) (f : α → List β) (n : ℕ)
    (len : ∀ x∈xs, (f x).length=n) : (xs.flatMap f).length=xs.length*n := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul]
    rw [len a (by simp),ih (fun x hx => len x (by simp [hx])),Nat.add_comm]

theorem count_pair (I : RoutingInput) (d : Fin I.order × Fin I.order) :
    (pairPaths I d).length=(I.order+1)^2 := by
  unfold pairPaths
  rw [flat_length (n:=I.order+1) (len:=by simp),List.length_range,pow_two]

theorem count_raw (I : RoutingInput) : (rawPaths I).length=I.demands.length*(I.order+1)^2 :=
  flat_length _ _ _ (fun d _ => count_pair I d)

theorem raw_contains (I : RoutingInput) (h : HasTreewidthAtMost I 1) {p : Path} (hp : RoutesDemand I p) :
    p∈rawPaths I := by
  obtain ⟨d,hd,hs,ht⟩ := hp.2.2
  have len := route_length I hp
  cases p with
  | nil => simp at hs
  | cons a ps =>
    have eq : a=d.1.val := by simpa using hs
    obtain ⟨i,j,l,rep⟩ := split_segments (rank I) (parent I) (rank_inj I) a ps hp.1 (forward_routed I h hp) _ ht
    apply List.mem_flatMap.mpr
    refine ⟨d,hd,List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),List.mem_map.mpr ?_⟩⟩
    exact ⟨j,List.mem_range.mpr (by omega),by simpa [← eq] using rep.symm⟩

theorem ordered_members (I : RoutingInput) (h : HasTreewidthAtMost I 1) (p : Path) :
    p∈orderedPaths I ↔ RoutesDemand I p := by
  rw [orderedPaths,List.mem_mergeSort,List.mem_filter,validPath_iff]
  exact ⟨And.right,fun hp => ⟨raw_contains I h hp,hp⟩⟩

theorem order_greedy (I : RoutingInput) (h : HasTreewidthAtMost I 1) (xs : Routes)
    (legal : ∀ p∈xs, RoutesDemand I p)
    (ordered : xs.Pairwise (fun p q => score (rank I) p ≤ score (rank I) q)) : Ordered xs := by
  have climb {p : Path} (hp : RoutesDemand I p) := climbs_of_forward _ _ (rank_inj I) p hp.1 (forward_routed I h hp)
  induction xs with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨hle,rest⟩ := List.pairwise_cons.mp ordered
    have hp := legal p (List.mem_cons_self ..)
    obtain ⟨a,b,hit⟩ := conflict_hits _ _ (rank_inj I) p hp.1 (climb hp)
    refine ⟨⟨a,b,fun q hq => hit q (climb (legal q hq)) ?_⟩,ih (fun q hq => legal q (List.mem_cons_of_mem p hq)) rest⟩
    rcases List.mem_cons.mp hq with rfl | hm
    · rfl
    · exact hle q hm

theorem forest_route_spec (I : RoutingInput) (h : HasTreewidthAtMost I 1) :
    Feasible I (forestRoute I) ∧ ∀ ps, Feasible I ps → ps.length ≤ 2*(forestRoute I).length := by
  have legal := fun p => (ordered_members I h p).mp
  apply greedy_approx I (orderedPaths I) _ legal (fun p => (ordered_members I h p).mpr)
  apply order_greedy I h _ legal
  have sort := List.pairwise_mergeSort (le:=before I) (by
      intro a b c ab bc; simp [before] at ab bc ⊢; omega)
    (by intro a b; simp [before]; omega) ((rawPaths I).filter (validPath I))
  simpa [orderedPaths,before] using sort

end OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.ForestPacking


namespace ForestModel
open OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs
open ForestWire

def number (n : ℕ) : List Tok := n.bits.map some ++ [none]
def value : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * value bs
theorem posBits (p : PosNum) : Computability.encodePosNum p = (p : ℕ).bits := by
  induction p with
  | one => simp [Computability.encodePosNum]
  | bit0 p ih =>
    simp [Computability.encodePosNum,PosNum.cast_bit0,← two_mul,ih,Nat.ne_of_gt (PosNum.to_nat_pos p)]
  | bit1 p ih => simp [Computability.encodePosNum,PosNum.cast_bit1,← two_mul,ih]
theorem numBits (n : ℕ) : Computability.encodeNat n = n.bits := by
  have h (p : Num) : Computability.encodeNum p = (p : ℕ).bits := by
    cases p with
    | zero => rfl
    | pos p => exact posBits p
  simpa [Computability.encodeNat] using h (n : Num)
theorem value_bits (n : ℕ) : value n.bits = n := by
  rw [← numBits]
  have hp (p : PosNum) : value (Computability.encodePosNum p) = (p : ℕ) := by
    induction p with
    | one => rfl
    | bit0 p ih => simp [Computability.encodePosNum,value,ih]; omega
    | bit1 p ih => simp [Computability.encodePosNum,value,ih]; omega
  have h (v : Num) : value (Computability.encodeNum v) = (v : ℕ) := by
    cases v with
    | zero => rfl
    | pos p => exact hp p
  simpa [Computability.encodeNat] using h (n : Num)
theorem number_encode (n : ℕ) : (encodeNat n).map tok = number n := by
  simp [encodeNat,numBits,number,List.map_map,Function.comp_def,tok]
theorem write_number (n : ℕ) : (number n).map untok = encodeNat n := by
  simp [encodeNat,numBits,number,List.map_map,Function.comp_def,untok]

def readNumber (s : List Tok) : ℕ :=
  value ((s.takeWhile Option.isSome).filterMap id)
def after (s : List Tok) : List Tok := (s.dropWhile Option.isSome).tail
theorem read_prefix (bs : List Bool) (s : List Tok) :
    ((bs.map some ++ none :: s).takeWhile Option.isSome).filterMap id = bs ∧
    after (bs.map some ++ none :: s) = s := by
  induction bs with
  | nil => simp [after]
  | cons b bs ih => simpa [after] using ih
theorem read_num (n : ℕ) (s : List Tok) : readNumber (number n ++ s) = n ∧ after (number n ++ s)=s := by
  have h := read_prefix n.bits s
  simp only [number,List.append_assoc,List.singleton_append,readNumber,h.1,value_bits,h.2,and_self]

def parts : List Tok → List (List Bool) :=
  List.foldr (fun o rest => o.elim ([] :: rest) (fun b => (b :: rest.headD []) :: rest.tail)) []
theorem parts_prefix (bs : List Bool) (s : List Tok) :
    parts (bs.map some ++ none :: s) = bs :: parts s := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (b :: (parts (bs.map some ++ none::s)).headD []) :: (parts (bs.map some ++ none::s)).tail = _
    rw [ih]; rfl
theorem parts_number (n : ℕ) (s : List Tok) :
    parts (number n ++ s) = n.bits :: parts s := by simpa [number,List.append_assoc] using parts_prefix n.bits s

def collect (s : List ℕ) : Option ℕ × List (ℕ×ℕ) :=
  s.foldr (fun a r => r.1.elim (some a,r.2) (fun b => (none,(a,b)::r.2))) (none,[])
theorem collect_cons (a : ℕ) (s : List ℕ) :
    collect (a::s) = (collect s).1.elim (some a,(collect s).2) (fun b => (none,(a,b)::(collect s).2)) := rfl
def ds (ps : List (ℕ×ℕ)) := ps.flatMap (fun p => number p.1 ++ number p.2)
theorem collect_spec (ps : List (ℕ×ℕ)) :
    collect ((parts (ds ps)).map value) = (none,ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change collect ((parts ((number p.1 ++ number p.2) ++ ds ps)).map value) = _
    rw [List.append_assoc,parts_number,parts_number]
    simp only [List.map_cons,value_bits]
    simp only [collect_cons,ih]; rfl

abbrev Data := ℕ × List Bool × List (ℕ×ℕ)
def cells (I : RoutingInput) : List Bool :=
  (List.ofFn fun u : Fin I.order => List.ofFn fun v : Fin I.order => I.adjacency u v).flatten
def pairs (I : RoutingInput) := I.demands.map fun d => (d.1.val,d.2.val)
def datum (I : RoutingInput) : Data := (I.order,cells I,pairs I)
def decode (s : List Tok) : Data :=
  let n := readNumber s
  let tail := after s
  (min n s.length,(tail.take (n*n)).filterMap id,(collect ((parts (after (tail.drop (n*n)))).map value)).2)
def emit (ps : List (List ℕ)) : List Tok :=
  number ps.length ++ ps.flatMap (fun p => number p.length ++ p.flatMap number)

theorem emit_spec (ps : List (List ℕ)) : (emit ps).map untok=encodePaths ps := by
  simp [emit,encodePaths,List.map_flatMap,write_number]
theorem cells_len (I : RoutingInput) : (cells I).length = I.order*I.order := by
  simp [cells,List.length_flatten,Function.comp_def,List.ofFn_const]
theorem flat_bits (l : List (List Bool)) :
    (l.map (List.map Computability.Γ'.bit)).flatten.map tok = l.flatten.map some := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [List.map_map,Function.comp_def,tok] using ih
theorem input_tokens (I : RoutingInput) :
    (encodeInput I).map tok = number I.order ++ (cells I).map some ++ number I.demands.length ++ ds (pairs I) := by
  simp only [encodeInput,List.map_append,number_encode]
  congr 2
  · have h := flat_bits (List.ofFn fun u : Fin I.order => List.ofFn fun v : Fin I.order => I.adjacency u v)
    simpa [cells,List.map_ofFn,Function.comp_def] using h
  · simp [ds,pairs,List.map_flatMap,List.flatMap_map,Function.comp_def,number_encode]
theorem decode_spec (I : RoutingInput) : decode ((encodeInput I).map tok) = datum I := by
  rw [input_tokens]
  simp only [List.append_assoc]
  let cs := (cells I).map some
  let tail := number I.demands.length ++ ds (pairs I)
  have head := read_num I.order (cs ++ tail)
  have size : cs.length=I.order*I.order := by simp [cs,cells_len]
  have take : (cs++tail).take (I.order*I.order)=cs := by rw [← size,List.take_left]
  have drop : (cs++tail).drop (I.order*I.order)=tail := by rw [← size,List.drop_left]
  have fit : I.order ≤ (number I.order ++ (cs ++ tail)).length := by
    simp only [List.length_append,size]; nlinarith [Nat.zero_le (number I.order).length,Nat.zero_le tail.length,Nat.le_mul_self I.order]
  change decode (number I.order ++ (cs ++ tail)) = _
  simp only [decode,head.1,head.2,Nat.min_eq_left fit,take,drop]
  rw [(read_num I.demands.length (ds (pairs I))).2,collect_spec]
  simp [cs,datum,List.filterMap_map,Function.comp_def]
end ForestModel


namespace ForestModel
open OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs ForestWidth

def verts (g : Data) : List ℕ := (List.range g.2.1.length).take g.1
def edge (g : Data) (a b : ℕ) : Bool :=
  decide (a<g.1) && decide (b<g.1) && g.2.1.getD (a*g.1+b) false

theorem matrix_at {n : ℕ} (rs : List (List Bool)) (h : ∀ r∈rs,r.length=n) (i j : ℕ) (hj : j<n) :
    rs.flatten[i*n+j]? = (rs[i]?).bind (fun r => r[j]?) := by
  induction rs generalizing i with
  | nil => simp
  | cons r rs ih =>
    have size := h r (by simp)
    have hh := ih (fun v hv => h v (by simp [hv]))
    cases i with
    | zero => simp [List.getElem?_append_left (size ▸ hj)]
    | succ i =>
      simp only [List.flatten_cons,List.getElem?_cons_succ,Nat.succ_mul]
      rw [List.getElem?_append_right (by omega),show i*n+n+j-r.length=i*n+j by omega,hh]

theorem edge_spec (I : RoutingInput) (a b : ℕ) :
    edge (datum I) a b = Selector.arc I a b := by
  by_cases ha : a<I.order <;> by_cases hb : b<I.order
  · let rows := List.ofFn fun u : Fin I.order => List.ofFn fun v : Fin I.order => I.adjacency u v
    have tab := matrix_at rows (n:=I.order) (by intro r hr; obtain ⟨u,rfl⟩ := List.mem_ofFn.mp hr; simp) a b hb
    simp only [rows,List.getElem?_ofFn,ha,hb,↓reduceDIte,Option.bind_some] at tab
    simpa [edge,datum,Selector.arc,ha,hb,List.getD_eq_getElem?_getD,cells,rows] using congrArg (fun o : Option Bool => o.getD false) tab
  all_goals simp [edge,datum,Selector.arc,ha,hb]

def oneLater (g : Data) (rem : List ℕ) (u : ℕ) :=
  rem.all fun a => rem.all fun b => !edge g u a || !edge g u b || a == b
def least (g : Data) (l : List ℕ) : ℕ := l.foldr min g.1
def chooseV (g : Data) (rem : List ℕ) : ℕ :=
  let ls := rem.filter (oneLater g rem)
  least g (if ls.isEmpty then rem else ls)
abbrev PeelState := List ℕ × List ℕ
def peelStep (g : Data) (p : PeelState) : PeelState :=
  if p.1.isEmpty then p else
  let v := chooseV g p.1
  (p.1.filter (fun w => w != v),v :: p.2)
def order (g : Data) : List ℕ :=
  ((verts g).foldl (fun s _ => peelStep g s) (verts g,[])).2.reverse

def Represents (I : RoutingInput) (r : List ℕ) (s : Finset (Fin I.order)) :=
  ∀ n, n∈r ↔ ∃ a∈s,a.val=n
theorem original_verts (I : RoutingInput) : verts (datum I)=List.range I.order := by
  simp [verts,datum,cells_len,List.take_range,Nat.min_eq_left (Nat.le_mul_self _),Nat.min_eq_right (Nat.le_mul_self _)]
theorem rep_verts (I : RoutingInput) : Represents I (verts (datum I)) Finset.univ := by
  intro n; rw [original_verts,List.mem_range]
  exact ⟨fun hn => ⟨⟨n,hn⟩,Finset.mem_univ _,rfl⟩,fun ⟨v,_,eq⟩ => eq ▸ v.isLt⟩
theorem one_spec (I : RoutingInput) {r : List ℕ} {s : Finset (Fin I.order)} (hr : Represents I r s)
    (v : Fin I.order) : oneLater (datum I) r v.val = true ↔ leafAt I s v := by
  unfold oneLater leafAt
  simp only [List.all_eq_true]
  constructor
  · intro h
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,ea⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,eb⟩ := Finset.mem_filter.mp hb
    have hh := h _ ((hr _).2 ⟨a,ha,rfl⟩) _ ((hr _).2 ⟨b,hb,rfl⟩)
    exact Fin.ext (by simpa [edge_spec,Selector.arc,v.isLt,a.isLt,b.isLt,ea,eb] using hh)
  · intro h a ha b hb
    obtain ⟨a,am,rfl⟩ := (hr _).1 ha
    obtain ⟨b,bm,rfl⟩ := (hr _).1 hb
    by_cases ea : I.adjacency v a <;> by_cases eb : I.adjacency v b
    · have eq := Finset.card_le_one.mp h _ (Finset.mem_filter.mpr ⟨am,ea⟩) _ (Finset.mem_filter.mpr ⟨bm,eb⟩)
      simp [eq]
    all_goals simp [edge_spec,Selector.arc,v.isLt,a.isLt,b.isLt,ea,eb]

theorem rep_filter (I : RoutingInput) {r : List ℕ} {s : Finset (Fin I.order)} (hr : Represents I r s)
    (p : ℕ → Bool) (q : Fin I.order → Prop) [DecidablePred q] (h : ∀ v, p v.val=true ↔ q v) :
    Represents I (r.filter p) (s.filter q) := by
  intro n
  simp only [List.mem_filter,Finset.mem_filter]
  constructor
  · rintro ⟨hm,hp⟩; obtain ⟨a,am,rfl⟩ := (hr n).1 hm
    exact ⟨a,⟨am,(h a).1 hp⟩,rfl⟩
  · rintro ⟨a,⟨am,aq⟩,rfl⟩; exact ⟨(hr _).2 ⟨a,am,rfl⟩,(h a).2 aq⟩

theorem lower_fold (l : List ℕ) (lim a : ℕ) (ha : a≤lim) (h : ∀ b∈l,a≤b) : a ≤ l.foldr min lim := by
  induction l with
  | nil => exact ha
  | cons b t ih => exact le_min (h _ (by simp)) (ih (fun x hx => h x (by simp [hx])))
theorem fold_le (l : List ℕ) (lim a : ℕ) (h : a∈l) : l.foldr min lim ≤ a := by
  induction l with
  | nil => simp at h
  | cons b t ih =>
    rcases List.mem_cons.mp h with rfl|ht
    · exact min_le_left .. 
    · exact (min_le_right ..).trans (ih ht)
theorem least_spec (I : RoutingInput) {r : List ℕ} {s : Finset (Fin I.order)} (hr : Represents I r s)
    (h : s.Nonempty) : least (datum I) r = (s.min' h).val := by
  apply Nat.le_antisymm (fold_le _ _ _ ((hr _).2 ⟨_,s.min'_mem h,rfl⟩))
  apply lower_fold _ _ _ (s.min' h).isLt.le
  intro b bh; obtain ⟨v,vm,rfl⟩ := (hr _).1 bh; exact s.min'_le _ vm

theorem choose_spec (I : RoutingInput) {r : List ℕ} {s : Finset (Fin I.order)} (hr : Represents I r s)
    (hs : s.Nonempty) : chooseV (datum I) r = (choose I s hs).val := by
  have rep := rep_filter I hr _ _ (one_spec I hr)
  have emp : (r.filter (oneLater (datum I) r)).isEmpty = true ↔ ¬ (s.filter (leafAt I s)).Nonempty := by
    constructor
    · intro h ⟨v,vm⟩
      have hv := (rep _).2 ⟨v,vm,rfl⟩
      rw [List.isEmpty_iff.mp h] at hv; exact List.not_mem_nil hv
    · intro h
      apply List.isEmpty_iff.mpr
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro n hn
      obtain ⟨v,vm,_⟩ := (rep n).1 hn
      exact h ⟨v,vm⟩
  by_cases non : (s.filter (leafAt I s)).Nonempty
  · simpa [chooseV,choose,non,show (r.filter (oneLater (datum I) r)).isEmpty=false from Bool.eq_false_iff.mpr (fun h => (emp.mp h) non)] using least_spec I rep non
  · simpa [chooseV,choose,non,emp.mpr non] using least_spec I hr hs
end ForestModel


namespace ForestModel
theorem least_le_bound (g : Data) (l : List ℕ) : least g l ≤ g.1 := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (min_le_right ..).trans ih
theorem choose_le (g : Data) (l : List ℕ) : chooseV g l ≤ g.1 := least_le_bound _ _
end ForestModel


namespace ForestModel
open OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs ForestWidth

theorem rep_empty (I : RoutingInput) {r : List ℕ} (h : Represents I r ∅) : r=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a ha
  obtain ⟨v,vm,_⟩ := (h a).1 ha
  exact Finset.notMem_empty _ vm
theorem rounds_empty (g : Data) (ticks done_ : List ℕ) :
    ticks.foldl (fun p _ => peelStep g p) ([],done_) = ([],done_) := by
  induction ticks with
  | nil => rfl
  | cons a ts ih => exact ih
theorem rep_erase (I : RoutingInput) {r : List ℕ} {s : Finset (Fin I.order)}
    (h : Represents I r s) (v : Fin I.order) :
    Represents I (r.filter (fun w => w != v.val)) (s.erase v) := by
  intro n
  simp only [List.mem_filter,Finset.mem_erase,bne_iff_ne]
  constructor
  · rintro ⟨hm,ne⟩
    obtain ⟨u,hu,rfl⟩ := (h n).1 hm
    exact ⟨u,⟨fun eq => ne (congrArg Fin.val eq),hu⟩,rfl⟩
  · rintro ⟨u,⟨ne,hu⟩,rfl⟩; exact ⟨(h _).2 ⟨u,hu,rfl⟩,fun eq => ne (Fin.ext eq)⟩

theorem rounds_spec (I : RoutingInput) (ticks r done_ : List ℕ) (s : Finset (Fin I.order))
    (hr : Represents I r s) (enough : s.card ≤ ticks.length) :
    (ticks.foldl (fun p _ => peelStep (datum I) p) (r,done_)).2.reverse =
      done_.reverse ++ (peel I s).map Fin.val := by
  induction ticks generalizing r done_ s with
  | nil =>
    have emp : s = ∅ := Finset.card_eq_zero.mp (by simpa using enough)
    subst s; simp [peel]
  | cons a ticks ih =>
    by_cases hs : s.Nonempty
    · let v := choose I s hs
      have hm := chosen_mem I s hs
      have vmem := (hr _).2 ⟨_,hm,rfl⟩
      have hrne : r.isEmpty = false := by
        cases r with
        | nil => simp at vmem
        | cons => rfl
      have hv : chooseV (datum I) r = v.val := choose_spec I hr hs
      have smaller : (s.erase v).card ≤ ticks.length := by
        rw [Finset.card_erase_of_mem hm]; simp only [List.length_cons] at enough; omega
      rw [List.foldl_cons,show peelStep (datum I) (r,done_) =
          (r.filter (fun w => w != v.val),v.val::done_) by simp [peelStep,hrne,hv]]
      have peel_eq : peel I s = v :: peel I (s.erase v) := by rw [peel]; simp [hs,v]
      rw [ih _ _ _ (rep_erase I hr v) smaller,peel_eq]
      simp [hs,List.append_assoc,v]
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hs
      obtain rfl := rep_empty I hr
      rw [rounds_empty]; simp [peel]

theorem order_spec (I : RoutingInput) : order (datum I) = (vertices I).map Fin.val := by
  simpa [order,vertices] using rounds_spec I (verts (datum I)) (verts (datum I)) [] Finset.univ
    (rep_verts I) (by simp [original_verts])
end ForestModel


namespace ForestModel
def height (g : Data) (u : ℕ) : ℕ :=
  if u<g.1 then (order g).idxOf u else (order g).length+u
def forwardVs (g : Data) (u : ℕ) := (verts g).filter (fun v => edge g u v && decide (height g u < height g v))
def up (g : Data) (u : ℕ) : ℕ :=
  let vs := forwardVs g u
  if vs.isEmpty then min u g.1 else least g vs
def steps (g : Data) := verts g ++ [(verts g).length]
def climb (g : Data) (u k : ℕ) : List ℕ :=
  (((steps g).take k).foldl (fun (p : ℕ×List ℕ) _ => (up g p.1,p.1::p.2)) (u,[])).2.reverse
def candidates (g : Data) :=
  g.2.2.flatMap (fun d => (steps g).flatMap (fun i => (steps g).map fun j => climb g d.1 i ++ (climb g d.2 j).reverse))
def legal (g : Data) (p : List ℕ) :=
  p.all (fun a => p.count a == 1) && (p.zip p.tail).all (fun e => edge g e.1 e.2) &&
    g.2.2.any (fun d => p.head? == some d.1 && p.getLast? == some d.2)
def pathScore (g : Data) (p : List ℕ) := p.foldr (fun v k => max (height g v) k) 0
abbrev Paths := List (List ℕ)
def insertPath (g : Data) (p : List ℕ) (xs : Paths) : Paths :=
  let earlier := fun q => decide (pathScore g q < pathScore g p)
  xs.filter earlier ++ p :: xs.filter (fun q => !earlier q)
def sortedPaths (g : Data) := ((candidates g).filter (legal g)).foldr (insertPath g) []
def separateV (p q : List ℕ) :=
  (p.zip p.tail).all fun e => (q.zip q.tail).all fun f => e != f && (e.2,e.1) != f
def eligible (acc : Paths) (q : List ℕ) := acc.all (fun p => separateV p q)
def greedy (xs : Paths) (acc : Paths) := xs.foldl (fun s q => if eligible s q then q::s else s) acc
def algorithm (g : Data) := (greedy (sortedPaths g) []).reverse
end ForestModel


namespace ForestModel
open OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs ForestWidth ForestPacking

theorem idx_vals {n : ℕ} (l : List (Fin n)) (v : Fin n) : (l.map Fin.val).idxOf v.val = l.idxOf v := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases eq : a=v
    · subst a; simp [List.idxOf_cons]
    · have ne : a.val ≠ v.val := fun e => eq (Fin.ext e)
      simp [List.idxOf_cons,eq,ne,ih]
theorem height_eq (I : RoutingInput) (u : ℕ) : height (datum I) u=rank I u := by
  unfold height
  rw [order_spec]
  by_cases h : u<I.order
  · simpa [rank,datum,h] using idx_vals (vertices I) (⟨u,h⟩ : Fin I.order)
  · simp [datum,rank,h]
theorem forward_rep (I : RoutingInput) (u : Fin I.order) :
    Represents I (forwardVs (datum I) u.val) (nextSet I u) := by
  apply rep_filter I (rep_verts I)
  intro v
  simp [height_eq,edge_spec,Selector.arc,u.isLt,v.isLt]
theorem parent_eq (I : RoutingInput) {u : ℕ} (hu : u≤I.order) : up (datum I) u = parent I u := by
  by_cases h : u<I.order
  · let v : Fin I.order := ⟨u,h⟩
    have hr := forward_rep I v
    by_cases hn : (nextSet I v).Nonempty
    · obtain ⟨w,hw⟩ := (show ∃ w,w∈nextSet I v from hn)
      have mem := (hr _).2 ⟨_,hw,rfl⟩
      have ne : (forwardVs (datum I) u).isEmpty=false := by
        by_contra! bad
        have hv : (forwardVs (datum I) u).isEmpty=true := by simpa using bad
        rw [List.isEmpty_iff.mp hv] at mem; exact List.not_mem_nil mem
      simpa [up,parent,h,ne,v,hn] using least_spec I hr ⟨w,hw⟩
    · have es := Finset.not_nonempty_iff_eq_empty.mp hn
      rw [es] at hr
      have empty := rep_empty I hr
      unfold up; rw [show forwardVs (datum I) u=[] from empty]; simp only [List.isEmpty_nil,↓reduceIte,Nat.min_eq_left (show u≤(datum I).1 from hu),parent,dif_pos h]; rw [dif_neg (show ¬(nextSet I ⟨u,h⟩).Nonempty from hn)]
  · have hu' : u=I.order := by omega
    subst u
    have eq : forwardVs (datum I) I.order=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro w; simp [forwardVs,edge,datum]
    unfold up; rw [eq]; simp [parent,datum]

theorem up_bound (g : Data) (u : ℕ) : up g u≤g.1 := by
  unfold up; dsimp only; split
  · exact Nat.min_le_right .. 
  · exact least_le_bound .. 
theorem steps_spec (I : RoutingInput) : steps (datum I)=List.range (I.order+1) := by
  simp [steps,original_verts,List.range_succ]

theorem climb_rounds (I : RoutingInput) (ticks acc : List ℕ) (u : ℕ) (hu : u≤I.order) :
    (ticks.foldl (fun (p : ℕ×List ℕ) _ => (up (datum I) p.1,p.1::p.2)) (u,acc)).2.reverse =
      acc.reverse ++ ForestPacking.segment (parent I) u ticks.length := by
  induction ticks generalizing u acc with
  | nil => simp [ForestPacking.segment]
  | cons a ticks ih =>
    rw [List.foldl_cons,ih _ _ (up_bound _ _)]
    simp [List.append_assoc,ForestPacking.segment,parent_eq I hu]
theorem climb_spec (I : RoutingInput) (u : Fin I.order) (k : ℕ) (hk : k≤I.order+1) :
    climb (datum I) u.val k = ForestPacking.segment (parent I) u.val k := by
  simpa [climb,steps_spec,List.length_take,Nat.min_eq_left hk] using
    climb_rounds I ((steps (datum I)).take k) [] u.val u.isLt.le
theorem candidates_spec (I : RoutingInput) : candidates (datum I) = rawPaths I := by
  have dsEq : (datum I).2.2 = I.demands.map (fun d => (d.1.val,d.2.val)) := rfl
  simp only [candidates,dsEq,List.flatMap_map,rawPaths]
  apply List.flatMap_congr
  intro d hd
  change (steps (datum I)).flatMap _ = pairPaths I d
  rw [steps_spec,pairPaths]
  apply List.flatMap_congr
  intro i hi
  apply List.map_congr_left
  intro j hj
  rw [climb_spec I d.1 _ (List.mem_range.mp hi).le,climb_spec I d.2 _ (List.mem_range.mp hj).le]
theorem legal_spec (I : RoutingInput) (p : List ℕ) : legal (datum I) p=true ↔ RoutesDemand I p := by
  rw [← Selector.validPath_iff]
  have nd : p.all (fun a => p.count a == 1) = decide p.Nodup := by
    apply Bool.eq_iff_iff.mpr; simp [List.nodup_iff_count_eq_one]
  have dsEq : (datum I).2.2 = I.demands.map (fun d => (d.1.val,d.2.val)) := rfl
  simp [legal,dsEq,Selector.validPath,nd,edge_spec,List.any_map,Function.comp_def]
theorem path_score (I : RoutingInput) (p : List ℕ) : pathScore (datum I) p=score (rank I) p := by
  induction p with
  | nil => rfl
  | cons a p ih => change max _ (pathScore (datum I) p)=_; rw [ih,height_eq]; rfl
end ForestModel


namespace ForestModel
open OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs ForestPacking
theorem mem_insert (g : Data) (p q : List ℕ) (xs : Paths) : q∈insertPath g p xs ↔ q=p ∨ q∈xs := by
  by_cases e : pathScore g q < pathScore g p <;> simp [insertPath,e,or_comm]
theorem mem_sorted (g : Data) (p : List ℕ) (xs : Paths) :
    p∈xs.foldr (insertPath g) [] ↔ p∈xs := by
  induction xs with
  | nil => rfl
  | cons a l ih => simp only [List.foldr_cons,mem_insert,ih,List.mem_cons]
theorem insert_order (g : Data) (p : List ℕ) (xs : Paths)
    (h : xs.Pairwise (fun a b => pathScore g a ≤ pathScore g b)) :
    (insertPath g p xs).Pairwise (fun a b => pathScore g a ≤ pathScore g b) := by
  let early := fun q => decide (pathScore g q < pathScore g p)
  change (xs.filter early ++ p :: xs.filter (fun q => !early q)).Pairwise _
  rw [List.pairwise_append,List.pairwise_cons]
  refine ⟨h.filter _,⟨?_,h.filter _⟩,?_⟩
  · intro q hq; have sq := (List.mem_filter.mp hq).2; simpa [early] using sq
  · intro a ha b hb
    have aa : pathScore g a < pathScore g p := of_decide_eq_true (List.mem_filter.mp ha).2
    rcases List.mem_cons.mp hb with rfl | br
    · exact aa.le
    · have sr := (List.mem_filter.mp br).2
      exact aa.le.trans (by simpa [early] using sr)
theorem sorted_pair (g : Data) (xs : Paths) :
    (xs.foldr (insertPath g) []).Pairwise (fun a b => pathScore g a ≤ pathScore g b) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons p xs ih => exact insert_order _ _ _ ih
theorem separate_eq (p q : List ℕ) : separateV p q = Selector.separate p q := by
  apply Bool.eq_iff_iff.mpr
  simp only [separateV,Selector.separate,List.all_eq_true,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq]
  constructor
  · intro h e he; exact ⟨fun hm => (h e he e hm).1 rfl,fun hm => (h e he e.swap hm).2 rfl⟩
  · rintro h e he f hf
    exact ⟨fun eq => (h e he).1 (eq.symm ▸ hf),fun eq => (h e he).2 (by simpa [Prod.swap,eq] using (show (e.2,e.1) ∈ q.zip q.tail from eq.symm ▸ hf))⟩

theorem select_scan (xs acc : Paths) :
    greedy xs acc = (select (xs.filter (eligible acc))).reverse ++ acc := by
  induction xs generalizing acc with
  | nil => simp [greedy,select]
  | cons p ps ih =>
    by_cases ok : eligible acc p
    · change greedy ps (if eligible acc p then p::acc else acc)=_
      rw [if_pos ok,ih]
      simp only [List.filter_cons,ok,↓reduceIte,select,List.reverse_cons,List.append_assoc,List.singleton_append]
      have e : (ps.filter (eligible (p::acc))) = (ps.filter (eligible acc)).filter (Selector.separate p) := by
        rw [List.filter_filter]
        congr 1; funext q; simp [eligible,separate_eq,Bool.and_comm]
      rw [e]
    · change greedy ps (if eligible acc p then p::acc else acc)=_
      rw [if_neg ok,ih]; simp [ok]
theorem algorithm_spec (I : RoutingInput) (h : HasTreewidthAtMost I 1) :
    Feasible I (algorithm (datum I)) ∧
    ∀ ps, Feasible I ps → ps.length ≤ 2*(algorithm (datum I)).length := by
  let g := datum I
  have scan : algorithm g = select (sortedPaths g) := by
    have yes : eligible [] = fun _ => true := rfl
    simp [algorithm,select_scan,yes]
  have members (p : List ℕ) : p∈sortedPaths g ↔ RoutesDemand I p := by
    simp only [sortedPaths,mem_sorted,List.mem_filter,g,candidates_spec,legal_spec]
    exact ⟨And.right,fun hp => ⟨raw_contains I h hp,hp⟩⟩
  rw [scan]
  apply greedy_approx I (sortedPaths g) _ (fun p => (members p).1) (fun p => (members p).2)
  apply order_greedy I h _ (fun p => (members p).1)
  simpa only [g,sortedPaths,← path_score] using sorted_pair g ((candidates g).filter (legal g))
end ForestModel


namespace ForestModel
open ForestWire Groundwork

def sep (s : List Tok) := (s.map Option.isSome).idxOf false
theorem sep_eq (s : List Tok) :
    s.take (sep s)=s.takeWhile Option.isSome ∧ s.drop (sep s)=s.dropWhile Option.isSome := by
  induction s with
  | nil => simp [sep]
  | cons a s ih => cases a <;> simp_all [sep,List.idxOf_cons]
theorem value_bval (l : List Bool) : value l=PolyT.bval l := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [value,PolyT.bval_cons,ih,Nat.add_comm]
theorem number_poly : PolyT number := by unfold number; exact (
    PolyT.append
      (α := ℕ)
      (β := Option Bool)
      (l := fun (x : ℕ) => List.map some x.bits)
      (l' := fun (x : ℕ) => [none])
      (PolyT.map
        (α := ℕ)
        (β := Bool)
        (γ := Option Bool)
        (f := fun (x : ℕ) => some)
        (l := Nat.bits)
        (PolyT.some'
          (α := ℕ × Bool)
          (β := Bool)
          (f := Prod.snd)
          (PolyT.snd
            (α := ℕ × Bool)
            (β := ℕ)
            (γ := Bool)
            (f := fun (x : ℕ × Bool) => x)
            (PolyT.id' (α := ℕ × Bool))))
        (PolyT.bits (α := ℕ) (f := fun (x : ℕ) => x) (PolyT.id' (α := ℕ))))
      (PolyT.const (α := ℕ) (β := List (Option Bool)) ([none])))
theorem read_poly : PolyT readNumber := by
  have h : PolyT fun s : List Tok => PolyT.bval ((s.take ((s.map Option.isSome).idxOf false)).filterMap id) := by exact (
      PolyT.bval'
        (α := List Tok)
        (w := fun (x : List Tok) => List.filterMap id (List.take (List.idxOf false (List.map Option.isSome x)) x))
        (PolyT.filterMap
          (α := List Tok)
          (β := Option Bool)
          (γ := Bool)
          (f := fun (x : List Tok) => id)
          (l := fun (x : List Tok) => List.take (List.idxOf false (List.map Option.isSome x)) x)
          (PolyT.snd
            (α := List Tok × Option Bool)
            (β := List Tok)
            (γ := Option Bool)
            (f := fun (x : List Tok × Option Bool) => x)
            (PolyT.id' (α := List Tok × Option Bool)))
          (PolyT.take
            (α := List Tok)
            (β := Tok)
            (n := fun (x : List Tok) => List.idxOf false (List.map Option.isSome x))
            (l := fun (x : List Tok) => x)
            (PolyT.idxOf
              (α := List Tok)
              (β := Bool)
              (l := List.map Option.isSome)
              (b := fun (x : List Tok) => false)
              (PolyT.const (α := List Tok) (β := Bool) (false))
              (PolyT.map
                (α := List Tok)
                (β := Option Bool)
                (γ := Bool)
                (f := fun (x : List Tok) => Option.isSome)
                (l := fun (x : List Tok) => x)
                (PolyT.optionIsSome
                  (α := List Tok × Option Bool)
                  (β := Bool)
                  (o := Prod.snd)
                  (PolyT.snd
                    (α := List Tok × Option Bool)
                    (β := List Tok)
                    (γ := Option Bool)
                    (f := fun (x : List Tok × Option Bool) => x)
                    (PolyT.id' (α := List Tok × Option Bool))))
                (PolyT.id' (α := List Tok))))
            (PolyT.id' (α := List Tok)))))
  exact h.congr fun s => by rw [readNumber,value_bval,← (sep_eq s).1]; rfl
theorem after_poly : PolyT after := by
  have h : PolyT fun s : List Tok => (s.drop ((s.map Option.isSome).idxOf false)).tail := by exact (
      PolyT.tail
        (α := List Tok)
        (β := Tok)
        (l := fun (x : List Tok) => List.drop (List.idxOf false (List.map Option.isSome x)) x)
        (PolyT.drop
          (α := List Tok)
          (β := Tok)
          (n := fun (x : List Tok) => List.idxOf false (List.map Option.isSome x))
          (l := fun (x : List Tok) => x)
          (PolyT.idxOf
            (α := List Tok)
            (β := Bool)
            (l := List.map Option.isSome)
            (b := fun (x : List Tok) => false)
            (PolyT.const (α := List Tok) (β := Bool) (false))
            (PolyT.map
              (α := List Tok)
              (β := Option Bool)
              (γ := Bool)
              (f := fun (x : List Tok) => Option.isSome)
              (l := fun (x : List Tok) => x)
              (PolyT.optionIsSome
                (α := List Tok × Option Bool)
                (β := Bool)
                (o := Prod.snd)
                (PolyT.snd
                  (α := List Tok × Option Bool)
                  (β := List Tok)
                  (γ := Option Bool)
                  (f := fun (x : List Tok × Option Bool) => x)
                  (PolyT.id' (α := List Tok × Option Bool))))
              (PolyT.id' (α := List Tok))))
          (PolyT.id' (α := List Tok))))
  exact h.congr fun s => by rw [after,← (sep_eq s).2]; rfl
theorem parts_poly : PolyT parts := by
  unfold parts
  refine PolyT.foldr_add (g:=fun (_ : List Tok) (o : Tok) (rest : List (List Bool)) =>
    o.elim ([] :: rest) (fun b => (b :: rest.headD []) :: rest.tail)) PolyT.id' (PolyT.const []) (by exact (
        PolyT.optionElim
          (α := List Tok × Tok × List (List Bool))
          (β := Bool)
          (γ := List (List Bool))
          (o := fun (x : List Tok × Tok × List (List Bool)) => x.2.1)
          (d := fun (x : List Tok × Tok × List (List Bool)) => [] :: x.2.2)
          (f := fun (x : List Tok × Tok × List (List Bool)) (b : Bool) => (b :: x.2.2.headD []) :: x.2.2.tail)
          (PolyT.fst
            (α := List Tok × Tok × List (List Bool))
            (β := Option Bool)
            (γ := List (List Bool))
            (f := Prod.snd)
            (PolyT.snd
              (α := List Tok × Tok × List (List Bool))
              (β := List Tok)
              (γ := Option Bool × List (List Bool))
              (f := fun (x : List Tok × Tok × List (List Bool)) => x)
              (PolyT.id' (α := List Tok × Tok × List (List Bool)))))
          (PolyT.cons'
            (α := List Tok × Tok × List (List Bool))
            (β := List Bool)
            (f := fun (x : List Tok × Tok × List (List Bool)) => [])
            (l := fun (x : List Tok × Tok × List (List Bool)) => x.2.2)
            (PolyT.const (α := List Tok × Tok × List (List Bool)) (β := List Bool) ([]))
            (PolyT.snd
              (α := List Tok × Tok × List (List Bool))
              (β := Tok)
              (γ := List (List Bool))
              (f := Prod.snd)
              (PolyT.snd
                (α := List Tok × Tok × List (List Bool))
                (β := List Tok)
                (γ := Tok × List (List Bool))
                (f := fun (x : List Tok × Tok × List (List Bool)) => x)
                (PolyT.id' (α := List Tok × Tok × List (List Bool))))))
          (PolyT.cons'
            (α := (List Tok × Tok × List (List Bool)) × Bool)
            (β := List Bool)
            (f := fun (x : (List Tok × Tok × List (List Bool)) × Bool) => x.2 :: x.1.2.2.headD [])
            (l := fun (x : (List Tok × Tok × List (List Bool)) × Bool) => x.1.2.2.tail)
            (PolyT.cons'
              (α := (List Tok × Tok × List (List Bool)) × Bool)
              (β := Bool)
              (f := Prod.snd)
              (l := fun (x : (List Tok × Tok × List (List Bool)) × Bool) => x.1.2.2.headD [])
              (PolyT.snd
                (α := (List Tok × Tok × List (List Bool)) × Bool)
                (β := List Tok × Tok × List (List Bool))
                (γ := Bool)
                (f := fun (x : (List Tok × Tok × List (List Bool)) × Bool) => x)
                (PolyT.id' (α := (List Tok × Tok × List (List Bool)) × Bool)))
              (PolyT.headD
                (α := (List Tok × Tok × List (List Bool)) × Bool)
                (β := List Bool)
                (l := fun (x : (List Tok × Tok × List (List Bool)) × Bool) => x.1.2.2)
                (d := fun (x : (List Tok × Tok × List (List Bool)) × Bool) => [])
                (PolyT.snd
                  (α := (List Tok × Tok × List (List Bool)) × Bool)
                  (β := Tok)
                  (γ := List (List Bool))
                  (f := fun (x : (List Tok × Tok × List (List Bool)) × Bool) => x.1.2)
                  (PolyT.snd
                    (α := (List Tok × Tok × List (List Bool)) × Bool)
                    (β := List Tok)
                    (γ := Tok × List (List Bool))
                    (f := Prod.fst)
                    (PolyT.fst
                      (α := (List Tok × Tok × List (List Bool)) × Bool)
                      (β := List Tok × Tok × List (List Bool))
                      (γ := Bool)
                      (f := fun (x : (List Tok × Tok × List (List Bool)) × Bool) => x)
                      (PolyT.id' (α := (List Tok × Tok × List (List Bool)) × Bool)))))
                (PolyT.const (α := (List Tok × Tok × List (List Bool)) × Bool) (β := List Bool) ([]))))
            (PolyT.tail
              (α := (List Tok × Tok × List (List Bool)) × Bool)
              (β := List Bool)
              (l := fun (x : (List Tok × Tok × List (List Bool)) × Bool) => x.1.2.2)
              (PolyT.snd
                (α := (List Tok × Tok × List (List Bool)) × Bool)
                (β := Tok)
                (γ := List (List Bool))
                (f := fun (x : (List Tok × Tok × List (List Bool)) × Bool) => x.1.2)
                (PolyT.snd
                  (α := (List Tok × Tok × List (List Bool)) × Bool)
                  (β := List Tok)
                  (γ := Tok × List (List Bool))
                  (f := Prod.fst)
                  (PolyT.fst
                    (α := (List Tok × Tok × List (List Bool)) × Bool)
                    (β := List Tok × Tok × List (List Bool))
                    (γ := Bool)
                    (f := fun (x : (List Tok × Tok × List (List Bool)) × Bool) => x)
                    (PolyT.id' (α := (List Tok × Tok × List (List Bool)) × Bool)))))))))
    ⟨fun _ => 7,PB.const 7,?_⟩
  intro x rest o ho
  cases o with
  | none => simp [len_cons,len_nil]; omega
  | some b => cases rest with
    | nil => simp [len_cons,len_nil,len_bool]
    | cons r rs => simp [len_cons,len_bool]; omega
theorem collect_poly : PolyT collect := by
  unfold collect
  refine PolyT.foldr_add (g:=fun (_ : List ℕ) (a : ℕ) (r : Option ℕ × List (ℕ×ℕ)) =>
    r.1.elim (some a,r.2) (fun b => (none,(a,b)::r.2))) PolyT.id' (PolyT.const _) (by exact (
        PolyT.optionElim
          (α := List ℕ × ℕ × Option ℕ × List (ℕ × ℕ))
          (β := ℕ)
          (γ := Option ℕ × List (ℕ × ℕ))
          (o := fun (x : List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) => x.2.2.1)
          (d := fun (x : List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) => (some x.2.1, x.2.2.2))
          (f := fun (x : List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) (b : ℕ) => (none, (x.2.1, b) :: x.2.2.2))
          (PolyT.fst
            (α := List ℕ × ℕ × Option ℕ × List (ℕ × ℕ))
            (β := Option ℕ)
            (γ := List (ℕ × ℕ))
            (f := fun (x : List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) => x.2.2)
            (PolyT.snd
              (α := List ℕ × ℕ × Option ℕ × List (ℕ × ℕ))
              (β := ℕ)
              (γ := Option ℕ × List (ℕ × ℕ))
              (f := Prod.snd)
              (PolyT.snd
                (α := List ℕ × ℕ × Option ℕ × List (ℕ × ℕ))
                (β := List ℕ)
                (γ := ℕ × Option ℕ × List (ℕ × ℕ))
                (f := fun (x : List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) => x)
                (PolyT.id' (α := List ℕ × ℕ × Option ℕ × List (ℕ × ℕ))))))
          (PolyT.prodMk
            (α := List ℕ × ℕ × Option ℕ × List (ℕ × ℕ))
            (β := Option ℕ)
            (γ := List (ℕ × ℕ))
            (f := fun (x : List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) => some x.2.1)
            (g := fun (x : List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) => x.2.2.2)
            (PolyT.some'
              (α := List ℕ × ℕ × Option ℕ × List (ℕ × ℕ))
              (β := ℕ)
              (f := fun (x : List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) => x.2.1)
              (PolyT.fst
                (α := List ℕ × ℕ × Option ℕ × List (ℕ × ℕ))
                (β := ℕ)
                (γ := Option ℕ × List (ℕ × ℕ))
                (f := Prod.snd)
                (PolyT.snd
                  (α := List ℕ × ℕ × Option ℕ × List (ℕ × ℕ))
                  (β := List ℕ)
                  (γ := ℕ × Option ℕ × List (ℕ × ℕ))
                  (f := fun (x : List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) => x)
                  (PolyT.id' (α := List ℕ × ℕ × Option ℕ × List (ℕ × ℕ))))))
            (PolyT.snd
              (α := List ℕ × ℕ × Option ℕ × List (ℕ × ℕ))
              (β := Option ℕ)
              (γ := List (ℕ × ℕ))
              (f := fun (x : List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) => x.2.2)
              (PolyT.snd
                (α := List ℕ × ℕ × Option ℕ × List (ℕ × ℕ))
                (β := ℕ)
                (γ := Option ℕ × List (ℕ × ℕ))
                (f := Prod.snd)
                (PolyT.snd
                  (α := List ℕ × ℕ × Option ℕ × List (ℕ × ℕ))
                  (β := List ℕ)
                  (γ := ℕ × Option ℕ × List (ℕ × ℕ))
                  (f := fun (x : List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) => x)
                  (PolyT.id' (α := List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)))))))
          (PolyT.prodMk
            (α := (List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) × ℕ)
            (β := Option ℕ)
            (γ := List (ℕ × ℕ))
            (f := fun (x : (List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) × ℕ) => none)
            (g := fun (x : (List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) × ℕ) => (x.1.2.1, x.2) :: x.1.2.2.2)
            (PolyT.const (α := (List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) × ℕ) (β := Option ℕ) (none))
            (PolyT.cons'
              (α := (List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) × ℕ)
              (β := ℕ × ℕ)
              (f := fun (x : (List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) × ℕ) => (x.1.2.1, x.2))
              (l := fun (x : (List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) × ℕ) => x.1.2.2.2)
              (PolyT.prodMk
                (α := (List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) × ℕ)
                (β := ℕ)
                (γ := ℕ)
                (f := fun (x : (List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) × ℕ) => x.1.2.1)
                (g := Prod.snd)
                (PolyT.fst
                  (α := (List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) × ℕ)
                  (β := ℕ)
                  (γ := Option ℕ × List (ℕ × ℕ))
                  (f := fun (x : (List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) × ℕ) => x.1.2)
                  (PolyT.snd
                    (α := (List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) × ℕ)
                    (β := List ℕ)
                    (γ := ℕ × Option ℕ × List (ℕ × ℕ))
                    (f := Prod.fst)
                    (PolyT.fst
                      (α := (List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) × ℕ)
                      (β := List ℕ × ℕ × Option ℕ × List (ℕ × ℕ))
                      (γ := ℕ)
                      (f := fun (x : (List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) × ℕ) => x)
                      (PolyT.id' (α := (List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) × ℕ)))))
                (PolyT.snd
                  (α := (List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) × ℕ)
                  (β := List ℕ × ℕ × Option ℕ × List (ℕ × ℕ))
                  (γ := ℕ)
                  (f := fun (x : (List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) × ℕ) => x)
                  (PolyT.id' (α := (List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) × ℕ))))
              (PolyT.snd
                (α := (List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) × ℕ)
                (β := Option ℕ)
                (γ := List (ℕ × ℕ))
                (f := fun (x : (List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) × ℕ) => x.1.2.2)
                (PolyT.snd
                  (α := (List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) × ℕ)
                  (β := ℕ)
                  (γ := Option ℕ × List (ℕ × ℕ))
                  (f := fun (x : (List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) × ℕ) => x.1.2)
                  (PolyT.snd
                    (α := (List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) × ℕ)
                    (β := List ℕ)
                    (γ := ℕ × Option ℕ × List (ℕ × ℕ))
                    (f := Prod.fst)
                    (PolyT.fst
                      (α := (List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) × ℕ)
                      (β := List ℕ × ℕ × Option ℕ × List (ℕ × ℕ))
                      (γ := ℕ)
                      (f := fun (x : (List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) × ℕ) => x)
                      (PolyT.id' (α := (List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) × ℕ))))))))))
    ⟨fun n => n+4,PB.id'.add (PB.const 4),?_⟩
  rintro x ⟨o,rs⟩ a ha
  have al := len_le_of_mem ha
  cases o <;> simp [len_pair,len_cons,len_some,len_none] <;> omega
theorem flat_pure {α β : Type} [Enc α] [Enc β] {f : α → List β} (hf : PolyT f) :
    PolyT (fun l : List α => l.flatMap f) := by
  exact PolyT.flatMap (f:=fun (_ : List α) a => f a) (l:=id)
    (PolyT.comp (g:=Prod.snd) hf (PolyT.snd PolyT.id')) PolyT.id'

theorem emit_poly : PolyT emit := by
  let path := fun p : List ℕ => number p.length ++ p.flatMap number
  have h {α : Type} [Enc α] : PolyT (fun p : List α => number p.length) :=
    PolyT.comp (g:=List.length) number_poly (PolyT.length (l:=id) PolyT.id')
  have hp : PolyT path := PolyT.append (l:=fun p : List ℕ => number p.length)
    (l':=fun p : List ℕ => p.flatMap number) h (flat_pure number_poly)
  exact PolyT.append (l:=fun ps : List (List ℕ) => number ps.length)
    (l':=fun ps : List (List ℕ) => ps.flatMap path) h (flat_pure hp)

theorem decode_poly : PolyT decode := by
  have hr : PolyT readNumber := read_poly
  have ht : PolyT after := after_poly
  have hm : PolyT fun s : List Tok => readNumber s * readNumber s := PolyT.mul hr hr
  have he : PolyT fun s : List Tok => (after s).drop (readNumber s * readNumber s) := PolyT.drop hm ht
  have hs : PolyT fun s : List Tok => parts (after ((after s).drop (readNumber s * readNumber s))) :=
    PolyT.comp (g:=fun s : List Tok => after ((after s).drop (readNumber s * readNumber s))) parts_poly
      (PolyT.comp (g:=fun s : List Tok => (after s).drop (readNumber s * readNumber s)) ht he)
  have hv : PolyT value := (PolyT.ofBits (w:=id) PolyT.id').congr fun l => (value_bval l).symm
  have hv' := PolyT.map (f:=fun (_ : List Tok) l => value l) (PolyT.comp (g:=Prod.snd) hv (PolyT.snd PolyT.id')) hs
  have hc := PolyT.comp (g:=fun s : List Tok => ((parts (after ((after s).drop (readNumber s * readNumber s)))).map value)) collect_poly hv'
  have hd := PolyT.filterMap (f:=fun (_ : List Tok) (o : Tok) => o) (PolyT.snd PolyT.id') (PolyT.take hm ht)
  exact PolyT.prodMk (PolyT.min' hr (PolyT.length (l:=id) PolyT.id')) (PolyT.prodMk hd (PolyT.snd hc))
end ForestModel


namespace ForestModel
open Groundwork
theorem verts_poly : PolyT verts := by
  have unary : Unary (fun g : Data => g.2.1.length) := by
    unfold Unary
    have h : PolyT (fun g : Data => g.2.1.map (fun _ => ())) := by exact (
        PolyT.map
          (α := Data)
          (β := Bool)
          (γ := Unit)
          (f := fun (x : Data) (x_1 : Bool) => ())
          (l := fun (x : Data) => x.2.1)
          (PolyT.const (α := Data × Bool) (β := Unit) (PUnit.unit))
          (PolyT.fst
            (α := Data)
            (β := List Bool)
            (γ := List (ℕ × ℕ))
            (f := Prod.snd)
            (PolyT.snd
              (α := Data)
              (β := ℕ)
              (γ := List Bool × List (ℕ × ℕ))
              (f := fun (x : Data) => x)
              (PolyT.id' (α := Data)))))
    exact h.congr fun g => by simp
  have range := PolyT.range unary
  exact PolyT.take (PolyT.fst PolyT.id') range
theorem edge_poly : PolyT (fun t : Data × ℕ × ℕ => edge t.1 t.2.1 t.2.2) := by unfold edge; exact (
    PolyT.and'
      (α := Data × ℕ × ℕ)
      (f := fun (x : Data × ℕ × ℕ) => decide (x.2.1 < x.1.1) && decide (x.2.2 < x.1.1))
      (g := fun (x : Data × ℕ × ℕ) => x.1.2.1.getD (x.2.1 * x.1.1 + x.2.2) false)
      (PolyT.and'
        (α := Data × ℕ × ℕ)
        (f := fun (x : Data × ℕ × ℕ) => decide (x.2.1 < x.1.1))
        (g := fun (x : Data × ℕ × ℕ) => decide (x.2.2 < x.1.1))
        (PolyT.decide_lt
          (α := Data × ℕ × ℕ)
          (f := fun (x : Data × ℕ × ℕ) => x.2.1)
          (g := fun (x : Data × ℕ × ℕ) => x.1.1)
          (PolyT.fst
            (α := Data × ℕ × ℕ)
            (β := ℕ)
            (γ := ℕ)
            (f := Prod.snd)
            (PolyT.snd
              (α := Data × ℕ × ℕ)
              (β := Data)
              (γ := ℕ × ℕ)
              (f := fun (x : Data × ℕ × ℕ) => x)
              (PolyT.id' (α := Data × ℕ × ℕ))))
          (PolyT.fst
            (α := Data × ℕ × ℕ)
            (β := ℕ)
            (γ := List Bool × List (ℕ × ℕ))
            (f := Prod.fst)
            (PolyT.fst
              (α := Data × ℕ × ℕ)
              (β := ℕ × List Bool × List (ℕ × ℕ))
              (γ := ℕ × ℕ)
              (f := fun (x : Data × ℕ × ℕ) => x)
              (PolyT.id' (α := Data × ℕ × ℕ)))))
        (PolyT.decide_lt
          (α := Data × ℕ × ℕ)
          (f := fun (x : Data × ℕ × ℕ) => x.2.2)
          (g := fun (x : Data × ℕ × ℕ) => x.1.1)
          (PolyT.snd
            (α := Data × ℕ × ℕ)
            (β := ℕ)
            (γ := ℕ)
            (f := Prod.snd)
            (PolyT.snd
              (α := Data × ℕ × ℕ)
              (β := Data)
              (γ := ℕ × ℕ)
              (f := fun (x : Data × ℕ × ℕ) => x)
              (PolyT.id' (α := Data × ℕ × ℕ))))
          (PolyT.fst
            (α := Data × ℕ × ℕ)
            (β := ℕ)
            (γ := List Bool × List (ℕ × ℕ))
            (f := Prod.fst)
            (PolyT.fst
              (α := Data × ℕ × ℕ)
              (β := ℕ × List Bool × List (ℕ × ℕ))
              (γ := ℕ × ℕ)
              (f := fun (x : Data × ℕ × ℕ) => x)
              (PolyT.id' (α := Data × ℕ × ℕ))))))
      (PolyT.getD
        (α := Data × ℕ × ℕ)
        (β := Bool)
        (n := fun (x : Data × ℕ × ℕ) => x.2.1 * x.1.1 + x.2.2)
        (l := fun (x : Data × ℕ × ℕ) => x.1.2.1)
        (d := fun (x : Data × ℕ × ℕ) => false)
        (PolyT.fst
          (α := Data × ℕ × ℕ)
          (β := List Bool)
          (γ := List (ℕ × ℕ))
          (f := fun (x : Data × ℕ × ℕ) => x.1.2)
          (PolyT.snd
            (α := Data × ℕ × ℕ)
            (β := ℕ)
            (γ := List Bool × List (ℕ × ℕ))
            (f := Prod.fst)
            (PolyT.fst
              (α := Data × ℕ × ℕ)
              (β := ℕ × List Bool × List (ℕ × ℕ))
              (γ := ℕ × ℕ)
              (f := fun (x : Data × ℕ × ℕ) => x)
              (PolyT.id' (α := Data × ℕ × ℕ)))))
        (PolyT.add
          (α := Data × ℕ × ℕ)
          (f := fun (x : Data × ℕ × ℕ) => x.2.1 * x.1.1)
          (g := fun (x : Data × ℕ × ℕ) => x.2.2)
          (PolyT.mul
            (α := Data × ℕ × ℕ)
            (f := fun (x : Data × ℕ × ℕ) => x.2.1)
            (g := fun (x : Data × ℕ × ℕ) => x.1.1)
            (PolyT.fst
              (α := Data × ℕ × ℕ)
              (β := ℕ)
              (γ := ℕ)
              (f := Prod.snd)
              (PolyT.snd
                (α := Data × ℕ × ℕ)
                (β := Data)
                (γ := ℕ × ℕ)
                (f := fun (x : Data × ℕ × ℕ) => x)
                (PolyT.id' (α := Data × ℕ × ℕ))))
            (PolyT.fst
              (α := Data × ℕ × ℕ)
              (β := ℕ)
              (γ := List Bool × List (ℕ × ℕ))
              (f := Prod.fst)
              (PolyT.fst
                (α := Data × ℕ × ℕ)
                (β := ℕ × List Bool × List (ℕ × ℕ))
                (γ := ℕ × ℕ)
                (f := fun (x : Data × ℕ × ℕ) => x)
                (PolyT.id' (α := Data × ℕ × ℕ)))))
          (PolyT.snd
            (α := Data × ℕ × ℕ)
            (β := ℕ)
            (γ := ℕ)
            (f := Prod.snd)
            (PolyT.snd
              (α := Data × ℕ × ℕ)
              (β := Data)
              (γ := ℕ × ℕ)
              (f := fun (x : Data × ℕ × ℕ) => x)
              (PolyT.id' (α := Data × ℕ × ℕ)))))
        (PolyT.const (α := Data × ℕ × ℕ) (β := Bool) (false))))
theorem one_poly : PolyT (fun t : Data × List ℕ × ℕ => oneLater t.1 t.2.1 t.2.2) := by
  have h := edge_poly
  unfold oneLater
  exact (
      PolyT.all
        (α := Data × List ℕ × ℕ)
        (β := ℕ)
        (f := fun (x : Data × List ℕ × ℕ) (a : ℕ) => x.2.1.all fun (b : ℕ) => !edge x.1 x.2.2 a || !edge x.1 x.2.2 b || a == b)
        (l := fun (x : Data × List ℕ × ℕ) => x.2.1)
        (PolyT.all
          (α := (Data × List ℕ × ℕ) × ℕ)
          (β := ℕ)
          (f := fun (x : (Data × List ℕ × ℕ) × ℕ) (b : ℕ) => !edge x.1.1 x.1.2.2 x.2 || !edge x.1.1 x.1.2.2 b || x.2 == b)
          (l := fun (x : (Data × List ℕ × ℕ) × ℕ) => x.1.2.1)
          (PolyT.or'
            (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)
            (f := fun (x : ((Data × List ℕ × ℕ) × ℕ) × ℕ) => !edge x.1.1.1 x.1.1.2.2 x.1.2 || !edge x.1.1.1 x.1.1.2.2 x.2)
            (g := fun (x : ((Data × List ℕ × ℕ) × ℕ) × ℕ) => x.1.2 == x.2)
            (PolyT.or'
              (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)
              (f := fun (x : ((Data × List ℕ × ℕ) × ℕ) × ℕ) => !edge x.1.1.1 x.1.1.2.2 x.1.2)
              (g := fun (x : ((Data × List ℕ × ℕ) × ℕ) × ℕ) => !edge x.1.1.1 x.1.1.2.2 x.2)
              (PolyT.not'
                (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)
                (f := fun (x : ((Data × List ℕ × ℕ) × ℕ) × ℕ) => edge x.1.1.1 x.1.1.2.2 x.1.2)
                (PolyT.comp
                  (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)
                  (β := Data × ℕ × ℕ)
                  (γ := Bool)
                  (f := fun (x0x1x2 : Data × ℕ × ℕ) => edge x0x1x2.1 x0x1x2.2.1 x0x1x2.2.2)
                  (g := fun (x : ((Data × List ℕ × ℕ) × ℕ) × ℕ) => (x.1.1.1, x.1.1.2.2, x.1.2))
                  (h)
                  (PolyT.prodMk
                    (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)
                    (β := Data)
                    (γ := ℕ × ℕ)
                    (f := fun (x : ((Data × List ℕ × ℕ) × ℕ) × ℕ) => x.1.1.1)
                    (g := fun (x : ((Data × List ℕ × ℕ) × ℕ) × ℕ) => (x.1.1.2.2, x.1.2))
                    (PolyT.fst
                      (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)
                      (β := Data)
                      (γ := List ℕ × ℕ)
                      (f := fun (x : ((Data × List ℕ × ℕ) × ℕ) × ℕ) => x.1.1)
                      (PolyT.fst
                        (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)
                        (β := Data × List ℕ × ℕ)
                        (γ := ℕ)
                        (f := Prod.fst)
                        (PolyT.fst
                          (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)
                          (β := (Data × List ℕ × ℕ) × ℕ)
                          (γ := ℕ)
                          (f := fun (x : ((Data × List ℕ × ℕ) × ℕ) × ℕ) => x)
                          (PolyT.id' (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)))))
                    (PolyT.prodMk
                      (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)
                      (β := ℕ)
                      (γ := ℕ)
                      (f := fun (x : ((Data × List ℕ × ℕ) × ℕ) × ℕ) => x.1.1.2.2)
                      (g := fun (x : ((Data × List ℕ × ℕ) × ℕ) × ℕ) => x.1.2)
                      (PolyT.snd
                        (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)
                        (β := List ℕ)
                        (γ := ℕ)
                        (f := fun (x : ((Data × List ℕ × ℕ) × ℕ) × ℕ) => x.1.1.2)
                        (PolyT.snd
                          (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)
                          (β := Data)
                          (γ := List ℕ × ℕ)
                          (f := fun (x : ((Data × List ℕ × ℕ) × ℕ) × ℕ) => x.1.1)
                          (PolyT.fst
                            (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)
                            (β := Data × List ℕ × ℕ)
                            (γ := ℕ)
                            (f := Prod.fst)
                            (PolyT.fst
                              (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)
                              (β := (Data × List ℕ × ℕ) × ℕ)
                              (γ := ℕ)
                              (f := fun (x : ((Data × List ℕ × ℕ) × ℕ) × ℕ) => x)
                              (PolyT.id' (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ))))))
                      (PolyT.snd
                        (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)
                        (β := Data × List ℕ × ℕ)
                        (γ := ℕ)
                        (f := Prod.fst)
                        (PolyT.fst
                          (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)
                          (β := (Data × List ℕ × ℕ) × ℕ)
                          (γ := ℕ)
                          (f := fun (x : ((Data × List ℕ × ℕ) × ℕ) × ℕ) => x)
                          (PolyT.id' (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ))))))))
              (PolyT.not'
                (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)
                (f := fun (x : ((Data × List ℕ × ℕ) × ℕ) × ℕ) => edge x.1.1.1 x.1.1.2.2 x.2)
                (PolyT.comp
                  (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)
                  (β := Data × ℕ × ℕ)
                  (γ := Bool)
                  (f := fun (x0x1x2 : Data × ℕ × ℕ) => edge x0x1x2.1 x0x1x2.2.1 x0x1x2.2.2)
                  (g := fun (x : ((Data × List ℕ × ℕ) × ℕ) × ℕ) => (x.1.1.1, x.1.1.2.2, x.2))
                  (h)
                  (PolyT.prodMk
                    (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)
                    (β := Data)
                    (γ := ℕ × ℕ)
                    (f := fun (x : ((Data × List ℕ × ℕ) × ℕ) × ℕ) => x.1.1.1)
                    (g := fun (x : ((Data × List ℕ × ℕ) × ℕ) × ℕ) => (x.1.1.2.2, x.2))
                    (PolyT.fst
                      (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)
                      (β := Data)
                      (γ := List ℕ × ℕ)
                      (f := fun (x : ((Data × List ℕ × ℕ) × ℕ) × ℕ) => x.1.1)
                      (PolyT.fst
                        (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)
                        (β := Data × List ℕ × ℕ)
                        (γ := ℕ)
                        (f := Prod.fst)
                        (PolyT.fst
                          (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)
                          (β := (Data × List ℕ × ℕ) × ℕ)
                          (γ := ℕ)
                          (f := fun (x : ((Data × List ℕ × ℕ) × ℕ) × ℕ) => x)
                          (PolyT.id' (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)))))
                    (PolyT.prodMk
                      (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)
                      (β := ℕ)
                      (γ := ℕ)
                      (f := fun (x : ((Data × List ℕ × ℕ) × ℕ) × ℕ) => x.1.1.2.2)
                      (g := Prod.snd)
                      (PolyT.snd
                        (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)
                        (β := List ℕ)
                        (γ := ℕ)
                        (f := fun (x : ((Data × List ℕ × ℕ) × ℕ) × ℕ) => x.1.1.2)
                        (PolyT.snd
                          (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)
                          (β := Data)
                          (γ := List ℕ × ℕ)
                          (f := fun (x : ((Data × List ℕ × ℕ) × ℕ) × ℕ) => x.1.1)
                          (PolyT.fst
                            (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)
                            (β := Data × List ℕ × ℕ)
                            (γ := ℕ)
                            (f := Prod.fst)
                            (PolyT.fst
                              (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)
                              (β := (Data × List ℕ × ℕ) × ℕ)
                              (γ := ℕ)
                              (f := fun (x : ((Data × List ℕ × ℕ) × ℕ) × ℕ) => x)
                              (PolyT.id' (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ))))))
                      (PolyT.snd
                        (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)
                        (β := (Data × List ℕ × ℕ) × ℕ)
                        (γ := ℕ)
                        (f := fun (x : ((Data × List ℕ × ℕ) × ℕ) × ℕ) => x)
                        (PolyT.id' (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ))))))))
            (PolyT.beq'
              (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)
              (β := ℕ)
              (f := fun (x : ((Data × List ℕ × ℕ) × ℕ) × ℕ) => x.1.2)
              (g := Prod.snd)
              (PolyT.snd
                (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)
                (β := Data × List ℕ × ℕ)
                (γ := ℕ)
                (f := Prod.fst)
                (PolyT.fst
                  (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)
                  (β := (Data × List ℕ × ℕ) × ℕ)
                  (γ := ℕ)
                  (f := fun (x : ((Data × List ℕ × ℕ) × ℕ) × ℕ) => x)
                  (PolyT.id' (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ))))
              (PolyT.snd
                (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)
                (β := (Data × List ℕ × ℕ) × ℕ)
                (γ := ℕ)
                (f := fun (x : ((Data × List ℕ × ℕ) × ℕ) × ℕ) => x)
                (PolyT.id' (α := ((Data × List ℕ × ℕ) × ℕ) × ℕ)))))
          (PolyT.fst
            (α := (Data × List ℕ × ℕ) × ℕ)
            (β := List ℕ)
            (γ := ℕ)
            (f := fun (x : (Data × List ℕ × ℕ) × ℕ) => x.1.2)
            (PolyT.snd
              (α := (Data × List ℕ × ℕ) × ℕ)
              (β := Data)
              (γ := List ℕ × ℕ)
              (f := Prod.fst)
              (PolyT.fst
                (α := (Data × List ℕ × ℕ) × ℕ)
                (β := Data × List ℕ × ℕ)
                (γ := ℕ)
                (f := fun (x : (Data × List ℕ × ℕ) × ℕ) => x)
                (PolyT.id' (α := (Data × List ℕ × ℕ) × ℕ))))))
        (PolyT.fst
          (α := Data × List ℕ × ℕ)
          (β := List ℕ)
          (γ := ℕ)
          (f := Prod.snd)
          (PolyT.snd
            (α := Data × List ℕ × ℕ)
            (β := Data)
            (γ := List ℕ × ℕ)
            (f := fun (x : Data × List ℕ × ℕ) => x)
            (PolyT.id' (α := Data × List ℕ × ℕ)))))
theorem least_poly : PolyT (fun t : Data × List ℕ => least t.1 t.2) := by
  unfold least
  refine PolyT.foldr_add (g:=fun (_ : Data × List ℕ) (v a : ℕ) => min v a)
    (PolyT.snd PolyT.id') (PolyT.fst (PolyT.fst PolyT.id')) (by exact (
        PolyT.min'
          (α := (Data × List ℕ) × ℕ × ℕ)
          (f := fun (x : (Data × List ℕ) × ℕ × ℕ) => x.2.1)
          (g := fun (x : (Data × List ℕ) × ℕ × ℕ) => x.2.2)
          (PolyT.fst
            (α := (Data × List ℕ) × ℕ × ℕ)
            (β := ℕ)
            (γ := ℕ)
            (f := Prod.snd)
            (PolyT.snd
              (α := (Data × List ℕ) × ℕ × ℕ)
              (β := Data × List ℕ)
              (γ := ℕ × ℕ)
              (f := fun (x : (Data × List ℕ) × ℕ × ℕ) => x)
              (PolyT.id' (α := (Data × List ℕ) × ℕ × ℕ))))
          (PolyT.snd
            (α := (Data × List ℕ) × ℕ × ℕ)
            (β := ℕ)
            (γ := ℕ)
            (f := Prod.snd)
            (PolyT.snd
              (α := (Data × List ℕ) × ℕ × ℕ)
              (β := Data × List ℕ)
              (γ := ℕ × ℕ)
              (f := fun (x : (Data × List ℕ) × ℕ × ℕ) => x)
              (PolyT.id' (α := (Data × List ℕ) × ℕ × ℕ)))))) ⟨fun _ => 0,PB.const 0,?_⟩
  intro x a v hv; simpa using len_nat_mono (Nat.min_le_right v a)
theorem choose_poly : PolyT (fun p : Data × List ℕ => chooseV p.1 p.2) := by
  have one := one_poly
  have leaves : PolyT (fun p : Data × List ℕ => p.2.filter (oneLater p.1 p.2)) :=
    PolyT.filter (f:=fun (p : Data × List ℕ) a => oneLater p.1 p.2 a)
      (PolyT.comp (g:=fun t : (Data×List ℕ)×ℕ => (t.1.1,t.1.2,t.2)) one (by exact (
          PolyT.prodMk
            (α := (Data × List ℕ) × ℕ)
            (β := Data)
            (γ := List ℕ × ℕ)
            (f := fun (x : (Data × List ℕ) × ℕ) => x.1.1)
            (g := fun (x : (Data × List ℕ) × ℕ) => (x.1.2, x.2))
            (PolyT.fst
              (α := (Data × List ℕ) × ℕ)
              (β := Data)
              (γ := List ℕ)
              (f := Prod.fst)
              (PolyT.fst
                (α := (Data × List ℕ) × ℕ)
                (β := Data × List ℕ)
                (γ := ℕ)
                (f := fun (x : (Data × List ℕ) × ℕ) => x)
                (PolyT.id' (α := (Data × List ℕ) × ℕ))))
            (PolyT.prodMk
              (α := (Data × List ℕ) × ℕ)
              (β := List ℕ)
              (γ := ℕ)
              (f := fun (x : (Data × List ℕ) × ℕ) => x.1.2)
              (g := Prod.snd)
              (PolyT.snd
                (α := (Data × List ℕ) × ℕ)
                (β := Data)
                (γ := List ℕ)
                (f := Prod.fst)
                (PolyT.fst
                  (α := (Data × List ℕ) × ℕ)
                  (β := Data × List ℕ)
                  (γ := ℕ)
                  (f := fun (x : (Data × List ℕ) × ℕ) => x)
                  (PolyT.id' (α := (Data × List ℕ) × ℕ))))
              (PolyT.snd
                (α := (Data × List ℕ) × ℕ)
                (β := Data × List ℕ)
                (γ := ℕ)
                (f := fun (x : (Data × List ℕ) × ℕ) => x)
                (PolyT.id' (α := (Data × List ℕ) × ℕ))))))) (by exact (
                    PolyT.snd
                      (α := Data × List ℕ)
                      (β := Data)
                      (γ := List ℕ)
                      (f := fun (x : Data × List ℕ) => x)
                      (PolyT.id' (α := Data × List ℕ))))
  unfold chooseV
  apply PolyT.comp (f:=fun t : Data×List ℕ => least t.1 t.2)
    (g:=fun p : Data×List ℕ => (p.1, if (p.2.filter (oneLater p.1 p.2)).isEmpty then p.2 else (p.2.filter (oneLater p.1 p.2)))) least_poly
  exact (
      PolyT.prodMk
        (α := Data × List ℕ)
        (β := Data)
        (γ := List ℕ)
        (f := Prod.fst)
        (g := fun (x : Data × List ℕ) => if (List.filter (oneLater x.1 x.2) x.2).isEmpty = true then x.2 else List.filter (oneLater x.1 x.2) x.2)
        (PolyT.fst
          (α := Data × List ℕ)
          (β := Data)
          (γ := List ℕ)
          (f := fun (x : Data × List ℕ) => x)
          (PolyT.id' (α := Data × List ℕ)))
        (PolyT.ite'
          (α := Data × List ℕ)
          (β := List ℕ)
          (c := fun (x : Data × List ℕ) => (List.filter (oneLater x.1 x.2) x.2).isEmpty = true)
          (f := Prod.snd)
          (g := fun (x : Data × List ℕ) => List.filter (oneLater x.1 x.2) x.2)
          (PolyT.decide_eq_true
            (α := Data × List ℕ)
            (f := fun (x : Data × List ℕ) => (List.filter (oneLater x.1 x.2) x.2).isEmpty)
            (PolyT.isEmpty
              (α := Data × List ℕ)
              (β := ℕ)
              (l := fun (x : Data × List ℕ) => List.filter (oneLater x.1 x.2) x.2)
              (PolyT.filter
                (α := Data × List ℕ)
                (β := ℕ)
                (f := fun (x : Data × List ℕ) => oneLater x.1 x.2)
                (l := Prod.snd)
                (PolyT.comp
                  (α := (Data × List ℕ) × ℕ)
                  (β := Data × List ℕ × ℕ)
                  (γ := Bool)
                  (f := fun (p0p1p2 : Data × List ℕ × ℕ) => oneLater p0p1p2.1 p0p1p2.2.1 p0p1p2.2.2)
                  (g := fun (p : (Data × List ℕ) × ℕ) => (p.1.1, p.1.2, p.2))
                  (one)
                  (PolyT.prodMk
                    (α := (Data × List ℕ) × ℕ)
                    (β := Data)
                    (γ := List ℕ × ℕ)
                    (f := fun (x : (Data × List ℕ) × ℕ) => x.1.1)
                    (g := fun (x : (Data × List ℕ) × ℕ) => (x.1.2, x.2))
                    (PolyT.fst
                      (α := (Data × List ℕ) × ℕ)
                      (β := Data)
                      (γ := List ℕ)
                      (f := Prod.fst)
                      (PolyT.fst
                        (α := (Data × List ℕ) × ℕ)
                        (β := Data × List ℕ)
                        (γ := ℕ)
                        (f := fun (x : (Data × List ℕ) × ℕ) => x)
                        (PolyT.id' (α := (Data × List ℕ) × ℕ))))
                    (PolyT.prodMk
                      (α := (Data × List ℕ) × ℕ)
                      (β := List ℕ)
                      (γ := ℕ)
                      (f := fun (x : (Data × List ℕ) × ℕ) => x.1.2)
                      (g := Prod.snd)
                      (PolyT.snd
                        (α := (Data × List ℕ) × ℕ)
                        (β := Data)
                        (γ := List ℕ)
                        (f := Prod.fst)
                        (PolyT.fst
                          (α := (Data × List ℕ) × ℕ)
                          (β := Data × List ℕ)
                          (γ := ℕ)
                          (f := fun (x : (Data × List ℕ) × ℕ) => x)
                          (PolyT.id' (α := (Data × List ℕ) × ℕ))))
                      (PolyT.snd
                        (α := (Data × List ℕ) × ℕ)
                        (β := Data × List ℕ)
                        (γ := ℕ)
                        (f := fun (x : (Data × List ℕ) × ℕ) => x)
                        (PolyT.id' (α := (Data × List ℕ) × ℕ))))))
                (PolyT.snd
                  (α := Data × List ℕ)
                  (β := Data)
                  (γ := List ℕ)
                  (f := fun (x : Data × List ℕ) => x)
                  (PolyT.id' (α := Data × List ℕ))))))
          (PolyT.snd
            (α := Data × List ℕ)
            (β := Data)
            (γ := List ℕ)
            (f := fun (x : Data × List ℕ) => x)
            (PolyT.id' (α := Data × List ℕ)))
          (PolyT.filter
            (α := Data × List ℕ)
            (β := ℕ)
            (f := fun (x : Data × List ℕ) => oneLater x.1 x.2)
            (l := Prod.snd)
            (PolyT.comp
              (α := (Data × List ℕ) × ℕ)
              (β := Data × List ℕ × ℕ)
              (γ := Bool)
              (f := fun (p0p1p2 : Data × List ℕ × ℕ) => oneLater p0p1p2.1 p0p1p2.2.1 p0p1p2.2.2)
              (g := fun (p : (Data × List ℕ) × ℕ) => (p.1.1, p.1.2, p.2))
              (one)
              (PolyT.prodMk
                (α := (Data × List ℕ) × ℕ)
                (β := Data)
                (γ := List ℕ × ℕ)
                (f := fun (x : (Data × List ℕ) × ℕ) => x.1.1)
                (g := fun (x : (Data × List ℕ) × ℕ) => (x.1.2, x.2))
                (PolyT.fst
                  (α := (Data × List ℕ) × ℕ)
                  (β := Data)
                  (γ := List ℕ)
                  (f := Prod.fst)
                  (PolyT.fst
                    (α := (Data × List ℕ) × ℕ)
                    (β := Data × List ℕ)
                    (γ := ℕ)
                    (f := fun (x : (Data × List ℕ) × ℕ) => x)
                    (PolyT.id' (α := (Data × List ℕ) × ℕ))))
                (PolyT.prodMk
                  (α := (Data × List ℕ) × ℕ)
                  (β := List ℕ)
                  (γ := ℕ)
                  (f := fun (x : (Data × List ℕ) × ℕ) => x.1.2)
                  (g := Prod.snd)
                  (PolyT.snd
                    (α := (Data × List ℕ) × ℕ)
                    (β := Data)
                    (γ := List ℕ)
                    (f := Prod.fst)
                    (PolyT.fst
                      (α := (Data × List ℕ) × ℕ)
                      (β := Data × List ℕ)
                      (γ := ℕ)
                      (f := fun (x : (Data × List ℕ) × ℕ) => x)
                      (PolyT.id' (α := (Data × List ℕ) × ℕ))))
                  (PolyT.snd
                    (α := (Data × List ℕ) × ℕ)
                    (β := Data × List ℕ)
                    (γ := ℕ)
                    (f := fun (x : (Data × List ℕ) × ℕ) => x)
                    (PolyT.id' (α := (Data × List ℕ) × ℕ))))))
            (PolyT.snd
              (α := Data × List ℕ)
              (β := Data)
              (γ := List ℕ)
              (f := fun (x : Data × List ℕ) => x)
              (PolyT.id' (α := Data × List ℕ))))))
theorem step_poly : PolyT (fun t : Data × PeelState => peelStep t.1 t.2) := by
  have ch : PolyT (fun t : Data × PeelState => chooseV t.1 t.2.1) :=
    PolyT.comp (g:=fun t : Data × PeelState => (t.1,t.2.1)) choose_poly (by exact (
        PolyT.prodMk
          (α := Data × PeelState)
          (β := Data)
          (γ := List ℕ)
          (f := Prod.fst)
          (g := fun (x : Data × PeelState) => x.2.1)
          (PolyT.fst
            (α := Data × PeelState)
            (β := Data)
            (γ := PeelState)
            (f := fun (x : Data × PeelState) => x)
            (PolyT.id' (α := Data × PeelState)))
          (PolyT.fst
            (α := Data × PeelState)
            (β := List ℕ)
            (γ := List ℕ)
            (f := Prod.snd)
            (PolyT.snd
              (α := Data × PeelState)
              (β := Data)
              (γ := List ℕ × List ℕ)
              (f := fun (x : Data × PeelState) => x)
              (PolyT.id' (α := Data × PeelState))))))
  unfold peelStep
  exact (
      PolyT.ite'
        (α := Data × PeelState)
        (β := PeelState)
        (c := fun (x : Data × PeelState) => x.2.1.isEmpty = true)
        (f := Prod.snd)
        (g := fun (x : Data × PeelState) =>
          have v := chooseV x.1 x.2.1;
          (List.filter (fun (w : ℕ) => w != v) x.2.1, v :: x.2.2))
        (PolyT.decide_eq_true
          (α := Data × PeelState)
          (f := fun (x : Data × PeelState) => x.2.1.isEmpty)
          (PolyT.isEmpty
            (α := Data × PeelState)
            (β := ℕ)
            (l := fun (x : Data × PeelState) => x.2.1)
            (PolyT.fst
              (α := Data × PeelState)
              (β := List ℕ)
              (γ := List ℕ)
              (f := Prod.snd)
              (PolyT.snd
                (α := Data × PeelState)
                (β := Data)
                (γ := List ℕ × List ℕ)
                (f := fun (x : Data × PeelState) => x)
                (PolyT.id' (α := Data × PeelState))))))
        (PolyT.snd
          (α := Data × PeelState)
          (β := Data)
          (γ := PeelState)
          (f := fun (x : Data × PeelState) => x)
          (PolyT.id' (α := Data × PeelState)))
        (PolyT.comp
          (α := Data × PeelState)
          (β := (Data × PeelState) × ℕ)
          (γ := List ℕ × List ℕ)
          (f := fun (xv : (Data × PeelState) × ℕ) => (List.filter (fun (w : ℕ) => w != xv.2) xv.1.2.1, xv.2 :: xv.1.2.2))
          (g := fun (x : Data × PeelState) => (x, chooseV x.1 x.2.1))
          (PolyT.prodMk
            (α := (Data × PeelState) × ℕ)
            (β := List ℕ)
            (γ := List ℕ)
            (f := fun (x : (Data × PeelState) × ℕ) => List.filter (fun (w : ℕ) => w != x.2) x.1.2.1)
            (g := fun (x : (Data × PeelState) × ℕ) => x.2 :: x.1.2.2)
            (PolyT.filter
              (α := (Data × PeelState) × ℕ)
              (β := ℕ)
              (f := fun (x : (Data × PeelState) × ℕ) (w : ℕ) => w != x.2)
              (l := fun (x : (Data × PeelState) × ℕ) => x.1.2.1)
              (PolyT.bne'
                (α := ((Data × PeelState) × ℕ) × ℕ)
                (β := ℕ)
                (f := Prod.snd)
                (g := fun (x : ((Data × PeelState) × ℕ) × ℕ) => x.1.2)
                (PolyT.snd
                  (α := ((Data × PeelState) × ℕ) × ℕ)
                  (β := (Data × PeelState) × ℕ)
                  (γ := ℕ)
                  (f := fun (x : ((Data × PeelState) × ℕ) × ℕ) => x)
                  (PolyT.id' (α := ((Data × PeelState) × ℕ) × ℕ)))
                (PolyT.snd
                  (α := ((Data × PeelState) × ℕ) × ℕ)
                  (β := Data × PeelState)
                  (γ := ℕ)
                  (f := Prod.fst)
                  (PolyT.fst
                    (α := ((Data × PeelState) × ℕ) × ℕ)
                    (β := (Data × PeelState) × ℕ)
                    (γ := ℕ)
                    (f := fun (x : ((Data × PeelState) × ℕ) × ℕ) => x)
                    (PolyT.id' (α := ((Data × PeelState) × ℕ) × ℕ)))))
              (PolyT.fst
                (α := (Data × PeelState) × ℕ)
                (β := List ℕ)
                (γ := List ℕ)
                (f := fun (x : (Data × PeelState) × ℕ) => x.1.2)
                (PolyT.snd
                  (α := (Data × PeelState) × ℕ)
                  (β := Data)
                  (γ := List ℕ × List ℕ)
                  (f := Prod.fst)
                  (PolyT.fst
                    (α := (Data × PeelState) × ℕ)
                    (β := Data × List ℕ × List ℕ)
                    (γ := ℕ)
                    (f := fun (x : (Data × PeelState) × ℕ) => x)
                    (PolyT.id' (α := (Data × PeelState) × ℕ))))))
            (PolyT.cons'
              (α := (Data × PeelState) × ℕ)
              (β := ℕ)
              (f := Prod.snd)
              (l := fun (x : (Data × PeelState) × ℕ) => x.1.2.2)
              (PolyT.snd
                (α := (Data × PeelState) × ℕ)
                (β := Data × PeelState)
                (γ := ℕ)
                (f := fun (x : (Data × PeelState) × ℕ) => x)
                (PolyT.id' (α := (Data × PeelState) × ℕ)))
              (PolyT.snd
                (α := (Data × PeelState) × ℕ)
                (β := List ℕ)
                (γ := List ℕ)
                (f := fun (x : (Data × PeelState) × ℕ) => x.1.2)
                (PolyT.snd
                  (α := (Data × PeelState) × ℕ)
                  (β := Data)
                  (γ := List ℕ × List ℕ)
                  (f := Prod.fst)
                  (PolyT.fst
                    (α := (Data × PeelState) × ℕ)
                    (β := Data × List ℕ × List ℕ)
                    (γ := ℕ)
                    (f := fun (x : (Data × PeelState) × ℕ) => x)
                    (PolyT.id' (α := (Data × PeelState) × ℕ)))))))
          (PolyT.prodMk
            (α := Data × PeelState)
            (β := Data × PeelState)
            (γ := ℕ)
            (f := fun (x : Data × PeelState) => x)
            (g := fun (x : Data × PeelState) => chooseV x.1 x.2.1)
            (PolyT.id' (α := Data × PeelState))
            (ch))))
theorem len_filter' {α : Type} [Enc α] (p : α → Bool) (l : List α) : len (l.filter p) ≤ len l := by
  induction l with
  | nil => rfl
  | cons a r ih => cases h : p a <;> simp [h,len_cons] <;> omega
theorem order_poly : PolyT order := by
  have state : PolyT (fun g : Data => (verts g).foldl (fun p _ => peelStep g p) (verts g,[])) := by
    refine PolyT.foldl_add (g:=fun (g : Data) (p : PeelState) (_ : ℕ) => peelStep g p)
      verts_poly (PolyT.prodMk verts_poly (PolyT.const []))
      (PolyT.comp (g:=fun t : Data×PeelState×ℕ => (t.1,t.2.1)) step_poly (by exact (
          PolyT.prodMk
            (α := Data × PeelState × ℕ)
            (β := Data)
            (γ := PeelState)
            (f := Prod.fst)
            (g := fun (x : Data × PeelState × ℕ) => x.2.1)
            (PolyT.fst
              (α := Data × PeelState × ℕ)
              (β := Data)
              (γ := PeelState × ℕ)
              (f := fun (x : Data × PeelState × ℕ) => x)
              (PolyT.id' (α := Data × PeelState × ℕ)))
            (PolyT.fst
              (α := Data × PeelState × ℕ)
              (β := PeelState)
              (γ := ℕ)
              (f := Prod.snd)
              (PolyT.snd
                (α := Data × PeelState × ℕ)
                (β := Data)
                (γ := PeelState × ℕ)
                (f := fun (x : Data × PeelState × ℕ) => x)
                (PolyT.id' (α := Data × PeelState × ℕ)))))))
      ⟨fun n => n+2,PB.id'.add (PB.const 2),?_⟩
    intro g p e he
    unfold peelStep
    split
    · omega
    · have bound := len_nat_mono (choose_le g p.1)
      have smaller := len_filter' (fun w => w != chooseV g p.1) p.1
      have glen : len g = len g.1 + len g.2 + 2 := len_pair _ _
      have plen : len p = len p.1 + len p.2 + 2 := len_pair _ _
      simp only [len_pair,len_cons]; omega
  exact PolyT.reverse (PolyT.snd state)
end ForestModel


namespace ForestModel
open Groundwork
theorem height_poly : PolyT (fun p : Data × ℕ => height p.1 p.2) := by
  have ho : PolyT (fun p : Data × ℕ => order p.1) := PolyT.comp order_poly (PolyT.fst PolyT.id')
  unfold height; exact (
      PolyT.ite'
        (α := Data × ℕ)
        (β := ℕ)
        (c := fun (x : Data × ℕ) => x.2 < x.1.1)
        (f := fun (x : Data × ℕ) => List.idxOf x.2 (order x.1))
        (g := fun (x : Data × ℕ) => (order x.1).length + x.2)
        (PolyT.decide_lt
          (α := Data × ℕ)
          (f := Prod.snd)
          (g := fun (x : Data × ℕ) => x.1.1)
          (PolyT.snd
            (α := Data × ℕ)
            (β := Data)
            (γ := ℕ)
            (f := fun (x : Data × ℕ) => x)
            (PolyT.id' (α := Data × ℕ)))
          (PolyT.fst
            (α := Data × ℕ)
            (β := ℕ)
            (γ := List Bool × List (ℕ × ℕ))
            (f := Prod.fst)
            (PolyT.fst
              (α := Data × ℕ)
              (β := ℕ × List Bool × List (ℕ × ℕ))
              (γ := ℕ)
              (f := fun (x : Data × ℕ) => x)
              (PolyT.id' (α := Data × ℕ)))))
        (PolyT.idxOf
          (α := Data × ℕ)
          (β := ℕ)
          (l := fun (x : Data × ℕ) => order x.1)
          (b := Prod.snd)
          (PolyT.snd
            (α := Data × ℕ)
            (β := Data)
            (γ := ℕ)
            (f := fun (x : Data × ℕ) => x)
            (PolyT.id' (α := Data × ℕ)))
          (ho))
        (PolyT.add
          (α := Data × ℕ)
          (f := fun (x : Data × ℕ) => (order x.1).length)
          (g := Prod.snd)
          (PolyT.length (α := Data × ℕ) (β := ℕ) (l := fun (x : Data × ℕ) => order x.1) (ho))
          (PolyT.snd
            (α := Data × ℕ)
            (β := Data)
            (γ := ℕ)
            (f := fun (x : Data × ℕ) => x)
            (PolyT.id' (α := Data × ℕ)))))
theorem forward_poly : PolyT (fun p : Data × ℕ => forwardVs p.1 p.2) := by
  have he := edge_poly
  have hr := height_poly
  have verts' := verts_poly
  unfold forwardVs; exact (
      PolyT.filter
        (α := Data × ℕ)
        (β := ℕ)
        (f := fun (x : Data × ℕ) (v : ℕ) => edge x.1 x.2 v && decide (height x.1 x.2 < height x.1 v))
        (l := fun (x : Data × ℕ) => verts x.1)
        (PolyT.and'
          (α := (Data × ℕ) × ℕ)
          (f := fun (x : (Data × ℕ) × ℕ) => edge x.1.1 x.1.2 x.2)
          (g := fun (x : (Data × ℕ) × ℕ) => decide (height x.1.1 x.1.2 < height x.1.1 x.2))
          (PolyT.comp
            (α := (Data × ℕ) × ℕ)
            (β := Data × ℕ × ℕ)
            (γ := Bool)
            (f := fun (x0x1x2 : Data × ℕ × ℕ) => edge x0x1x2.1 x0x1x2.2.1 x0x1x2.2.2)
            (g := fun (x : (Data × ℕ) × ℕ) => (x.1.1, x.1.2, x.2))
            (he)
            (PolyT.prodMk
              (α := (Data × ℕ) × ℕ)
              (β := Data)
              (γ := ℕ × ℕ)
              (f := fun (x : (Data × ℕ) × ℕ) => x.1.1)
              (g := fun (x : (Data × ℕ) × ℕ) => (x.1.2, x.2))
              (PolyT.fst
                (α := (Data × ℕ) × ℕ)
                (β := Data)
                (γ := ℕ)
                (f := Prod.fst)
                (PolyT.fst
                  (α := (Data × ℕ) × ℕ)
                  (β := Data × ℕ)
                  (γ := ℕ)
                  (f := fun (x : (Data × ℕ) × ℕ) => x)
                  (PolyT.id' (α := (Data × ℕ) × ℕ))))
              (PolyT.prodMk
                (α := (Data × ℕ) × ℕ)
                (β := ℕ)
                (γ := ℕ)
                (f := fun (x : (Data × ℕ) × ℕ) => x.1.2)
                (g := Prod.snd)
                (PolyT.snd
                  (α := (Data × ℕ) × ℕ)
                  (β := Data)
                  (γ := ℕ)
                  (f := Prod.fst)
                  (PolyT.fst
                    (α := (Data × ℕ) × ℕ)
                    (β := Data × ℕ)
                    (γ := ℕ)
                    (f := fun (x : (Data × ℕ) × ℕ) => x)
                    (PolyT.id' (α := (Data × ℕ) × ℕ))))
                (PolyT.snd
                  (α := (Data × ℕ) × ℕ)
                  (β := Data × ℕ)
                  (γ := ℕ)
                  (f := fun (x : (Data × ℕ) × ℕ) => x)
                  (PolyT.id' (α := (Data × ℕ) × ℕ))))))
          (PolyT.decide_lt
            (α := (Data × ℕ) × ℕ)
            (f := fun (x : (Data × ℕ) × ℕ) => height x.1.1 x.1.2)
            (g := fun (x : (Data × ℕ) × ℕ) => height x.1.1 x.2)
            (PolyT.comp
              (α := (Data × ℕ) × ℕ)
              (β := Data × ℕ)
              (γ := ℕ)
              (f := fun (x0x1 : Data × ℕ) => height x0x1.1 x0x1.2)
              (g := fun (x : (Data × ℕ) × ℕ) => (x.1.1, x.1.2))
              (hr)
              (PolyT.prodMk
                (α := (Data × ℕ) × ℕ)
                (β := Data)
                (γ := ℕ)
                (f := fun (x : (Data × ℕ) × ℕ) => x.1.1)
                (g := fun (x : (Data × ℕ) × ℕ) => x.1.2)
                (PolyT.fst
                  (α := (Data × ℕ) × ℕ)
                  (β := Data)
                  (γ := ℕ)
                  (f := Prod.fst)
                  (PolyT.fst
                    (α := (Data × ℕ) × ℕ)
                    (β := Data × ℕ)
                    (γ := ℕ)
                    (f := fun (x : (Data × ℕ) × ℕ) => x)
                    (PolyT.id' (α := (Data × ℕ) × ℕ))))
                (PolyT.snd
                  (α := (Data × ℕ) × ℕ)
                  (β := Data)
                  (γ := ℕ)
                  (f := Prod.fst)
                  (PolyT.fst
                    (α := (Data × ℕ) × ℕ)
                    (β := Data × ℕ)
                    (γ := ℕ)
                    (f := fun (x : (Data × ℕ) × ℕ) => x)
                    (PolyT.id' (α := (Data × ℕ) × ℕ))))))
            (PolyT.comp
              (α := (Data × ℕ) × ℕ)
              (β := Data × ℕ)
              (γ := ℕ)
              (f := fun (x0x1 : Data × ℕ) => height x0x1.1 x0x1.2)
              (g := fun (x : (Data × ℕ) × ℕ) => (x.1.1, x.2))
              (hr)
              (PolyT.prodMk
                (α := (Data × ℕ) × ℕ)
                (β := Data)
                (γ := ℕ)
                (f := fun (x : (Data × ℕ) × ℕ) => x.1.1)
                (g := Prod.snd)
                (PolyT.fst
                  (α := (Data × ℕ) × ℕ)
                  (β := Data)
                  (γ := ℕ)
                  (f := Prod.fst)
                  (PolyT.fst
                    (α := (Data × ℕ) × ℕ)
                    (β := Data × ℕ)
                    (γ := ℕ)
                    (f := fun (x : (Data × ℕ) × ℕ) => x)
                    (PolyT.id' (α := (Data × ℕ) × ℕ))))
                (PolyT.snd
                  (α := (Data × ℕ) × ℕ)
                  (β := Data × ℕ)
                  (γ := ℕ)
                  (f := fun (x : (Data × ℕ) × ℕ) => x)
                  (PolyT.id' (α := (Data × ℕ) × ℕ)))))))
        (PolyT.comp
          (α := Data × ℕ)
          (β := Data)
          (γ := List ℕ)
          (f := fun (x0 : Data) => verts x0)
          (g := fun (x : Data × ℕ) => x.1)
          (verts')
          (PolyT.fst
            (α := Data × ℕ)
            (β := Data)
            (γ := ℕ)
            (f := fun (x : Data × ℕ) => x)
            (PolyT.id' (α := Data × ℕ)))))
theorem up_poly : PolyT (fun p : Data × ℕ => up p.1 p.2) := by
  have he := forward_poly
  have hl := least_poly
  unfold up; exact (
      PolyT.comp
        (α := Data × ℕ)
        (β := (Data × ℕ) × List ℕ)
        (γ := ℕ)
        (f := fun (pvs : (Data × ℕ) × List ℕ) => if pvs.2.isEmpty = true then min pvs.1.2 pvs.1.1.1 else least pvs.1.1 pvs.2)
        (g := fun (p : Data × ℕ) => (p, forwardVs p.1 p.2))
        (PolyT.ite'
          (α := (Data × ℕ) × List ℕ)
          (β := ℕ)
          (c := fun (x : (Data × ℕ) × List ℕ) => x.2.isEmpty = true)
          (f := fun (x : (Data × ℕ) × List ℕ) => min x.1.2 x.1.1.1)
          (g := fun (x : (Data × ℕ) × List ℕ) => least x.1.1 x.2)
          (PolyT.decide_eq_true
            (α := (Data × ℕ) × List ℕ)
            (f := fun (x : (Data × ℕ) × List ℕ) => x.2.isEmpty)
            (PolyT.isEmpty
              (α := (Data × ℕ) × List ℕ)
              (β := ℕ)
              (l := Prod.snd)
              (PolyT.snd
                (α := (Data × ℕ) × List ℕ)
                (β := Data × ℕ)
                (γ := List ℕ)
                (f := fun (x : (Data × ℕ) × List ℕ) => x)
                (PolyT.id' (α := (Data × ℕ) × List ℕ)))))
          (PolyT.min'
            (α := (Data × ℕ) × List ℕ)
            (f := fun (x : (Data × ℕ) × List ℕ) => x.1.2)
            (g := fun (x : (Data × ℕ) × List ℕ) => x.1.1.1)
            (PolyT.snd
              (α := (Data × ℕ) × List ℕ)
              (β := Data)
              (γ := ℕ)
              (f := Prod.fst)
              (PolyT.fst
                (α := (Data × ℕ) × List ℕ)
                (β := Data × ℕ)
                (γ := List ℕ)
                (f := fun (x : (Data × ℕ) × List ℕ) => x)
                (PolyT.id' (α := (Data × ℕ) × List ℕ))))
            (PolyT.fst
              (α := (Data × ℕ) × List ℕ)
              (β := ℕ)
              (γ := List Bool × List (ℕ × ℕ))
              (f := fun (x : (Data × ℕ) × List ℕ) => x.1.1)
              (PolyT.fst
                (α := (Data × ℕ) × List ℕ)
                (β := ℕ × List Bool × List (ℕ × ℕ))
                (γ := ℕ)
                (f := Prod.fst)
                (PolyT.fst
                  (α := (Data × ℕ) × List ℕ)
                  (β := (ℕ × List Bool × List (ℕ × ℕ)) × ℕ)
                  (γ := List ℕ)
                  (f := fun (x : (Data × ℕ) × List ℕ) => x)
                  (PolyT.id' (α := (Data × ℕ) × List ℕ))))))
          (PolyT.comp
            (α := (Data × ℕ) × List ℕ)
            (β := Data × List ℕ)
            (γ := ℕ)
            (f := fun (x0x1 : Data × List ℕ) => least x0x1.1 x0x1.2)
            (g := fun (x : (Data × ℕ) × List ℕ) => (x.1.1, x.2))
            (hl)
            (PolyT.prodMk
              (α := (Data × ℕ) × List ℕ)
              (β := Data)
              (γ := List ℕ)
              (f := fun (x : (Data × ℕ) × List ℕ) => x.1.1)
              (g := Prod.snd)
              (PolyT.fst
                (α := (Data × ℕ) × List ℕ)
                (β := Data)
                (γ := ℕ)
                (f := Prod.fst)
                (PolyT.fst
                  (α := (Data × ℕ) × List ℕ)
                  (β := Data × ℕ)
                  (γ := List ℕ)
                  (f := fun (x : (Data × ℕ) × List ℕ) => x)
                  (PolyT.id' (α := (Data × ℕ) × List ℕ))))
              (PolyT.snd
                (α := (Data × ℕ) × List ℕ)
                (β := Data × ℕ)
                (γ := List ℕ)
                (f := fun (x : (Data × ℕ) × List ℕ) => x)
                (PolyT.id' (α := (Data × ℕ) × List ℕ))))))
        (PolyT.prodMk
          (α := Data × ℕ)
          (β := Data × ℕ)
          (γ := List ℕ)
          (f := fun (x : Data × ℕ) => x)
          (g := fun (x : Data × ℕ) => forwardVs x.1 x.2)
          (PolyT.id' (α := Data × ℕ))
          (he)))
theorem steps_poly : PolyT steps := by
  have h := verts_poly
  unfold steps; exact (
      PolyT.append
        (α := Data)
        (β := ℕ)
        (l := verts)
        (l' := fun (x : Data) => [(verts x).length])
        (h)
        (PolyT.cons'
          (α := Data)
          (β := ℕ)
          (f := fun (x : Data) => (verts x).length)
          (l := fun (x : Data) => [])
          (PolyT.length (α := Data) (β := ℕ) (l := verts) (h))
          (PolyT.const (α := Data) (β := List ℕ) ([]))))
theorem climb_poly : PolyT (fun t : Data × ℕ × ℕ => climb t.1 t.2.1 t.2.2) := by
  have ticks : PolyT (fun t : Data × ℕ × ℕ => (steps t.1).take t.2.2) :=
    PolyT.take (PolyT.snd (PolyT.snd PolyT.id')) (PolyT.comp steps_poly (PolyT.fst PolyT.id'))
  have up' := up_poly
  have state : PolyT fun t : Data × ℕ × ℕ =>
      ((steps t.1).take t.2.2).foldl (fun (p : ℕ×List ℕ) _ => (up t.1 p.1,p.1::p.2)) (t.2.1,[]) := by
    refine PolyT.foldl_add (g:=fun (t : Data × ℕ × ℕ) (p : ℕ×List ℕ) (_ : ℕ) => (up t.1 p.1,p.1::p.2))
      ticks (by exact (
          PolyT.prodMk
            (α := Data × ℕ × ℕ)
            (β := ℕ)
            (γ := List ℕ)
            (f := fun (x : Data × ℕ × ℕ) => x.2.1)
            (g := fun (x : Data × ℕ × ℕ) => [])
            (PolyT.fst
              (α := Data × ℕ × ℕ)
              (β := ℕ)
              (γ := ℕ)
              (f := Prod.snd)
              (PolyT.snd
                (α := Data × ℕ × ℕ)
                (β := Data)
                (γ := ℕ × ℕ)
                (f := fun (x : Data × ℕ × ℕ) => x)
                (PolyT.id' (α := Data × ℕ × ℕ))))
            (PolyT.const (α := Data × ℕ × ℕ) (β := List ℕ) ([])))) (by exact (
                PolyT.prodMk
                  (α := (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ)
                  (β := ℕ)
                  (γ := List ℕ)
                  (f := fun (x : (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ) => up x.1.1 x.2.1.1)
                  (g := fun (x : (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ) => x.2.1.1 :: x.2.1.2)
                  (PolyT.comp
                    (α := (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ)
                    (β := Data × ℕ)
                    (γ := ℕ)
                    (f := fun (x0x1 : Data × ℕ) => up x0x1.1 x0x1.2)
                    (g := fun (x : (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ) => (x.1.1, x.2.1.1))
                    (up')
                    (PolyT.prodMk
                      (α := (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ)
                      (β := Data)
                      (γ := ℕ)
                      (f := fun (x : (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ) => x.1.1)
                      (g := fun (x : (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ) => x.2.1.1)
                      (PolyT.fst
                        (α := (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ)
                        (β := Data)
                        (γ := ℕ × ℕ)
                        (f := Prod.fst)
                        (PolyT.fst
                          (α := (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ)
                          (β := Data × ℕ × ℕ)
                          (γ := (ℕ × List ℕ) × ℕ)
                          (f := fun (x : (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ) => x)
                          (PolyT.id' (α := (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ))))
                      (PolyT.fst
                        (α := (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ)
                        (β := ℕ)
                        (γ := List ℕ)
                        (f := fun (x : (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ) => x.2.1)
                        (PolyT.fst
                          (α := (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ)
                          (β := ℕ × List ℕ)
                          (γ := ℕ)
                          (f := Prod.snd)
                          (PolyT.snd
                            (α := (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ)
                            (β := Data × ℕ × ℕ)
                            (γ := (ℕ × List ℕ) × ℕ)
                            (f := fun (x : (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ) => x)
                            (PolyT.id' (α := (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ)))))))
                  (PolyT.cons'
                    (α := (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ)
                    (β := ℕ)
                    (f := fun (x : (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ) => x.2.1.1)
                    (l := fun (x : (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ) => x.2.1.2)
                    (PolyT.fst
                      (α := (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ)
                      (β := ℕ)
                      (γ := List ℕ)
                      (f := fun (x : (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ) => x.2.1)
                      (PolyT.fst
                        (α := (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ)
                        (β := ℕ × List ℕ)
                        (γ := ℕ)
                        (f := Prod.snd)
                        (PolyT.snd
                          (α := (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ)
                          (β := Data × ℕ × ℕ)
                          (γ := (ℕ × List ℕ) × ℕ)
                          (f := fun (x : (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ) => x)
                          (PolyT.id' (α := (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ)))))
                    (PolyT.snd
                      (α := (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ)
                      (β := ℕ)
                      (γ := List ℕ)
                      (f := fun (x : (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ) => x.2.1)
                      (PolyT.fst
                        (α := (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ)
                        (β := ℕ × List ℕ)
                        (γ := ℕ)
                        (f := Prod.snd)
                        (PolyT.snd
                          (α := (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ)
                          (β := Data × ℕ × ℕ)
                          (γ := (ℕ × List ℕ) × ℕ)
                          (f := fun (x : (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ) => x)
                          (PolyT.id' (α := (Data × ℕ × ℕ) × (ℕ × List ℕ) × ℕ)))))))) ⟨fun n => n+2,PB.id'.add (PB.const 2),?_⟩
    rintro ⟨g,a,k⟩ ⟨u,r⟩ v _
    have h := len_nat_mono (up_bound g u)
    have lg : len g=len g.1+len g.2+2 := len_pair _ _
    simp only [len_pair,len_cons] at *; omega
  exact PolyT.reverse (PolyT.snd state)
theorem candidates_poly : PolyT candidates := by
  have hs := steps_poly
  have hc := climb_poly
  unfold candidates; exact (
      PolyT.flatMap
        (α := Data)
        (β := ℕ × ℕ)
        (γ := List ℕ)
        (f := fun (x : Data) (d : ℕ × ℕ) => List.flatMap (fun (i : ℕ) => List.map (fun (j : ℕ) => climb x d.1 i ++ (climb x d.2 j).reverse) (steps x)) (steps x))
        (l := fun (x : Data) => x.2.2)
        (PolyT.flatMap
          (α := Data × ℕ × ℕ)
          (β := ℕ)
          (γ := List ℕ)
          (f := fun (x : Data × ℕ × ℕ) (i : ℕ) => List.map (fun (j : ℕ) => climb x.1 x.2.1 i ++ (climb x.1 x.2.2 j).reverse) (steps x.1))
          (l := fun (x : Data × ℕ × ℕ) => steps x.1)
          (PolyT.map
            (α := (Data × ℕ × ℕ) × ℕ)
            (β := ℕ)
            (γ := List ℕ)
            (f := fun (x : (Data × ℕ × ℕ) × ℕ) (j : ℕ) => climb x.1.1 x.1.2.1 x.2 ++ (climb x.1.1 x.1.2.2 j).reverse)
            (l := fun (x : (Data × ℕ × ℕ) × ℕ) => steps x.1.1)
            (PolyT.append
              (α := ((Data × ℕ × ℕ) × ℕ) × ℕ)
              (β := ℕ)
              (l := fun (x : ((Data × ℕ × ℕ) × ℕ) × ℕ) => climb x.1.1.1 x.1.1.2.1 x.1.2)
              (l' := fun (x : ((Data × ℕ × ℕ) × ℕ) × ℕ) => (climb x.1.1.1 x.1.1.2.2 x.2).reverse)
              (PolyT.comp
                (α := ((Data × ℕ × ℕ) × ℕ) × ℕ)
                (β := Data × ℕ × ℕ)
                (γ := List ℕ)
                (f := fun (x0x1x2 : Data × ℕ × ℕ) => climb x0x1x2.1 x0x1x2.2.1 x0x1x2.2.2)
                (g := fun (x : ((Data × ℕ × ℕ) × ℕ) × ℕ) => (x.1.1.1, x.1.1.2.1, x.1.2))
                (hc)
                (PolyT.prodMk
                  (α := ((Data × ℕ × ℕ) × ℕ) × ℕ)
                  (β := Data)
                  (γ := ℕ × ℕ)
                  (f := fun (x : ((Data × ℕ × ℕ) × ℕ) × ℕ) => x.1.1.1)
                  (g := fun (x : ((Data × ℕ × ℕ) × ℕ) × ℕ) => (x.1.1.2.1, x.1.2))
                  (PolyT.fst
                    (α := ((Data × ℕ × ℕ) × ℕ) × ℕ)
                    (β := Data)
                    (γ := ℕ × ℕ)
                    (f := fun (x : ((Data × ℕ × ℕ) × ℕ) × ℕ) => x.1.1)
                    (PolyT.fst
                      (α := ((Data × ℕ × ℕ) × ℕ) × ℕ)
                      (β := Data × ℕ × ℕ)
                      (γ := ℕ)
                      (f := Prod.fst)
                      (PolyT.fst
                        (α := ((Data × ℕ × ℕ) × ℕ) × ℕ)
                        (β := (Data × ℕ × ℕ) × ℕ)
                        (γ := ℕ)
                        (f := fun (x : ((Data × ℕ × ℕ) × ℕ) × ℕ) => x)
                        (PolyT.id' (α := ((Data × ℕ × ℕ) × ℕ) × ℕ)))))
                  (PolyT.prodMk
                    (α := ((Data × ℕ × ℕ) × ℕ) × ℕ)
                    (β := ℕ)
                    (γ := ℕ)
                    (f := fun (x : ((Data × ℕ × ℕ) × ℕ) × ℕ) => x.1.1.2.1)
                    (g := fun (x : ((Data × ℕ × ℕ) × ℕ) × ℕ) => x.1.2)
                    (PolyT.fst
                      (α := ((Data × ℕ × ℕ) × ℕ) × ℕ)
                      (β := ℕ)
                      (γ := ℕ)
                      (f := fun (x : ((Data × ℕ × ℕ) × ℕ) × ℕ) => x.1.1.2)
                      (PolyT.snd
                        (α := ((Data × ℕ × ℕ) × ℕ) × ℕ)
                        (β := Data)
                        (γ := ℕ × ℕ)
                        (f := fun (x : ((Data × ℕ × ℕ) × ℕ) × ℕ) => x.1.1)
                        (PolyT.fst
                          (α := ((Data × ℕ × ℕ) × ℕ) × ℕ)
                          (β := Data × ℕ × ℕ)
                          (γ := ℕ)
                          (f := Prod.fst)
                          (PolyT.fst
                            (α := ((Data × ℕ × ℕ) × ℕ) × ℕ)
                            (β := (Data × ℕ × ℕ) × ℕ)
                            (γ := ℕ)
                            (f := fun (x : ((Data × ℕ × ℕ) × ℕ) × ℕ) => x)
                            (PolyT.id' (α := ((Data × ℕ × ℕ) × ℕ) × ℕ))))))
                    (PolyT.snd
                      (α := ((Data × ℕ × ℕ) × ℕ) × ℕ)
                      (β := Data × ℕ × ℕ)
                      (γ := ℕ)
                      (f := Prod.fst)
                      (PolyT.fst
                        (α := ((Data × ℕ × ℕ) × ℕ) × ℕ)
                        (β := (Data × ℕ × ℕ) × ℕ)
                        (γ := ℕ)
                        (f := fun (x : ((Data × ℕ × ℕ) × ℕ) × ℕ) => x)
                        (PolyT.id' (α := ((Data × ℕ × ℕ) × ℕ) × ℕ)))))))
              (PolyT.reverse
                (α := ((Data × ℕ × ℕ) × ℕ) × ℕ)
                (β := ℕ)
                (l := fun (x : ((Data × ℕ × ℕ) × ℕ) × ℕ) => climb x.1.1.1 x.1.1.2.2 x.2)
                (PolyT.comp
                  (α := ((Data × ℕ × ℕ) × ℕ) × ℕ)
                  (β := Data × ℕ × ℕ)
                  (γ := List ℕ)
                  (f := fun (x0x1x2 : Data × ℕ × ℕ) => climb x0x1x2.1 x0x1x2.2.1 x0x1x2.2.2)
                  (g := fun (x : ((Data × ℕ × ℕ) × ℕ) × ℕ) => (x.1.1.1, x.1.1.2.2, x.2))
                  (hc)
                  (PolyT.prodMk
                    (α := ((Data × ℕ × ℕ) × ℕ) × ℕ)
                    (β := Data)
                    (γ := ℕ × ℕ)
                    (f := fun (x : ((Data × ℕ × ℕ) × ℕ) × ℕ) => x.1.1.1)
                    (g := fun (x : ((Data × ℕ × ℕ) × ℕ) × ℕ) => (x.1.1.2.2, x.2))
                    (PolyT.fst
                      (α := ((Data × ℕ × ℕ) × ℕ) × ℕ)
                      (β := Data)
                      (γ := ℕ × ℕ)
                      (f := fun (x : ((Data × ℕ × ℕ) × ℕ) × ℕ) => x.1.1)
                      (PolyT.fst
                        (α := ((Data × ℕ × ℕ) × ℕ) × ℕ)
                        (β := Data × ℕ × ℕ)
                        (γ := ℕ)
                        (f := Prod.fst)
                        (PolyT.fst
                          (α := ((Data × ℕ × ℕ) × ℕ) × ℕ)
                          (β := (Data × ℕ × ℕ) × ℕ)
                          (γ := ℕ)
                          (f := fun (x : ((Data × ℕ × ℕ) × ℕ) × ℕ) => x)
                          (PolyT.id' (α := ((Data × ℕ × ℕ) × ℕ) × ℕ)))))
                    (PolyT.prodMk
                      (α := ((Data × ℕ × ℕ) × ℕ) × ℕ)
                      (β := ℕ)
                      (γ := ℕ)
                      (f := fun (x : ((Data × ℕ × ℕ) × ℕ) × ℕ) => x.1.1.2.2)
                      (g := Prod.snd)
                      (PolyT.snd
                        (α := ((Data × ℕ × ℕ) × ℕ) × ℕ)
                        (β := ℕ)
                        (γ := ℕ)
                        (f := fun (x : ((Data × ℕ × ℕ) × ℕ) × ℕ) => x.1.1.2)
                        (PolyT.snd
                          (α := ((Data × ℕ × ℕ) × ℕ) × ℕ)
                          (β := Data)
                          (γ := ℕ × ℕ)
                          (f := fun (x : ((Data × ℕ × ℕ) × ℕ) × ℕ) => x.1.1)
                          (PolyT.fst
                            (α := ((Data × ℕ × ℕ) × ℕ) × ℕ)
                            (β := Data × ℕ × ℕ)
                            (γ := ℕ)
                            (f := Prod.fst)
                            (PolyT.fst
                              (α := ((Data × ℕ × ℕ) × ℕ) × ℕ)
                              (β := (Data × ℕ × ℕ) × ℕ)
                              (γ := ℕ)
                              (f := fun (x : ((Data × ℕ × ℕ) × ℕ) × ℕ) => x)
                              (PolyT.id' (α := ((Data × ℕ × ℕ) × ℕ) × ℕ))))))
                      (PolyT.snd
                        (α := ((Data × ℕ × ℕ) × ℕ) × ℕ)
                        (β := (Data × ℕ × ℕ) × ℕ)
                        (γ := ℕ)
                        (f := fun (x : ((Data × ℕ × ℕ) × ℕ) × ℕ) => x)
                        (PolyT.id' (α := ((Data × ℕ × ℕ) × ℕ) × ℕ))))))))
            (PolyT.comp
              (α := (Data × ℕ × ℕ) × ℕ)
              (β := Data)
              (γ := List ℕ)
              (f := fun (x0 : Data) => steps x0)
              (g := fun (x : (Data × ℕ × ℕ) × ℕ) => x.1.1)
              (hs)
              (PolyT.fst
                (α := (Data × ℕ × ℕ) × ℕ)
                (β := Data)
                (γ := ℕ × ℕ)
                (f := Prod.fst)
                (PolyT.fst
                  (α := (Data × ℕ × ℕ) × ℕ)
                  (β := Data × ℕ × ℕ)
                  (γ := ℕ)
                  (f := fun (x : (Data × ℕ × ℕ) × ℕ) => x)
                  (PolyT.id' (α := (Data × ℕ × ℕ) × ℕ))))))
          (PolyT.comp
            (α := Data × ℕ × ℕ)
            (β := Data)
            (γ := List ℕ)
            (f := fun (x0 : Data) => steps x0)
            (g := fun (x : Data × ℕ × ℕ) => x.1)
            (hs)
            (PolyT.fst
              (α := Data × ℕ × ℕ)
              (β := Data)
              (γ := ℕ × ℕ)
              (f := fun (x : Data × ℕ × ℕ) => x)
              (PolyT.id' (α := Data × ℕ × ℕ)))))
        (PolyT.snd
          (α := Data)
          (β := List Bool)
          (γ := List (ℕ × ℕ))
          (f := Prod.snd)
          (PolyT.snd
            (α := Data)
            (β := ℕ)
            (γ := List Bool × List (ℕ × ℕ))
            (f := fun (x : Data) => x)
            (PolyT.id' (α := Data)))))
theorem legal_poly : PolyT (fun t : Data × List ℕ => legal t.1 t.2) := by
  have he := edge_poly
  unfold legal; exact (
      PolyT.and'
        (α := Data × List ℕ)
        (f := fun (x : Data × List ℕ) => (x.2.all fun (a : ℕ) => List.count a x.2 == 1) && (x.2.zip x.2.tail).all fun (e : ℕ × ℕ) => edge x.1 e.1 e.2)
        (g := fun (x : Data × List ℕ) => x.1.2.2.any fun (d : ℕ × ℕ) => x.2.head? == some d.1 && x.2.getLast? == some d.2)
        (PolyT.and'
          (α := Data × List ℕ)
          (f := fun (x : Data × List ℕ) => x.2.all fun (a : ℕ) => List.count a x.2 == 1)
          (g := fun (x : Data × List ℕ) => (x.2.zip x.2.tail).all fun (e : ℕ × ℕ) => edge x.1 e.1 e.2)
          (PolyT.all
            (α := Data × List ℕ)
            (β := ℕ)
            (f := fun (x : Data × List ℕ) (a : ℕ) => List.count a x.2 == 1)
            (l := Prod.snd)
            (PolyT.beq'
              (α := (Data × List ℕ) × ℕ)
              (β := ℕ)
              (f := fun (x : (Data × List ℕ) × ℕ) => List.count x.2 x.1.2)
              (g := fun (x : (Data × List ℕ) × ℕ) => 1)
              (PolyT.count
                (α := (Data × List ℕ) × ℕ)
                (β := ℕ)
                (l := fun (x : (Data × List ℕ) × ℕ) => x.1.2)
                (b := Prod.snd)
                (PolyT.snd
                  (α := (Data × List ℕ) × ℕ)
                  (β := Data × List ℕ)
                  (γ := ℕ)
                  (f := fun (x : (Data × List ℕ) × ℕ) => x)
                  (PolyT.id' (α := (Data × List ℕ) × ℕ)))
                (PolyT.snd
                  (α := (Data × List ℕ) × ℕ)
                  (β := Data)
                  (γ := List ℕ)
                  (f := Prod.fst)
                  (PolyT.fst
                    (α := (Data × List ℕ) × ℕ)
                    (β := Data × List ℕ)
                    (γ := ℕ)
                    (f := fun (x : (Data × List ℕ) × ℕ) => x)
                    (PolyT.id' (α := (Data × List ℕ) × ℕ)))))
              (PolyT.const (α := (Data × List ℕ) × ℕ) (β := ℕ) (1)))
            (PolyT.snd
              (α := Data × List ℕ)
              (β := Data)
              (γ := List ℕ)
              (f := fun (x : Data × List ℕ) => x)
              (PolyT.id' (α := Data × List ℕ))))
          (PolyT.all
            (α := Data × List ℕ)
            (β := ℕ × ℕ)
            (f := fun (x : Data × List ℕ) (e : ℕ × ℕ) => edge x.1 e.1 e.2)
            (l := fun (x : Data × List ℕ) => x.2.zip x.2.tail)
            (PolyT.comp
              (α := (Data × List ℕ) × ℕ × ℕ)
              (β := Data × ℕ × ℕ)
              (γ := Bool)
              (f := fun (p0p1p2 : Data × ℕ × ℕ) => edge p0p1p2.1 p0p1p2.2.1 p0p1p2.2.2)
              (g := fun (p : (Data × List ℕ) × ℕ × ℕ) => (p.1.1, p.2.1, p.2.2))
              (he)
              (PolyT.prodMk
                (α := (Data × List ℕ) × ℕ × ℕ)
                (β := Data)
                (γ := ℕ × ℕ)
                (f := fun (x : (Data × List ℕ) × ℕ × ℕ) => x.1.1)
                (g := fun (x : (Data × List ℕ) × ℕ × ℕ) => (x.2.1, x.2.2))
                (PolyT.fst
                  (α := (Data × List ℕ) × ℕ × ℕ)
                  (β := Data)
                  (γ := List ℕ)
                  (f := Prod.fst)
                  (PolyT.fst
                    (α := (Data × List ℕ) × ℕ × ℕ)
                    (β := Data × List ℕ)
                    (γ := ℕ × ℕ)
                    (f := fun (x : (Data × List ℕ) × ℕ × ℕ) => x)
                    (PolyT.id' (α := (Data × List ℕ) × ℕ × ℕ))))
                (PolyT.prodMk
                  (α := (Data × List ℕ) × ℕ × ℕ)
                  (β := ℕ)
                  (γ := ℕ)
                  (f := fun (x : (Data × List ℕ) × ℕ × ℕ) => x.2.1)
                  (g := fun (x : (Data × List ℕ) × ℕ × ℕ) => x.2.2)
                  (PolyT.fst
                    (α := (Data × List ℕ) × ℕ × ℕ)
                    (β := ℕ)
                    (γ := ℕ)
                    (f := Prod.snd)
                    (PolyT.snd
                      (α := (Data × List ℕ) × ℕ × ℕ)
                      (β := Data × List ℕ)
                      (γ := ℕ × ℕ)
                      (f := fun (x : (Data × List ℕ) × ℕ × ℕ) => x)
                      (PolyT.id' (α := (Data × List ℕ) × ℕ × ℕ))))
                  (PolyT.snd
                    (α := (Data × List ℕ) × ℕ × ℕ)
                    (β := ℕ)
                    (γ := ℕ)
                    (f := Prod.snd)
                    (PolyT.snd
                      (α := (Data × List ℕ) × ℕ × ℕ)
                      (β := Data × List ℕ)
                      (γ := ℕ × ℕ)
                      (f := fun (x : (Data × List ℕ) × ℕ × ℕ) => x)
                      (PolyT.id' (α := (Data × List ℕ) × ℕ × ℕ)))))))
            (PolyT.zip
              (α := Data × List ℕ)
              (β := ℕ)
              (γ := ℕ)
              (l := Prod.snd)
              (l' := fun (x : Data × List ℕ) => x.2.tail)
              (PolyT.snd
                (α := Data × List ℕ)
                (β := Data)
                (γ := List ℕ)
                (f := fun (x : Data × List ℕ) => x)
                (PolyT.id' (α := Data × List ℕ)))
              (PolyT.tail
                (α := Data × List ℕ)
                (β := ℕ)
                (l := Prod.snd)
                (PolyT.snd
                  (α := Data × List ℕ)
                  (β := Data)
                  (γ := List ℕ)
                  (f := fun (x : Data × List ℕ) => x)
                  (PolyT.id' (α := Data × List ℕ)))))))
        (PolyT.any
          (α := Data × List ℕ)
          (β := ℕ × ℕ)
          (f := fun (x : Data × List ℕ) (d : ℕ × ℕ) => x.2.head? == some d.1 && x.2.getLast? == some d.2)
          (l := fun (x : Data × List ℕ) => x.1.2.2)
          (PolyT.and'
            (α := (Data × List ℕ) × ℕ × ℕ)
            (f := fun (x : (Data × List ℕ) × ℕ × ℕ) => x.1.2.head? == some x.2.1)
            (g := fun (x : (Data × List ℕ) × ℕ × ℕ) => x.1.2.getLast? == some x.2.2)
            (PolyT.beq'
              (α := (Data × List ℕ) × ℕ × ℕ)
              (β := Option ℕ)
              (f := fun (x : (Data × List ℕ) × ℕ × ℕ) => x.1.2.head?)
              (g := fun (x : (Data × List ℕ) × ℕ × ℕ) => some x.2.1)
              (PolyT.head?
                (α := (Data × List ℕ) × ℕ × ℕ)
                (β := ℕ)
                (l := fun (x : (Data × List ℕ) × ℕ × ℕ) => x.1.2)
                (PolyT.snd
                  (α := (Data × List ℕ) × ℕ × ℕ)
                  (β := Data)
                  (γ := List ℕ)
                  (f := Prod.fst)
                  (PolyT.fst
                    (α := (Data × List ℕ) × ℕ × ℕ)
                    (β := Data × List ℕ)
                    (γ := ℕ × ℕ)
                    (f := fun (x : (Data × List ℕ) × ℕ × ℕ) => x)
                    (PolyT.id' (α := (Data × List ℕ) × ℕ × ℕ)))))
              (PolyT.some'
                (α := (Data × List ℕ) × ℕ × ℕ)
                (β := ℕ)
                (f := fun (x : (Data × List ℕ) × ℕ × ℕ) => x.2.1)
                (PolyT.fst
                  (α := (Data × List ℕ) × ℕ × ℕ)
                  (β := ℕ)
                  (γ := ℕ)
                  (f := Prod.snd)
                  (PolyT.snd
                    (α := (Data × List ℕ) × ℕ × ℕ)
                    (β := Data × List ℕ)
                    (γ := ℕ × ℕ)
                    (f := fun (x : (Data × List ℕ) × ℕ × ℕ) => x)
                    (PolyT.id' (α := (Data × List ℕ) × ℕ × ℕ))))))
            (PolyT.beq'
              (α := (Data × List ℕ) × ℕ × ℕ)
              (β := Option ℕ)
              (f := fun (x : (Data × List ℕ) × ℕ × ℕ) => x.1.2.getLast?)
              (g := fun (x : (Data × List ℕ) × ℕ × ℕ) => some x.2.2)
              (PolyT.getLast?
                (α := (Data × List ℕ) × ℕ × ℕ)
                (β := ℕ)
                (l := fun (x : (Data × List ℕ) × ℕ × ℕ) => x.1.2)
                (PolyT.snd
                  (α := (Data × List ℕ) × ℕ × ℕ)
                  (β := Data)
                  (γ := List ℕ)
                  (f := Prod.fst)
                  (PolyT.fst
                    (α := (Data × List ℕ) × ℕ × ℕ)
                    (β := Data × List ℕ)
                    (γ := ℕ × ℕ)
                    (f := fun (x : (Data × List ℕ) × ℕ × ℕ) => x)
                    (PolyT.id' (α := (Data × List ℕ) × ℕ × ℕ)))))
              (PolyT.some'
                (α := (Data × List ℕ) × ℕ × ℕ)
                (β := ℕ)
                (f := fun (x : (Data × List ℕ) × ℕ × ℕ) => x.2.2)
                (PolyT.snd
                  (α := (Data × List ℕ) × ℕ × ℕ)
                  (β := ℕ)
                  (γ := ℕ)
                  (f := Prod.snd)
                  (PolyT.snd
                    (α := (Data × List ℕ) × ℕ × ℕ)
                    (β := Data × List ℕ)
                    (γ := ℕ × ℕ)
                    (f := fun (x : (Data × List ℕ) × ℕ × ℕ) => x)
                    (PolyT.id' (α := (Data × List ℕ) × ℕ × ℕ)))))))
          (PolyT.snd
            (α := Data × List ℕ)
            (β := List Bool)
            (γ := List (ℕ × ℕ))
            (f := fun (x : Data × List ℕ) => x.1.2)
            (PolyT.snd
              (α := Data × List ℕ)
              (β := ℕ)
              (γ := List Bool × List (ℕ × ℕ))
              (f := Prod.fst)
              (PolyT.fst
                (α := Data × List ℕ)
                (β := ℕ × List Bool × List (ℕ × ℕ))
                (γ := List ℕ)
                (f := fun (x : Data × List ℕ) => x)
                (PolyT.id' (α := Data × List ℕ)))))))
theorem score_poly : PolyT (fun t : Data × List ℕ => pathScore t.1 t.2) := by
  have hr := height_poly
  obtain ⟨b,hb,mono,bound⟩ := PolyT.len_bound (f:=fun p : Data×ℕ => height p.1 p.2) hr
  unfold pathScore
  refine PolyT.foldr_add (g:=fun (t : Data × List ℕ) v (k : ℕ) => max (height t.1 v) k)
    (l:=fun t : Data × List ℕ => t.2) (a:=fun _ => 0)
    (PolyT.snd PolyT.id') (PolyT.const 0) (by exact (
        PolyT.max'
          (α := (Data × List ℕ) × ℕ × ℕ)
          (f := fun (x : (Data × List ℕ) × ℕ × ℕ) => height x.1.1 x.2.1)
          (g := fun (x : (Data × List ℕ) × ℕ × ℕ) => x.2.2)
          (PolyT.comp
            (α := (Data × List ℕ) × ℕ × ℕ)
            (β := Data × ℕ)
            (γ := ℕ)
            (f := fun (x0x1 : Data × ℕ) => height x0x1.1 x0x1.2)
            (g := fun (x : (Data × List ℕ) × ℕ × ℕ) => (x.1.1, x.2.1))
            (hr)
            (PolyT.prodMk
              (α := (Data × List ℕ) × ℕ × ℕ)
              (β := Data)
              (γ := ℕ)
              (f := fun (x : (Data × List ℕ) × ℕ × ℕ) => x.1.1)
              (g := fun (x : (Data × List ℕ) × ℕ × ℕ) => x.2.1)
              (PolyT.fst
                (α := (Data × List ℕ) × ℕ × ℕ)
                (β := Data)
                (γ := List ℕ)
                (f := Prod.fst)
                (PolyT.fst
                  (α := (Data × List ℕ) × ℕ × ℕ)
                  (β := Data × List ℕ)
                  (γ := ℕ × ℕ)
                  (f := fun (x : (Data × List ℕ) × ℕ × ℕ) => x)
                  (PolyT.id' (α := (Data × List ℕ) × ℕ × ℕ))))
              (PolyT.fst
                (α := (Data × List ℕ) × ℕ × ℕ)
                (β := ℕ)
                (γ := ℕ)
                (f := Prod.snd)
                (PolyT.snd
                  (α := (Data × List ℕ) × ℕ × ℕ)
                  (β := Data × List ℕ)
                  (γ := ℕ × ℕ)
                  (f := fun (x : (Data × List ℕ) × ℕ × ℕ) => x)
                  (PolyT.id' (α := (Data × List ℕ) × ℕ × ℕ))))))
          (PolyT.snd
            (α := (Data × List ℕ) × ℕ × ℕ)
            (β := ℕ)
            (γ := ℕ)
            (f := Prod.snd)
            (PolyT.snd
              (α := (Data × List ℕ) × ℕ × ℕ)
              (β := Data × List ℕ)
              (γ := ℕ × ℕ)
              (f := fun (x : (Data × List ℕ) × ℕ × ℕ) => x)
              (PolyT.id' (α := (Data × List ℕ) × ℕ × ℕ))))))
    ⟨fun n => b (n+n+2),hb.comp ((PB.id'.add PB.id').add (PB.const 2)),?_⟩
  intro t c e hm
  rcases Nat.le_total (height t.1 e) c with h|h
  · rw [Nat.max_eq_right h]; omega
  · rw [Nat.max_eq_left h]
    have le := len_le_of_mem hm
    have ht : len t = len t.1+len t.2+2 := len_pair _ _
    have hb' := bound (t.1,e)
    exact hb'.trans ((mono (show len (t.1,e) ≤ len t+len t+2 by rw [len_pair,ht]; omega)).trans (Nat.le_add_left ..))
theorem insert_poly : PolyT (fun t : Data × List ℕ × Paths => insertPath t.1 t.2.1 t.2.2) := by
  have hs := score_poly
  unfold insertPath; dsimp only; exact (
      PolyT.append
        (α := Data × List ℕ × Paths)
        (β := List ℕ)
        (l := fun (x : Data × List ℕ × Paths) => List.filter (fun (q : List ℕ) => decide (pathScore x.1 q < pathScore x.1 x.2.1)) x.2.2)
        (l' := fun (x : Data × List ℕ × Paths) => x.2.1 :: List.filter (fun (q : List ℕ) => !decide (pathScore x.1 q < pathScore x.1 x.2.1)) x.2.2)
        (PolyT.filter
          (α := Data × List ℕ × Paths)
          (β := List ℕ)
          (f := fun (x : Data × List ℕ × Paths) (q : List ℕ) => decide (pathScore x.1 q < pathScore x.1 x.2.1))
          (l := fun (x : Data × List ℕ × Paths) => x.2.2)
          (PolyT.decide_lt
            (α := (Data × List ℕ × Paths) × List ℕ)
            (f := fun (x : (Data × List ℕ × Paths) × List ℕ) => pathScore x.1.1 x.2)
            (g := fun (x : (Data × List ℕ × Paths) × List ℕ) => pathScore x.1.1 x.1.2.1)
            (PolyT.comp
              (α := (Data × List ℕ × Paths) × List ℕ)
              (β := Data × List ℕ)
              (γ := ℕ)
              (f := fun (x0x1 : Data × List ℕ) => pathScore x0x1.1 x0x1.2)
              (g := fun (x : (Data × List ℕ × Paths) × List ℕ) => (x.1.1, x.2))
              (hs)
              (PolyT.prodMk
                (α := (Data × List ℕ × Paths) × List ℕ)
                (β := Data)
                (γ := List ℕ)
                (f := fun (x : (Data × List ℕ × Paths) × List ℕ) => x.1.1)
                (g := Prod.snd)
                (PolyT.fst
                  (α := (Data × List ℕ × Paths) × List ℕ)
                  (β := Data)
                  (γ := List ℕ × Paths)
                  (f := Prod.fst)
                  (PolyT.fst
                    (α := (Data × List ℕ × Paths) × List ℕ)
                    (β := Data × List ℕ × Paths)
                    (γ := List ℕ)
                    (f := fun (x : (Data × List ℕ × Paths) × List ℕ) => x)
                    (PolyT.id' (α := (Data × List ℕ × Paths) × List ℕ))))
                (PolyT.snd
                  (α := (Data × List ℕ × Paths) × List ℕ)
                  (β := Data × List ℕ × Paths)
                  (γ := List ℕ)
                  (f := fun (x : (Data × List ℕ × Paths) × List ℕ) => x)
                  (PolyT.id' (α := (Data × List ℕ × Paths) × List ℕ)))))
            (PolyT.comp
              (α := (Data × List ℕ × Paths) × List ℕ)
              (β := Data × List ℕ)
              (γ := ℕ)
              (f := fun (x0x1 : Data × List ℕ) => pathScore x0x1.1 x0x1.2)
              (g := fun (x : (Data × List ℕ × Paths) × List ℕ) => (x.1.1, x.1.2.1))
              (hs)
              (PolyT.prodMk
                (α := (Data × List ℕ × Paths) × List ℕ)
                (β := Data)
                (γ := List ℕ)
                (f := fun (x : (Data × List ℕ × Paths) × List ℕ) => x.1.1)
                (g := fun (x : (Data × List ℕ × Paths) × List ℕ) => x.1.2.1)
                (PolyT.fst
                  (α := (Data × List ℕ × Paths) × List ℕ)
                  (β := Data)
                  (γ := List ℕ × Paths)
                  (f := Prod.fst)
                  (PolyT.fst
                    (α := (Data × List ℕ × Paths) × List ℕ)
                    (β := Data × List ℕ × Paths)
                    (γ := List ℕ)
                    (f := fun (x : (Data × List ℕ × Paths) × List ℕ) => x)
                    (PolyT.id' (α := (Data × List ℕ × Paths) × List ℕ))))
                (PolyT.fst
                  (α := (Data × List ℕ × Paths) × List ℕ)
                  (β := List ℕ)
                  (γ := Paths)
                  (f := fun (x : (Data × List ℕ × Paths) × List ℕ) => x.1.2)
                  (PolyT.snd
                    (α := (Data × List ℕ × Paths) × List ℕ)
                    (β := Data)
                    (γ := List ℕ × Paths)
                    (f := Prod.fst)
                    (PolyT.fst
                      (α := (Data × List ℕ × Paths) × List ℕ)
                      (β := Data × List ℕ × Paths)
                      (γ := List ℕ)
                      (f := fun (x : (Data × List ℕ × Paths) × List ℕ) => x)
                      (PolyT.id' (α := (Data × List ℕ × Paths) × List ℕ))))))))
          (PolyT.snd
            (α := Data × List ℕ × Paths)
            (β := List ℕ)
            (γ := List (List ℕ))
            (f := Prod.snd)
            (PolyT.snd
              (α := Data × List ℕ × Paths)
              (β := Data)
              (γ := List ℕ × List (List ℕ))
              (f := fun (x : Data × List ℕ × Paths) => x)
              (PolyT.id' (α := Data × List ℕ × Paths)))))
        (PolyT.cons'
          (α := Data × List ℕ × Paths)
          (β := List ℕ)
          (f := fun (x : Data × List ℕ × Paths) => x.2.1)
          (l := fun (x : Data × List ℕ × Paths) => List.filter (fun (q : List ℕ) => !decide (pathScore x.1 q < pathScore x.1 x.2.1)) x.2.2)
          (PolyT.fst
            (α := Data × List ℕ × Paths)
            (β := List ℕ)
            (γ := Paths)
            (f := Prod.snd)
            (PolyT.snd
              (α := Data × List ℕ × Paths)
              (β := Data)
              (γ := List ℕ × Paths)
              (f := fun (x : Data × List ℕ × Paths) => x)
              (PolyT.id' (α := Data × List ℕ × Paths))))
          (PolyT.filter
            (α := Data × List ℕ × Paths)
            (β := List ℕ)
            (f := fun (x : Data × List ℕ × Paths) (q : List ℕ) => !decide (pathScore x.1 q < pathScore x.1 x.2.1))
            (l := fun (x : Data × List ℕ × Paths) => x.2.2)
            (PolyT.not'
              (α := (Data × List ℕ × Paths) × List ℕ)
              (f := fun (x : (Data × List ℕ × Paths) × List ℕ) => decide (pathScore x.1.1 x.2 < pathScore x.1.1 x.1.2.1))
              (PolyT.decide_lt
                (α := (Data × List ℕ × Paths) × List ℕ)
                (f := fun (x : (Data × List ℕ × Paths) × List ℕ) => pathScore x.1.1 x.2)
                (g := fun (x : (Data × List ℕ × Paths) × List ℕ) => pathScore x.1.1 x.1.2.1)
                (PolyT.comp
                  (α := (Data × List ℕ × Paths) × List ℕ)
                  (β := Data × List ℕ)
                  (γ := ℕ)
                  (f := fun (x0x1 : Data × List ℕ) => pathScore x0x1.1 x0x1.2)
                  (g := fun (x : (Data × List ℕ × Paths) × List ℕ) => (x.1.1, x.2))
                  (hs)
                  (PolyT.prodMk
                    (α := (Data × List ℕ × Paths) × List ℕ)
                    (β := Data)
                    (γ := List ℕ)
                    (f := fun (x : (Data × List ℕ × Paths) × List ℕ) => x.1.1)
                    (g := Prod.snd)
                    (PolyT.fst
                      (α := (Data × List ℕ × Paths) × List ℕ)
                      (β := Data)
                      (γ := List ℕ × Paths)
                      (f := Prod.fst)
                      (PolyT.fst
                        (α := (Data × List ℕ × Paths) × List ℕ)
                        (β := Data × List ℕ × Paths)
                        (γ := List ℕ)
                        (f := fun (x : (Data × List ℕ × Paths) × List ℕ) => x)
                        (PolyT.id' (α := (Data × List ℕ × Paths) × List ℕ))))
                    (PolyT.snd
                      (α := (Data × List ℕ × Paths) × List ℕ)
                      (β := Data × List ℕ × Paths)
                      (γ := List ℕ)
                      (f := fun (x : (Data × List ℕ × Paths) × List ℕ) => x)
                      (PolyT.id' (α := (Data × List ℕ × Paths) × List ℕ)))))
                (PolyT.comp
                  (α := (Data × List ℕ × Paths) × List ℕ)
                  (β := Data × List ℕ)
                  (γ := ℕ)
                  (f := fun (x0x1 : Data × List ℕ) => pathScore x0x1.1 x0x1.2)
                  (g := fun (x : (Data × List ℕ × Paths) × List ℕ) => (x.1.1, x.1.2.1))
                  (hs)
                  (PolyT.prodMk
                    (α := (Data × List ℕ × Paths) × List ℕ)
                    (β := Data)
                    (γ := List ℕ)
                    (f := fun (x : (Data × List ℕ × Paths) × List ℕ) => x.1.1)
                    (g := fun (x : (Data × List ℕ × Paths) × List ℕ) => x.1.2.1)
                    (PolyT.fst
                      (α := (Data × List ℕ × Paths) × List ℕ)
                      (β := Data)
                      (γ := List ℕ × Paths)
                      (f := Prod.fst)
                      (PolyT.fst
                        (α := (Data × List ℕ × Paths) × List ℕ)
                        (β := Data × List ℕ × Paths)
                        (γ := List ℕ)
                        (f := fun (x : (Data × List ℕ × Paths) × List ℕ) => x)
                        (PolyT.id' (α := (Data × List ℕ × Paths) × List ℕ))))
                    (PolyT.fst
                      (α := (Data × List ℕ × Paths) × List ℕ)
                      (β := List ℕ)
                      (γ := Paths)
                      (f := fun (x : (Data × List ℕ × Paths) × List ℕ) => x.1.2)
                      (PolyT.snd
                        (α := (Data × List ℕ × Paths) × List ℕ)
                        (β := Data)
                        (γ := List ℕ × Paths)
                        (f := Prod.fst)
                        (PolyT.fst
                          (α := (Data × List ℕ × Paths) × List ℕ)
                          (β := Data × List ℕ × Paths)
                          (γ := List ℕ)
                          (f := fun (x : (Data × List ℕ × Paths) × List ℕ) => x)
                          (PolyT.id' (α := (Data × List ℕ × Paths) × List ℕ)))))))))
            (PolyT.snd
              (α := Data × List ℕ × Paths)
              (β := List ℕ)
              (γ := List (List ℕ))
              (f := Prod.snd)
              (PolyT.snd
                (α := Data × List ℕ × Paths)
                (β := Data)
                (γ := List ℕ × List (List ℕ))
                (f := fun (x : Data × List ℕ × Paths) => x)
                (PolyT.id' (α := Data × List ℕ × Paths)))))))
theorem len_split {α : Type} [Enc α] (test : α → Bool) (xs : List α) :
    len (xs.filter test) + len (xs.filter (fun x => !test x)) = len xs + 2 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : test a <;> simp [h,len_cons] <;> omega
theorem sorted_poly : PolyT sortedPaths := by
  have hl := legal_poly
  have cand : PolyT (fun g : Data => (candidates g).filter (legal g)) :=
    PolyT.filter (f:=legal) hl candidates_poly
  obtain ⟨t,ht,_,hm⟩ := PolyT.len_bound cand
  unfold sortedPaths
  refine PolyT.foldr_add (g:=insertPath) cand (PolyT.const []) insert_poly ⟨fun n => t n+2,ht.add (PB.const 2),?_⟩
  intro g xs p hp
  have pb := (len_le_of_mem hp).trans (hm g)
  let test := fun q => decide (pathScore g q < pathScore g p)
  have sp := len_split test xs
  have ap := len_append (xs.filter test) (p :: xs.filter (fun q => !test q))
  change len (xs.filter test ++ p :: xs.filter (fun q => !test q)) ≤ _
  rw [len_cons] at ap
  change len p ≤ t (len g) at pb
  change len (xs.filter test ++ p :: xs.filter (fun q => !test q)) ≤ len xs+(t (len g)+2)
  omega
theorem sep_poly : PolyT (fun t : List ℕ × List ℕ => separateV t.1 t.2) := by
  unfold separateV
  exact (
      PolyT.all
        (α := List ℕ × List ℕ)
        (β := ℕ × ℕ)
        (f := fun (x : List ℕ × List ℕ) (e : ℕ × ℕ) => (x.2.zip x.2.tail).all fun (f : ℕ × ℕ) => e != f && (e.2, e.1) != f)
        (l := fun (x : List ℕ × List ℕ) => x.1.zip x.1.tail)
        (PolyT.all
          (α := (List ℕ × List ℕ) × ℕ × ℕ)
          (β := ℕ × ℕ)
          (f := fun (x : (List ℕ × List ℕ) × ℕ × ℕ) (f : ℕ × ℕ) => x.2 != f && (x.2.2, x.2.1) != f)
          (l := fun (x : (List ℕ × List ℕ) × ℕ × ℕ) => x.1.2.zip x.1.2.tail)
          (PolyT.and'
            (α := ((List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ)
            (f := fun (x : ((List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ) => x.1.2 != x.2)
            (g := fun (x : ((List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ) => (x.1.2.2, x.1.2.1) != x.2)
            (PolyT.bne'
              (α := ((List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ)
              (β := ℕ × ℕ)
              (f := fun (x : ((List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ) => x.1.2)
              (g := Prod.snd)
              (PolyT.snd
                (α := ((List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ)
                (β := List ℕ × List ℕ)
                (γ := ℕ × ℕ)
                (f := Prod.fst)
                (PolyT.fst
                  (α := ((List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ)
                  (β := (List ℕ × List ℕ) × ℕ × ℕ)
                  (γ := ℕ × ℕ)
                  (f := fun (x : ((List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ) => x)
                  (PolyT.id' (α := ((List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ))))
              (PolyT.snd
                (α := ((List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ)
                (β := (List ℕ × List ℕ) × ℕ × ℕ)
                (γ := ℕ × ℕ)
                (f := fun (x : ((List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ) => x)
                (PolyT.id' (α := ((List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ))))
            (PolyT.bne'
              (α := ((List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ)
              (β := ℕ × ℕ)
              (f := fun (x : ((List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ) => (x.1.2.2, x.1.2.1))
              (g := Prod.snd)
              (PolyT.prodMk
                (α := ((List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ)
                (β := ℕ)
                (γ := ℕ)
                (f := fun (x : ((List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ) => x.1.2.2)
                (g := fun (x : ((List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ) => x.1.2.1)
                (PolyT.snd
                  (α := ((List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ)
                  (β := ℕ)
                  (γ := ℕ)
                  (f := fun (x : ((List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ) => x.1.2)
                  (PolyT.snd
                    (α := ((List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ)
                    (β := List ℕ × List ℕ)
                    (γ := ℕ × ℕ)
                    (f := Prod.fst)
                    (PolyT.fst
                      (α := ((List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ)
                      (β := (List ℕ × List ℕ) × ℕ × ℕ)
                      (γ := ℕ × ℕ)
                      (f := fun (x : ((List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ) => x)
                      (PolyT.id' (α := ((List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ)))))
                (PolyT.fst
                  (α := ((List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ)
                  (β := ℕ)
                  (γ := ℕ)
                  (f := fun (x : ((List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ) => x.1.2)
                  (PolyT.snd
                    (α := ((List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ)
                    (β := List ℕ × List ℕ)
                    (γ := ℕ × ℕ)
                    (f := Prod.fst)
                    (PolyT.fst
                      (α := ((List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ)
                      (β := (List ℕ × List ℕ) × ℕ × ℕ)
                      (γ := ℕ × ℕ)
                      (f := fun (x : ((List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ) => x)
                      (PolyT.id' (α := ((List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ))))))
              (PolyT.snd
                (α := ((List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ)
                (β := (List ℕ × List ℕ) × ℕ × ℕ)
                (γ := ℕ × ℕ)
                (f := fun (x : ((List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ) => x)
                (PolyT.id' (α := ((List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ)))))
          (PolyT.zip
            (α := (List ℕ × List ℕ) × ℕ × ℕ)
            (β := ℕ)
            (γ := ℕ)
            (l := fun (x : (List ℕ × List ℕ) × ℕ × ℕ) => x.1.2)
            (l' := fun (x : (List ℕ × List ℕ) × ℕ × ℕ) => x.1.2.tail)
            (PolyT.snd
              (α := (List ℕ × List ℕ) × ℕ × ℕ)
              (β := List ℕ)
              (γ := List ℕ)
              (f := Prod.fst)
              (PolyT.fst
                (α := (List ℕ × List ℕ) × ℕ × ℕ)
                (β := List ℕ × List ℕ)
                (γ := ℕ × ℕ)
                (f := fun (x : (List ℕ × List ℕ) × ℕ × ℕ) => x)
                (PolyT.id' (α := (List ℕ × List ℕ) × ℕ × ℕ))))
            (PolyT.tail
              (α := (List ℕ × List ℕ) × ℕ × ℕ)
              (β := ℕ)
              (l := fun (x : (List ℕ × List ℕ) × ℕ × ℕ) => x.1.2)
              (PolyT.snd
                (α := (List ℕ × List ℕ) × ℕ × ℕ)
                (β := List ℕ)
                (γ := List ℕ)
                (f := Prod.fst)
                (PolyT.fst
                  (α := (List ℕ × List ℕ) × ℕ × ℕ)
                  (β := List ℕ × List ℕ)
                  (γ := ℕ × ℕ)
                  (f := fun (x : (List ℕ × List ℕ) × ℕ × ℕ) => x)
                  (PolyT.id' (α := (List ℕ × List ℕ) × ℕ × ℕ)))))))
        (PolyT.zip
          (α := List ℕ × List ℕ)
          (β := ℕ)
          (γ := ℕ)
          (l := Prod.fst)
          (l' := fun (x : List ℕ × List ℕ) => x.1.tail)
          (PolyT.fst
            (α := List ℕ × List ℕ)
            (β := List ℕ)
            (γ := List ℕ)
            (f := fun (x : List ℕ × List ℕ) => x)
            (PolyT.id' (α := List ℕ × List ℕ)))
          (PolyT.tail
            (α := List ℕ × List ℕ)
            (β := ℕ)
            (l := Prod.fst)
            (PolyT.fst
              (α := List ℕ × List ℕ)
              (β := List ℕ)
              (γ := List ℕ)
              (f := fun (x : List ℕ × List ℕ) => x)
              (PolyT.id' (α := List ℕ × List ℕ))))))
theorem eligible_poly : PolyT (fun t : Paths × List ℕ => eligible t.1 t.2) := by
  have sep := sep_poly
  unfold eligible
  exact (
      PolyT.all
        (α := Paths × List ℕ)
        (β := List ℕ)
        (f := fun (x : Paths × List ℕ) (p : List ℕ) => separateV p x.2)
        (l := Prod.fst)
        (PolyT.comp
          (α := (Paths × List ℕ) × List ℕ)
          (β := List ℕ × List ℕ)
          (γ := Bool)
          (f := fun (p0p1 : List ℕ × List ℕ) => separateV p0p1.1 p0p1.2)
          (g := fun (p : (Paths × List ℕ) × List ℕ) => (p.2, p.1.2))
          (sep)
          (PolyT.prodMk
            (α := (Paths × List ℕ) × List ℕ)
            (β := List ℕ)
            (γ := List ℕ)
            (f := Prod.snd)
            (g := fun (x : (Paths × List ℕ) × List ℕ) => x.1.2)
            (PolyT.snd
              (α := (Paths × List ℕ) × List ℕ)
              (β := Paths × List ℕ)
              (γ := List ℕ)
              (f := fun (x : (Paths × List ℕ) × List ℕ) => x)
              (PolyT.id' (α := (Paths × List ℕ) × List ℕ)))
            (PolyT.snd
              (α := (Paths × List ℕ) × List ℕ)
              (β := Paths)
              (γ := List ℕ)
              (f := Prod.fst)
              (PolyT.fst
                (α := (Paths × List ℕ) × List ℕ)
                (β := Paths × List ℕ)
                (γ := List ℕ)
                (f := fun (x : (Paths × List ℕ) × List ℕ) => x)
                (PolyT.id' (α := (Paths × List ℕ) × List ℕ))))))
        (PolyT.fst
          (α := Paths × List ℕ)
          (β := List (List ℕ))
          (γ := List ℕ)
          (f := fun (x : Paths × List ℕ) => x)
          (PolyT.id' (α := Paths × List ℕ))))
theorem greedy_poly : PolyT (fun xs => greedy xs []) := by
  have hl := eligible_poly
  unfold greedy
  refine PolyT.foldl_add (g:=fun (_ : Paths) s q => if eligible s q then q::s else s)
    PolyT.id' (PolyT.const []) (by exact (
        PolyT.ite'
          (α := Paths × Paths × List ℕ)
          (β := Paths)
          (c := fun (x : Paths × Paths × List ℕ) => eligible x.2.1 x.2.2 = true)
          (f := fun (x : Paths × Paths × List ℕ) => x.2.2 :: x.2.1)
          (g := fun (x : Paths × Paths × List ℕ) => x.2.1)
          (PolyT.decide_eq_true
            (α := Paths × Paths × List ℕ)
            (f := fun (x : Paths × Paths × List ℕ) => eligible x.2.1 x.2.2)
            (PolyT.comp
              (α := Paths × Paths × List ℕ)
              (β := Paths × List ℕ)
              (γ := Bool)
              (f := fun (x0x1 : Paths × List ℕ) => eligible x0x1.1 x0x1.2)
              (g := fun (x : Paths × Paths × List ℕ) => (x.2.1, x.2.2))
              (hl)
              (PolyT.prodMk
                (α := Paths × Paths × List ℕ)
                (β := Paths)
                (γ := List ℕ)
                (f := fun (x : Paths × Paths × List ℕ) => x.2.1)
                (g := fun (x : Paths × Paths × List ℕ) => x.2.2)
                (PolyT.fst
                  (α := Paths × Paths × List ℕ)
                  (β := Paths)
                  (γ := List ℕ)
                  (f := Prod.snd)
                  (PolyT.snd
                    (α := Paths × Paths × List ℕ)
                    (β := Paths)
                    (γ := Paths × List ℕ)
                    (f := fun (x : Paths × Paths × List ℕ) => x)
                    (PolyT.id' (α := Paths × Paths × List ℕ))))
                (PolyT.snd
                  (α := Paths × Paths × List ℕ)
                  (β := Paths)
                  (γ := List ℕ)
                  (f := Prod.snd)
                  (PolyT.snd
                    (α := Paths × Paths × List ℕ)
                    (β := Paths)
                    (γ := Paths × List ℕ)
                    (f := fun (x : Paths × Paths × List ℕ) => x)
                    (PolyT.id' (α := Paths × Paths × List ℕ)))))))
          (PolyT.cons'
            (α := Paths × Paths × List ℕ)
            (β := List ℕ)
            (f := fun (x : Paths × Paths × List ℕ) => x.2.2)
            (l := fun (x : Paths × Paths × List ℕ) => x.2.1)
            (PolyT.snd
              (α := Paths × Paths × List ℕ)
              (β := Paths)
              (γ := List ℕ)
              (f := Prod.snd)
              (PolyT.snd
                (α := Paths × Paths × List ℕ)
                (β := Paths)
                (γ := Paths × List ℕ)
                (f := fun (x : Paths × Paths × List ℕ) => x)
                (PolyT.id' (α := Paths × Paths × List ℕ))))
            (PolyT.fst
              (α := Paths × Paths × List ℕ)
              (β := List (List ℕ))
              (γ := List ℕ)
              (f := Prod.snd)
              (PolyT.snd
                (α := Paths × Paths × List ℕ)
                (β := Paths)
                (γ := List (List ℕ) × List ℕ)
                (f := fun (x : Paths × Paths × List ℕ) => x)
                (PolyT.id' (α := Paths × Paths × List ℕ)))))
          (PolyT.fst
            (α := Paths × Paths × List ℕ)
            (β := Paths)
            (γ := List ℕ)
            (f := Prod.snd)
            (PolyT.snd
              (α := Paths × Paths × List ℕ)
              (β := Paths)
              (γ := Paths × List ℕ)
              (f := fun (x : Paths × Paths × List ℕ) => x)
              (PolyT.id' (α := Paths × Paths × List ℕ)))))) ⟨fun n => n+2,PB.id'.add (PB.const 2),?_⟩
  intro xs s q hq; have bound := len_le_of_mem hq
  split <;> simp [len_cons] <;> omega
theorem algorithm_poly : PolyT algorithm :=
  PolyT.reverse (PolyT.comp (g:=sortedPaths) greedy_poly sorted_poly)
end ForestModel

open Groundwork OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs ForestModel in
theorem OMA.solution : OMA.R_opg_approximation_ratio_for_k_outerplanar_graphs_R1.H1 := by
  refine ⟨2,fun I => algorithm (datum I),by decide,?_,algorithm_spec⟩
  apply ForestWire.via_tokens encodeInput encodePaths _ (fun s => emit (algorithm (decode s)))
  · exact PolyT.comp (f:=emit) (g:=fun s => algorithm (decode s)) emit_poly
      (PolyT.comp (f:=algorithm) (g:=decode) algorithm_poly decode_poly)
  · intro I; rw [decode_spec,emit_spec]
