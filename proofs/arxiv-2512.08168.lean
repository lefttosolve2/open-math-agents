import OMAStatements.S_arxiv_2512_08168
import Mathlib.Tactic
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Reflection
import Mathlib.Order.Grade
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Palindrome
import Mathlib.Data.List.Sublists
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.Coxeter.Inversion
import Mathlib.Tactic.Group

/-!
Whole-root proof of Gaetz--Gao Conjecture 1.3, arXiv:2512.08168.
The new argument is the erasure-monoid lattice theorem D8Erasure.Data.lattice_closed,
its own 0-Hecke construction, and the exact BP equivalence in D8Hecke.

Credited ingredients: Ming Yean Lim (@mlyean), lean-coxeter, Apache-2.0,
pinned 090860845785119b69b0cb4330e3fd0aca1da639. Basic, permutation and geometric
representations, strong exchange and Bruhat/lifting properties are reused below;
original copyright headers are retained. The remaining proof is our own work.
@JohannesDav's 2026-11-30 15:43 note gave the standard Bruhat-maximum BP criterion;
that observation is credited, not claimed as a new result. The type-free erasure
and shortening argument is our contribution. The statement is @AkiRA-COM-FP #70018.
-/

noncomputable instance d8ClassicalDecision (P : Prop) : Decidable P :=
  Classical.propDecidable P


/-!
Reusable INGREDIENTS credited to Ming Yean Lim (@mlyean), Apache-2.0,
https://github.com/mlyean/lean-coxeter/tree/090860845785119b69b0cb4330e3fd0aca1da639
Basic, PermutationRepresentation, StrongExchange and List lemmas.
The original copyright headers are retained below; full license is archived.
Ported to the pinned Mathlib and the required single-file format. These source
theorems are credited ingredients of the independent BP proof below.
-/
/-
Copyright (c) 2026 Ming Yean Lim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ming Yean Lim
-/


/-!
# Coxeter groups

We build upon the theory of Coxeter systems currently available in `mathlib`.

## Main definitions

* `Coxeter.CoxeterGroup`
* `Coxeter.ReducedWord`
-/



/- Compatibility instances for the pinned Mathlib's generic iteration lemmas. -/
local instance d8LinearMapOne {V : Type*} [AddCommGroup V] [Module ℝ V] :
    IsOneApplyEqSelf (V →ₗ[ℝ] V) V := ⟨fun _ => rfl⟩
local instance d8LinearMapMul {V : Type*} [AddCommGroup V] [Module ℝ V] :
    IsMulApplyEqComp (V →ₗ[ℝ] V) V := ⟨fun _ _ _ => rfl⟩
local instance d8LinearEquivOne {V : Type*} [AddCommGroup V] [Module ℝ V] :
    IsOneApplyEqSelf (V ≃ₗ[ℝ] V) V := ⟨fun _ => rfl⟩
local instance d8LinearEquivMul {V : Type*} [AddCommGroup V] [Module ℝ V] :
    IsMulApplyEqComp (V ≃ₗ[ℝ] V) V := ⟨fun _ _ _ => rfl⟩

namespace Coxeter

class CoxeterGroup (W : Type*) extends Group W where
  B : Type*
  M : CoxeterMatrix B
  cs : CoxeterSystem M W

open List CoxeterSystem CoxeterGroup

variable {W : Type*} [CoxeterGroup W]

section

@[simp]
theorem isReduced_nil : cs.IsReduced ([] : List (B W)) := by
  unfold CoxeterSystem.IsReduced
  rw [wordProd_nil, length_one, length_nil]

@[simp]
theorem isReduced_singleton (i : B W) : cs.IsReduced [i] := by
  unfold CoxeterSystem.IsReduced
  rw [wordProd_singleton, length_simple, length_cons, length_nil, zero_add]

theorem isReduced_cons {ω : List (B W)} (hω : cs.IsReduced ω) (i : B W) :
  cs.IsReduced (i :: ω) ↔ ¬ cs.IsLeftDescent (cs.wordProd ω) i := by
  unfold CoxeterSystem.IsReduced
  rw [not_isLeftDescent_iff, wordProd_cons, length_cons, hω]

theorem not_isReduced_cons {ω : List (B W)} (hω : cs.IsReduced ω) (i : B W) :
  ¬ cs.IsReduced (i :: ω) ↔ cs.IsLeftDescent (cs.wordProd ω) i := (isReduced_cons hω i).not_left

theorem isReduced_of_append_left {μ ω : List (B W)} (h : cs.IsReduced (μ ++ ω)) : cs.IsReduced μ :=
  take_left.subst (h.take (μ.length))

theorem isReduced_of_append_right {μ ω : List (B W)} (h : cs.IsReduced (μ ++ ω)) : cs.IsReduced ω :=
  drop_left.subst (h.drop (μ.length))

theorem tail_leftInvSeq (i : B W) (ω : List (B W)) :
  tail (cs.leftInvSeq (i :: ω)) = map (MulAut.conj (cs.simple i)) (cs.leftInvSeq ω) := rfl

theorem leftInvSeq_append (μ ω : List (B W)) :
  cs.leftInvSeq (μ ++ ω)
  = cs.leftInvSeq μ ++ map (MulAut.conj (cs.wordProd μ)) (cs.leftInvSeq ω) := by
  induction μ with
  | nil => simp
  | cons i μ ih =>
      simp [leftInvSeq, ih, wordProd_cons]

theorem tail_alternatingWord (i j : B W) (p : ℕ) :
  tail (alternatingWord i j (p + 1)) = alternatingWord i j p := by
  rw [alternatingWord_succ']
  rfl

theorem drop_alternatingWord (i j : B W) (p q : ℕ) :
  drop p (alternatingWord i j (p + q)) = alternatingWord i j q := by
  induction p generalizing q with
  | zero => simp
  | succ p ih =>
      rw [←tail_drop, add_assoc]
      nth_rw 2 [add_comm]
      rw [ih (q + 1)]
      apply tail_alternatingWord

theorem alternatingWord_even_add (i i' : B W) (k m : ℕ) :
  alternatingWord i i' (2 * k + m) = alternatingWord i i' m ++ alternatingWord i i' (2 * k) := by
  induction m generalizing i i' with
  | zero => simp [alternatingWord]
  | succ n ih =>
      rw [←add_assoc, alternatingWord_succ, alternatingWord_succ, ih]
      simp only [concat_eq_append, append_assoc, cons_append, nil_append, append_cancel_left_eq]
      rw [←concat_eq_append, ←alternatingWord_succ, alternatingWord_succ']
      simp

theorem reverse_alternatingWord (i i' : B W) (k : ℕ) :
  (alternatingWord i i' (2 * k)).reverse = alternatingWord i' i (2 * k) := by
  induction k with
  | zero =>
      simp [alternatingWord]
  | succ k ih =>
      rw [mul_add]
      simp only [alternatingWord, concat_eq_append, append_assoc, cons_append,
        nil_append, reverse_append, reverse_cons, reverse_nil]
      rw [ih]
      trans alternatingWord i' i (2 * k + 2)
      · rw [alternatingWord_succ', alternatingWord_succ']
        simp
      · simp [alternatingWord]

@[simp]
theorem simple_ne_one (i : B W) : cs.simple i ≠ 1 := by
  apply_fun cs.length
  simp

theorem not_isLeftInversion_one (t : W) : ¬ cs.IsLeftInversion 1 t := by
  intro ⟨_, h⟩
  rw [length_one] at h
  exact Nat.not_lt_zero _ h

theorem not_isRightInversion_one (t : W) : ¬ cs.IsRightInversion 1 t := by
  intro ⟨_, h⟩
  rw [length_one] at h
  exact Nat.not_lt_zero _ h

end

section

/-! ### Reduced words -/

def ReducedWord (w : W) := {ω : List (B W) // cs.IsReduced ω ∧ w = cs.wordProd ω}

variable {w : W}

instance : CoeOut (ReducedWord w) (List (B W)) where
  coe := Subtype.val

instance : Nonempty (ReducedWord w) := nonempty_subtype.mpr (cs.exists_isReduced w)

namespace ReducedWord

@[simp]
def reverse (ω : ReducedWord w) : ReducedWord w⁻¹ :=
  ⟨ω.val.reverse, ω.prop.1.reverse, (congr_arg Inv.inv ω.prop.2).trans (cs.wordProd_reverse _).symm⟩

theorem length_eq (ω : ReducedWord w) : ω.val.length = cs.length w := by
  rw [←ω.property.1, ←ω.property.2]

theorem wordProd_eq (ω : ReducedWord w) : cs.wordProd ω = w := ω.property.2.symm

end ReducedWord

end

end Coxeter

/-
Copyright (c) 2026 Ming Yean Lim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ming Yean Lim
-/


/-!
# Permutation representation of Coxeter groups

This file defines the permutation representation of a Coxeter group.

## Main definitions

* `Coxeter.ReflectionSet`
* `Coxeter.AbstractRootSet`
* `Coxeter.permRep`
* `Coxeter.eta`

## Main statements

* `Coxeter.eta_spec`
* `Coxeter.permRep_eq`
* `Coxeter.permRep_inj`

## References

* [bjorner2005] A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*
-/


namespace Coxeter

open Function List CoxeterSystem CoxeterGroup

def ReflectionSet (W : Type*) [CoxeterGroup W] : Type _ := {t : W // cs.IsReflection t}

abbrev AbstractRootSet (W : Type*) [CoxeterGroup W] : Type _ := ReflectionSet W × ZMod 2

variable {W : Type*} [CoxeterGroup W]

/-- Induction principle for reflections -/
theorem ReflectionSet.induction {motive : ReflectionSet W → Prop}
  (simple : ∀ (i : B W), motive (⟨cs.simple i, cs.isReflection_simple i⟩))
  (conj : ∀ (t : ReflectionSet W) (i : B W), motive t →
    motive (⟨cs.simple i * t.val * (cs.simple i)⁻¹, t.prop.conj (cs.simple i)⟩))
  (t : ReflectionSet W) : motive t := by
  obtain ⟨t, w, i, hi⟩ := t
  subst hi
  induction w using (@cs W).simple_induction_left with
  | one =>
      simp only [one_mul, inv_one, mul_one]
      exact simple i
  | mul_simple_left w j h =>
      apply Eq.subst _ (conj _ j h)
      group

noncomputable section construction

/-! ### Construction of the permutation representation -/

open scoped Classical in
def etaAux (ω : List (B W)) (t : W) : ZMod 2 := count t (cs.leftInvSeq ω)

theorem etaAux_append (μ ω : List (B W)) (t : W) :
  etaAux (μ ++ ω) t = etaAux μ t + etaAux ω ((cs.wordProd μ)⁻¹ * t * cs.wordProd μ) := by
  unfold etaAux
  classical rw [leftInvSeq_append, count_append, Nat.cast_add, add_right_inj,
    count_eq_countP, count_eq_countP, countP_map]
  congr
  ext w
  simp only [comp_apply, MulAut.conj_apply, beq_eq_beq]
  rw [mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq]

def permRepAux (ω : List (B W)) (r : AbstractRootSet W) : AbstractRootSet W :=
  ⟨⟨MulAut.conj (cs.wordProd ω) r.1.val, r.1.prop.conj _⟩, r.2 + etaAux ω.reverse r.1.val⟩

theorem permRepAux_nil : permRepAux ([] : List (B W)) = id := by
  unfold permRepAux etaAux
  simp
  rfl

theorem permRepAux_append (ω₁ ω₂ : List (B W)) :
  permRepAux (ω₁ ++ ω₂) = permRepAux ω₁ ∘ permRepAux ω₂ := by
  funext r
  simp only [permRepAux, Function.comp]
  dsimp
  rw [add_assoc, reverse_append, etaAux_append, wordProd_reverse, inv_inv]
  congr 2
  rw [wordProd_append]
  group

theorem permRepAux_cons (i : B W) (ω : List (B W)) :
  permRepAux (i :: ω) = permRepAux [i] ∘ permRepAux ω := by
  rw [←singleton_append, permRepAux_append]

theorem permRepAux_alternatingWord (i i' : B W) :
  permRepAux (alternatingWord i i' (2 * M i i')) = id := by
  funext r
  unfold permRepAux
  apply Prod.ext
  · simp [prod_alternatingWord_eq_mul_pow]
    rfl
  · unfold etaAux
    rw [id_eq, add_eq_left, reverse_alternatingWord, ZMod.natCast_eq_zero_iff]
    let p := M i i'
    suffices h : take p (cs.leftInvSeq (alternatingWord i' i (2 * p)))
      = drop p (cs.leftInvSeq (alternatingWord i' i (2 * p))) by
      classical rw [←take_append_drop p (cs.leftInvSeq (alternatingWord i' i (2 * p))),
        count_append, h, ←two_mul]
      apply dvd_mul_right
    rw [ext_get_iff]
    simp only [length_take, length_drop, length_leftInvSeq, length_alternatingWord]
    constructor
    · lia
    · intro n h _
      rw [lt_inf_iff] at h
      simp only [get_eq_getElem, getElem_take, getElem_drop]
      rw [cs.getElem_leftInvSeq_alternatingWord _ _ _ _ h.2,
        cs.getElem_leftInvSeq_alternatingWord _ _ _ _ (by lia),
        show 2 * (p + n) + 1 = (2 * p) + (2 * n + 1) by ring]
      nth_rw 2 [alternatingWord_even_add]
      rw [wordProd_append, left_eq_mul, prod_alternatingWord_eq_mul_pow]
      simp [p]

theorem permRepAux_singleton_involutive (i : B W) : Involutive (permRepAux [i]) := by
  suffices h : permRepAux [i] ∘ permRepAux [i] = id from congr_fun h
  rw [←permRepAux_cons]
  have h := permRepAux_alternatingWord i i
  rwa [CoxeterMatrix.diagonal] at h

def permRepAux_equiv (i : B W) : Equiv.Perm (AbstractRootSet W) :=
    Function.Involutive.toPerm _ (permRepAux_singleton_involutive i)

theorem permRepAux_iterate (i i' : B W) (k : ℕ) :
  (permRepAux [i, i'])^[k] = permRepAux (alternatingWord i i' (2 * k)) := by
  induction k with
  | zero =>
      rw [iterate_zero, alternatingWord, permRepAux_nil]
  | succ k ih =>
      rw [iterate_succ, ih, ←permRepAux_append, mul_add]
      simp [alternatingWord]

theorem permRepAux_liftable : (@M W).IsLiftable permRepAux_equiv := by
  intro i i'
  rw [←Equiv.coe_inj]
  change ((permRepAux [i]) ∘ (permRepAux [i']))^[M i i'] = id
  rw [←permRepAux_cons, permRepAux_iterate i i' (M i i'), permRepAux_alternatingWord]

/-- Bjorner--Brenti Theorem 1.3.2 (i): extension -/
def permRep : W →* Equiv.Perm (AbstractRootSet W) := cs.lift ⟨permRepAux_equiv, permRepAux_liftable⟩

open scoped Classical in
def eta (w t : W) : ZMod 2 := count t (cs.leftInvSeq (cs.wordProd_surjective w).choose)

end construction


theorem permRep_wordProd_eq_permRepAux (ω : List (B W)) :
  permRep (cs.wordProd ω) = permRepAux ω := by
  induction ω with
  | nil =>
      rw [wordProd_nil, map_one, Equiv.Perm.coe_one, permRepAux_nil]
  | cons i is ih =>
      rw [permRepAux_cons, wordProd_cons, map_mul, Equiv.Perm.coe_mul, ih,
        permRep, lift_apply_simple]
      rfl

/-! ### Properties of $eta$ -/

open scoped Classical in
theorem eta_spec (ω : List (B W)) (t : W) : eta (cs.wordProd ω) t = count t (cs.leftInvSeq ω) := by
  wlog ht : cs.IsReflection t
  · unfold eta
    repeat rw [count_eq_zero_of_not_mem ((cs.isReflection_of_mem_leftInvSeq _).mt ht)]
  · have h : permRep (cs.wordProd ((cs.wordProd_surjective (cs.wordProd ω))).choose.reverse)
      (⟨t, ht⟩, 0) = permRep (cs.wordProd ω.reverse) (⟨t, ht⟩, 0) := by
      congr 2
      rw [wordProd_reverse, wordProd_reverse, inv_inj]
      exact (cs.wordProd_surjective _).choose_spec
    rw [permRep_wordProd_eq_permRepAux, permRep_wordProd_eq_permRepAux] at h
    apply_fun Prod.snd at h
    simp [permRepAux, etaAux] at h
    assumption

theorem eta_mul (u w t : W) : eta (u * w) t = eta u t + eta w (u⁻¹ * t * u) := by
  have ⟨μ, hμ⟩ := cs.wordProd_surjective u
  have ⟨ω, hω⟩ := cs.wordProd_surjective w
  subst hμ hω
  rw [←wordProd_append, eta_spec, eta_spec, eta_spec]
  apply etaAux_append

@[simp]
theorem eta_simple_self (i : B W) : eta (cs.simple i) (cs.simple i) = 1 := by
  nth_rw 1 [←cs.wordProd_singleton i]
  classical rw [eta_spec, leftInvSeq_singleton, count_singleton_self, Nat.cast_one]

theorem eta_reflection_self {t : W} (ht : cs.IsReflection t) : eta t t = 1 := by
  let t' : ReflectionSet W := ⟨t, ht⟩
  change eta t'.val t'.val = 1
  induction t' using ReflectionSet.induction with
  | simple i => apply eta_simple_self
  | conj t i ih =>
      dsimp
      have h1 := (eta_mul (cs.simple i) (cs.simple i * t.val * (cs.simple i)⁻¹) t.val)
      conv at h1 in cs.simple i * (cs.simple i * t.val * (cs.simple i)⁻¹) =>
        rw [mul_assoc, inv_simple, simple_mul_simple_cancel_left]
      nth_rw 2 [inv_simple] at h1
      nth_rw 6 [←inv_simple] at h1
      have h2 := eta_mul t.val (cs.simple i) t.val
      rw [inv_mul_cancel, one_mul, ih] at h2
      rw [h2, add_comm, add_right_inj] at h1
      exact h1.symm

theorem isLeftInversion_of_eta_eq_one {w t : W} (h : eta w t = 1) : cs.IsLeftInversion w t := by
  have ⟨ω, hω1, hω2⟩ := cs.exists_isReduced w
  subst hω2
  apply cs.isLeftInversion_of_mem_leftInvSeq hω1
  classical rw [eta_spec, hω1.nodup_leftInvSeq.count] at h
  simpa using h

theorem not_isLeftInversion_of_eta_eq_zero {w t : W} (h : eta w t = 0) :
  ¬ cs.IsLeftInversion w t := by
  wlog ht : cs.IsReflection t
  · exact And.left.mt ht
  · rw [←ht.isLeftInversion_mul_right_iff]
    apply isLeftInversion_of_eta_eq_one
    rw [eta_mul]
    simp [eta_reflection_self ht, h]

theorem eta_eq_one_iff {t w : W} : eta w t = 1 ↔ cs.IsLeftInversion w t := by
  match h : eta w t with
  | 0 => simp [not_isLeftInversion_of_eta_eq_zero h]
  | 1 => simp [isLeftInversion_of_eta_eq_one h]

theorem eta_eq_zero_iff {t w : W} : eta w t = 0 ↔ ¬ cs.IsLeftInversion w t := by
  rw [←eta_eq_one_iff]
  generalize eta w t = a
  revert a
  decide

/-! ### Properties of the permutation representation -/

theorem permRep_eq (w : W) (r : AbstractRootSet W) :
  permRep w r = ⟨⟨MulAut.conj w r.1.val, r.1.prop.conj _⟩, r.2 + eta w⁻¹ r.1.val⟩ := by
  have ⟨ω, hω1, hω2⟩ := cs.exists_isReduced w
  subst hω2
  rw [permRep_wordProd_eq_permRepAux, ←wordProd_reverse, eta_spec]
  rfl

theorem permRep_inv_eq (w : W) (r : AbstractRootSet W) :
  permRep w⁻¹ r = ⟨⟨MulAut.conj w⁻¹ r.1.val, r.1.prop.conj _⟩, r.2 + eta w r.1.val⟩ := by
  rw [permRep_eq, inv_inv]

/-- Bjorner--Brenti Theorem 1.3.2 (i): injectivity -/
theorem permRep_inj : Injective (@permRep W _) := by
  rw [injective_iff_map_eq_one]
  intro w hw
  have ⟨ω, hω1, hω2⟩ := cs.exists_isReduced w⁻¹
  rw [inv_eq_iff_eq_inv] at hω2
  subst hω2
  cases ω with
  | nil => simp
  | cons i is =>
      have h := congr_arg Prod.snd <|
        permRep_inv_eq (cs.wordProd (i :: is)) ⟨⟨cs.simple i, cs.isReflection_simple i⟩, 0⟩
      classical rw [hw, Equiv.Perm.coe_one, zero_add, eta_spec,
        count_eq_one_of_mem hω1.nodup_leftInvSeq (Mem.head _)] at h
      change 0 = 1 at h
      contradiction

/-- Bjorner--Brenti Theorem 1.3.2 (ii) -/
theorem permRep_reflection (t : ReflectionSet W) (ε : ZMod 2) :
  permRep t.val (t, ε) = (t, ε + 1) := by
  rw [@permRep_eq _ _ t.val (t, ε), t.prop.inv]
  simp [eta_reflection_self t.prop]
  rfl

end Coxeter

/-
Copyright (c) 2026 Ming Yean Lim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ming Yean Lim
-/


/-! Lemmas about lists -/


namespace List

variable {α : Type*}

theorem drop_eraseIdx (l : List α) (i j : ℕ) :
  (drop i l).eraseIdx j = drop i (l.eraseIdx (i + j)) := by
  induction i generalizing l with
  | zero => simp
  | succ i ih =>
      cases l with
      | nil => simp
      | cons =>
          rw [add_right_comm]
          apply ih

theorem reverse_eraseIdx {l : List α} {i : ℕ} (hi : i < l.length) :
  l.reverse.eraseIdx i = (l.eraseIdx (l.length - i - 1)).reverse := by
  rw [←Nat.sub_ne_zero_iff_lt] at hi
  rw [eraseIdx_eq_take_drop_succ, eraseIdx_eq_take_drop_succ, take_reverse, drop_reverse,
    ←reverse_append, Nat.sub_one_add_one hi, Nat.sub_add_eq]

theorem finite_sublist (l : List α) : {l' : List α | l' <+ l}.Finite := by
  simpa [mem_sublists] using l.sublists.finite_toSet

end List

/-
Copyright (c) 2026 Ming Yean Lim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ming Yean Lim
-/


/-!
# Strong exchange

This file proves the strong exchange and related properties of Coxeter groups.

## Main statements

* `Coxeter.strong_exchange`
* `Coxeter.exchange_property`
* `Coxeter.deletion_property`
* `Coxeter.exists_reduced_subword`
* `Coxeter.card_of_isLeftInversion`

## References

* [bjorner2005] A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*
-/


namespace Coxeter

open List CoxeterSystem CoxeterGroup

variable {W : Type*} [CoxeterGroup W]

/-- Bjorner--Brenti Corollary 1.4.4 (a) implies (c) -/
theorem mem_leftInvSeq_of_isLeftInversion
  {ω : List (B W)} {t : W} (h : cs.IsLeftInversion (cs.wordProd ω) t) : t ∈ cs.leftInvSeq ω := by
  contrapose h
  classical rw [←eta_eq_zero_iff, eta_spec, count_eq_zero_of_not_mem h, Nat.cast_zero]

/-- Bjorner--Brenti Corollary 1.4.4 (a) iff (c) -/
theorem isLeftInversion_iff_mem_leftInvSeq {ω : List (B W)} (hω : cs.IsReduced ω) (t : W) :
  cs.IsLeftInversion (cs.wordProd ω) t ↔ t ∈ cs.leftInvSeq ω :=
  ⟨mem_leftInvSeq_of_isLeftInversion, cs.isLeftInversion_of_mem_leftInvSeq hω⟩

/-- Bjorner--Brenti Theorem 1.4.3 -/
theorem strong_exchange {ω : List (B W)} {t : W} (h : cs.IsLeftInversion (cs.wordProd ω) t) :
  ∃ i < ω.length, t * cs.wordProd ω = cs.wordProd (ω.eraseIdx i) := by
  apply mem_leftInvSeq_of_isLeftInversion at h
  rw [mem_iff_get] at h
  obtain ⟨i, hi⟩ := h
  exists i
  rw [←cs.length_leftInvSeq ω, ←hi, ←getD_leftInvSeq_mul_wordProd, getD_eq_get]
  exact ⟨i.prop, rfl⟩

theorem exchange_property {ω : List (B W)} {i : B W} (h : cs.IsLeftDescent (cs.wordProd ω) i) :
  ∃ j < ω.length, cs.simple i * cs.wordProd ω = cs.wordProd (ω.eraseIdx j) :=
  strong_exchange ⟨cs.isReflection_simple i, h⟩
/-- Bjorner--Brenti Proposition 1.4.7 -/
theorem deletion_property {ω : List (B W)} (hω : ¬ cs.IsReduced ω) :
  ∃ i j, i < j ∧ j < ω.length ∧ cs.wordProd ω = cs.wordProd ((ω.eraseIdx j).eraseIdx i) := by
  induction ω with
  | nil => exact absurd isReduced_nil hω
  | cons k ks ih =>
      by_cases h : cs.IsReduced ks
      · rw [not_isReduced_cons h k] at hω
        have ⟨j, h2, h3⟩ := exchange_property hω
        exists 0, j + 1
        rw [length_cons, eraseIdx_cons_succ, eraseIdx_zero, tail_cons, wordProd_cons,
          Nat.succ_lt_succ_iff]
        exact ⟨Nat.zero_lt_succ j, h2, h3⟩
      · have ⟨i, j, h2, h3, h4⟩ := ih h
        exists i + 1, j + 1
        rw [length_cons, eraseIdx_cons_succ, eraseIdx_cons_succ, wordProd_cons, wordProd_cons, h4,
          Nat.succ_lt_succ_iff, Nat.succ_lt_succ_iff]
        exact ⟨h2, h3, rfl⟩

/-- Bjorner--Brenti Corollary 1.4.8 (i) -/
theorem exists_reduced_subword (ω : List (B W)) :
  ∃ (ω' : List (B W)), ω' <+ ω ∧ cs.IsReduced ω' ∧ cs.wordProd ω = cs.wordProd ω' := by
  induction ω using Nat.strongRecMeasure length with | ind ω ih =>
  by_cases h : cs.IsReduced ω
  · exists ω
  · have ⟨i, j, _, _, h2⟩ := deletion_property h
    have ⟨ω', h3, h4, h5⟩ := ih ((ω.eraseIdx j).eraseIdx i) (by grind)
    exists ω'
    rw [h2, h5]
    refine ⟨?_, h4, rfl⟩
    calc
      ω' <+ (ω.eraseIdx j).eraseIdx i := h3
      _ <+ (ω.eraseIdx j) := eraseIdx_sublist ..
      _ <+ ω := eraseIdx_sublist ..

theorem exists_reduced_subword' {w : W} {ω : List (B W)} (h : w = cs.wordProd ω) :
  ∃ (ω' : ReducedWord w), ω'.val <+ ω := by
  rw [h]
  have ⟨ω', _, h2, h3⟩ := exists_reduced_subword ω
  exists ⟨ω', h2, h3⟩

end Coxeter

/-
Copyright (c) 2026 Ming Yean Lim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ming Yean Lim
-/


/-!
# Bruhat order

This file defines the Bruhat order.

## Main definitions

* `Coxeter.le` : The Bruhat order
* `Coxeter.w₀` : The longest element

## Main statements

* `Coxeter.subword_property`
* `Coxeter.lifting_property`
* `Coxeter.length_mul_w₀`

## References

* [bjorner2005] A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*
-/


namespace Coxeter

open List Function CoxeterSystem CoxeterGroup

variable {W : Type*} [CoxeterGroup W]

inductive le : W → W → Prop
  | rfl (u : W) : le u u
  | step (u v w : W) (h1 : le u v) (h2 : cs.IsReflection (w * v⁻¹))
      (h3 : cs.length v < cs.length w) : le u w

instance : LE W where
  le := le

theorem length_le_of_le {u w : W} (h : u ≤ w) : cs.length u ≤ cs.length w := by
  induction h with
  | rfl => rfl
  | step _ _ _ _ h3 ih => exact ih.trans h3.le

theorem eq_of_le_of_length_ge {u w : W} (h : u ≤ w) (h2 : cs.length u ≥ cs.length w) : u = w := by
  cases h with
  | rfl => rfl
  | step v w h1 h2' h3 =>
      apply length_le_of_le at h1
      lia

theorem eq_of_le_of_length_eq {u w : W} (h : u ≤ w) (h2 : cs.length u = cs.length w) : u = w :=
  eq_of_le_of_length_ge h (ge_of_eq h2)

instance : PartialOrder W where
  le_refl := le.rfl
  le_trans u v w huv hvw := by
    induction hvw with
    | rfl => tauto
    | step v w _ h1 h2 ih => exact le.step u v w ih h1 h2
  le_antisymm u w h1 h2 := eq_of_le_of_length_ge h1 (length_le_of_le h2)

theorem lt_iff_le_and_length_lt (u w : W) : u < w ↔ u ≤ w ∧ cs.length u < cs.length w := by
  rw [lt_iff_le_and_ne, and_congr_right_iff, not_iff_comm, not_lt]
  intro h
  refine ⟨eq_of_le_of_length_ge h, ?_⟩
  intro h2
  rw [h2]

theorem monotone_length : Monotone (@cs W).length := by apply length_le_of_le

theorem strictMono_length : StrictMono (@cs W).length := by
  intro u w h
  exact ((lt_iff_le_and_length_lt u w).mp h).2

theorem reflection_mul_lt_self_iff {t : W} (ht : cs.IsReflection t) (w : W) :
  t * w < w ↔ cs.IsLeftInversion w t := by
  unfold IsLeftInversion
  rw [lt_iff_le_and_length_lt]
  simp only [ht, true_and, and_iff_right_iff_imp]
  apply le.step (t * w) (t * w) w (le.rfl _) _
  rwa [mul_inv_rev, mul_inv_cancel_left, ht.inv]

theorem lt_reflection_mul_self_iff {t : W} (ht : cs.IsReflection t) (w : W) :
  w < t * w ↔ ¬ cs.IsLeftInversion w t := by
  have h := reflection_mul_lt_self_iff ht (t * w)
  rwa [←mul_assoc, ht.mul_self, one_mul, ht.isLeftInversion_mul_right_iff] at h

theorem mul_reflection_lt_self_iff {t : W} (ht : cs.IsReflection t) (w : W) :
  w * t < w ↔ cs.IsRightInversion w t := by
  have h := reflection_mul_lt_self_iff (ht.conj w) w
  rw [inv_mul_cancel_right] at h
  rw [h]
  simp [IsLeftInversion, IsRightInversion]

theorem lt_self_mul_reflection_iff {t : W} (ht : cs.IsReflection t) (w : W) :
  w < w * t ↔ ¬ cs.IsRightInversion w t := by
  have h := mul_reflection_lt_self_iff ht (w * t)
  rwa [mul_assoc, ht.mul_self, mul_one, ht.isRightInversion_mul_left_iff] at h

theorem simple_mul_lt_self_iff (i : B W) (w : W) : cs.simple i * w < w ↔ cs.IsLeftDescent w i := by
  rw [reflection_mul_lt_self_iff (cs.isReflection_simple i),
    cs.isLeftInversion_simple_iff_isLeftDescent]

theorem lt_simple_mul_self_iff (i : B W) (w : W) :
  w < cs.simple i * w ↔ ¬ cs.IsLeftDescent w i := by
  rw [lt_reflection_mul_self_iff (cs.isReflection_simple i),
    cs.isLeftInversion_simple_iff_isLeftDescent]

theorem mul_simple_lt_self_iff (i : B W) (w : W) : w * cs.simple i < w ↔ cs.IsRightDescent w i := by
  rw [mul_reflection_lt_self_iff (cs.isReflection_simple i),
    cs.isRightInversion_simple_iff_isRightDescent]

theorem lt_self_mul_simple_iff (i : B W) (w : W) :
  w < w * cs.simple i ↔ ¬ cs.IsRightDescent w i := by
  rw [lt_self_mul_reflection_iff (cs.isReflection_simple i),
    cs.isRightInversion_simple_iff_isRightDescent]

theorem reflection_mul_lt_or_gt_self (w : W) {t : W} (ht : cs.IsReflection t) :
  t * w < w ∨ t * w > w := by
  rw [reflection_mul_lt_self_iff ht, gt_iff_lt, lt_reflection_mul_self_iff ht]
  apply Classical.em

theorem mul_reflection_lt_or_gt_self (w : W) {t : W} (ht : cs.IsReflection t) :
  w * t < w ∨ w * t > w := by
  rw [mul_reflection_lt_self_iff ht, gt_iff_lt, lt_self_mul_reflection_iff ht]
  apply Classical.em

instance : OrderBot W where
  bot := 1
  bot_le w := by
    have ⟨ω, hω1, hω2⟩ := cs.exists_isReduced w
    subst hω2
    induction ω with
    | nil => rw [wordProd_nil]
    | cons i is ih =>
        have h' : cs.IsReduced is := hω1.drop 1
        apply le_trans (ih h') (le_of_lt _)
        rwa [wordProd_cons, lt_simple_mul_self_iff, ←isReduced_cons h']

private theorem reduced_subword_extend_aux (α μ ω : List (B W))
  (hμ : cs.IsReduced (α ++ μ)) (hω : cs.IsReduced (α ++ ω)) (hsub : μ <+ ω) (hneq : μ ≠ ω) :
  ∃ (ν : List (B W)), ν <+ (α ++ ω) ∧ cs.wordProd ν > cs.wordProd (α ++ μ) ∧
    ν.length = (α ++ μ).length + 1 := by
  induction ω using Nat.strongRecMeasure length generalizing α μ with | ind ω ih =>
  cases hsub with
  | slnil => contradiction
  | @cons μ ω i hsub =>
      let t := cs.wordProd α * cs.simple i * (cs.wordProd α)⁻¹
      have ht : cs.IsReflection t := (cs.isReflection_simple i).conj _
      by_cases! h1 : cs.IsLeftInversion (cs.wordProd (α ++ μ)) t
      · rw [isLeftInversion_iff_mem_leftInvSeq hμ, leftInvSeq_append, mem_append, mem_map] at h1
        rcases h1 with h1 | ⟨w, hw1, hw2⟩
        · absurd h1
          rw [append_cons] at hω
          apply isReduced_of_append_left at hω
          replace hω := hω.nodup_leftInvSeq
          rw [←concat_eq_append, leftInvSeq_concat, nodup_concat] at hω
          exact hω.1
        · rw [MulAut.conj_apply, mul_left_inj, mul_right_inj] at hw2
          subst hw2
          rw [←isLeftInversion_iff_mem_leftInvSeq (isReduced_of_append_right hμ),
            isLeftInversion_simple_iff_isLeftDescent] at hw1
          have ⟨j, hj1, hj2⟩ := exchange_property hw1
          rw [←eq_inv_mul_iff_mul_eq, inv_simple, ←wordProd_cons] at hj2
          have h : cs.IsReduced (α ++ i :: μ.eraseIdx j) := by
            unfold CoxeterSystem.IsReduced
            rw [wordProd_append, ←hj2, ←wordProd_append, hμ, length_append, length_append,
              length_cons, length_eraseIdx_of_lt hj1]
            lia
          rw [append_cons] at h hω
          have ⟨ν, hν1, hν2, hν3⟩ := ih ω (Nat.lt_succ_self _) (α ++ [i]) (μ.eraseIdx j) h hω
            (Sublist.trans (eraseIdx_sublist ..) hsub) ?_
          · rw [←append_cons] at hν1 hν2 hν3
            rw [wordProd_append, ←hj2, ←wordProd_append] at hν2
            rw [length_append, length_cons, length_eraseIdx_add_one hj1] at hν3
            rw [length_append]
            exists ν
          · apply_fun length
            rw [length_eraseIdx_of_lt hj1]
            replace hsub := hsub.length_le
            lia
      · exists α ++ i :: μ
        have h2 : t * cs.wordProd (α ++ μ) = cs.wordProd (α ++ i :: μ) := by
          rw [wordProd_append, wordProd_append, mul_inv_mul_mul_cancel, wordProd_cons, mul_assoc]
        refine ⟨by simpa, ?_, ?_⟩
        · rwa [←lt_reflection_mul_self_iff ht, h2] at h1
        · rw [length_append, length_append, length_cons, add_assoc]
  | @cons_cons μ ω i hsub =>
      rw [append_cons] at hμ hω
      simp only [ne_eq, cons.injEq, true_and] at hneq
      have ⟨ν, hν1, hν2, hν3⟩ := ih ω (Nat.lt_succ_self _) (α ++ [i]) μ hμ hω hsub hneq
      rw [←append_cons] at hν1 hν2 hν3
      exists ν

/-- Bjorner--Brenti Lemma 2.2.1 -/
theorem reduced_subword_extend {u w : W} (ω : ReducedWord w)
  (h1 : u ≠ w) (h2 : ∃ (μ : ReducedWord u), μ.val <+ ω.val) :
  ∃ (v : W), v > u ∧ cs.length v = cs.length u + 1 ∧ ∃ (ν : ReducedWord v), ν.val <+ ω.val := by
  obtain ⟨μ, hsub⟩ := h2
  have ⟨ν', hν1, hν2, hν3⟩ := reduced_subword_extend_aux [] μ.val ω.val μ.prop.1 ω.prop.1 hsub ?_
  on_goal 2 =>
    apply_fun cs.wordProd
    rwa [μ.wordProd_eq, ω.wordProd_eq]
  rw [nil_append] at hν1 hν2 hν3
  rw [←μ.wordProd_eq, μ.prop.1]
  let v := cs.wordProd ν'
  exists v
  let ν : ReducedWord v := ⟨ν', ?_, rfl⟩
  · refine ⟨hν2, ?_, ν, hν1⟩
    rwa [←ν.length_eq]
  · apply le_antisymm (length_wordProd_le ..)
    rw [hν3, μ.length_eq, ←μ.wordProd_eq]
    exact strictMono_length hν2

theorem exists_reduced_subword_of_le {u w : W} (ω : ReducedWord w) (h : u ≤ w) :
  ∃ (μ : ReducedWord u), μ.val <+ ω.val := by
  induction h with
  | rfl => exists ω
  | step v w _ h1 h2 ih =>
      generalize ht : w * v⁻¹ = t at h1
      rw [←inv_inj, mul_inv_rev, inv_inv, h1.inv, mul_inv_eq_iff_eq_mul] at ht
      rw [ht] at h2
      have h3 : cs.IsLeftInversion (cs.wordProd ω) t := ⟨h1, by rwa [ω.wordProd_eq]⟩
      have ⟨i, _, h4⟩ := strong_exchange h3
      rw [ω.wordProd_eq, ←ht] at h4
      have ⟨ω', h6⟩ := exists_reduced_subword' h4
      have ⟨μ, h7⟩ := ih ω'
      exists μ
      calc
        μ <+ ω' := h7
        _ <+ ω.val.eraseIdx i := h6
        _ <+ ω := eraseIdx_sublist ..

theorem le_of_reduced_subword {u w : W} (μ : ReducedWord u) (ω : ReducedWord w)
  (h : μ.val <+ ω.val) : u ≤ w := by
  have hle : μ.val.length ≤ ω.val.length := h.length_le
  generalize hk : μ.val.length = k at hle
  induction hle using Nat.decreasingInduction generalizing u with
  | self =>
      rw [←μ.wordProd_eq, ←ω.wordProd_eq, h.eq_of_length hk]
  | of_succ k h2 ih =>
      subst hk
      have hne : u ≠ w := by
        apply_fun cs.length
        rw [←μ.length_eq, ←ω.length_eq]
        exact h2.ne
      have ⟨v, hv1, hv2, ν, hν⟩ := reduced_subword_extend ω hne ⟨μ, h⟩
      rw [←ν.length_eq, ←μ.length_eq] at hv2
      exact hv1.le.trans (ih ν hν hv2)

/-- Bjorner--Brenti Theorem 2.2.2 -/
theorem subword_property (u : W) {w : W} (ω : ReducedWord w) :
  u ≤ w ↔ ∃ (μ : ReducedWord u), μ.val <+ ω.val := by
  constructor
  · apply exists_reduced_subword_of_le
  · intro ⟨μ, h⟩
    exact le_of_reduced_subword _ _ h

/-- Bjorner--Brenti Corollary 2.2.3 (i) iff (iii) -/
theorem subword_property' {u w : W} :
  u ≤ w ↔ ∃ (μ : ReducedWord u) (ω : ReducedWord w), μ.val <+ ω.val := by
  constructor
  · intro h
    have ω : ReducedWord w := Classical.ofNonempty
    have ⟨μ, hμ⟩ := exists_reduced_subword_of_le ω h
    exists μ, ω
  · intro ⟨μ, ω, h⟩
    exact le_of_reduced_subword _ _ h
/-- Bjorner--Brenti Corollary 2.2.5 -/
theorem monotone_inv : Monotone (@Inv.inv W _) := by
  intro u w h
  rw [subword_property'] at h ⊢
  obtain ⟨μ, ω, h⟩ := h
  exists μ.reverse, ω.reverse
  rwa [ReducedWord.reverse, ReducedWord.reverse, reverse_sublist]

theorem strictMono_inv : StrictMono (@Inv.inv W _) :=
  monotone_inv.strictMono_of_injective inv_injective

/-- Bjorner--Brenti Proposition 2.2.7 -/
theorem lifting_property {u w : W} {i : B W}
  (h1 : u ≤ w) (h2 : cs.IsLeftDescent w i) (h3 : ¬ cs.IsLeftDescent u i) :
  u ≤ cs.simple i * w ∧ cs.simple i * u ≤ w := by
  have ⟨ω, hω1, hω2⟩ := cs.exists_isReduced (cs.simple i * w)
  have h4 : cs.IsReduced (i :: ω) := by
    rwa [isReduced_cons hω1, ←hω2, ←isLeftDescent_iff_not_isLeftDescent_mul]
  rw [←eq_inv_mul_iff_mul_eq, inv_simple, ←wordProd_cons] at hω2
  have ⟨⟨μ, hμ1, hμ2⟩, hsub⟩ := exists_reduced_subword_of_le ⟨i :: ω, h4, hω2⟩ h1
  dsimp at hsub
  match μ, hsub with
  | [], _ =>
      rw [hμ2, wordProd_nil, mul_one]
      refine ⟨bot_le, le_of_reduced_subword ⟨[i], ⟨isReduced_singleton i, ?_⟩⟩ ⟨i :: ω, ⟨h4, hω2⟩⟩
        (Sublist.cons_cons _ (nil_sublist _))⟩
      rw [wordProd_singleton]
  | j :: μ, Sublist.cons _ hsub =>
      refine ⟨le_of_reduced_subword ⟨j :: μ, hμ1, hμ2⟩ ⟨ω, hω1, ?_⟩ hsub,
        le_of_reduced_subword ⟨i :: j :: μ, ?_, ?_⟩ ⟨i :: ω, h4, hω2⟩ (Sublist.cons_cons _ hsub)⟩
      · rw [hω2, wordProd_cons, simple_mul_simple_cancel_left]
      · rwa [isReduced_cons hμ1, ←hμ2]
      · rw [wordProd_cons, hμ2]
  | i :: μ, Sublist.cons_cons _ hsub =>
      absurd hμ1
      rwa [not_isReduced_cons, isLeftDescent_iff_not_isLeftDescent_mul, ←wordProd_cons, ←hμ2]
      exact hμ1.drop 1


end Coxeter

/-
Copyright (c) 2026 Ming Yean Lim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ming Yean Lim
-/


/-!
# Bilinear forms

This file relates bilinear forms and matrices, and proves properties about real vector spaces with
positive definite symmetric bilinear forms.
-/


namespace Coxeter

variable {R : Type*} [CommSemiring R]
variable {M : Type*} [AddCommMonoid M] [Module R M]
variable {ι : Type*} (b : Module.Basis ι R M)

/-- Omits the `Fintype` and `DecidableEq` hypotheses from mathlib's version -/
noncomputable def LinearMap.BilinForm.toMatrix :
  LinearMap.BilinForm R M ≃ₗ[R] Matrix ι ι R where
  toFun B i j := B (b i) (b j)
  invFun B := b.constr R ((b.constr R) ∘ B)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv B := by
    apply b.ext
    intro
    apply b.ext
    intro
    simp
  right_inv B := by
    ext
    simp [Function.comp]

/-- Omits the `Fintype` and `DecidableEq` hypotheses from mathlib's version -/
noncomputable def Matrix.toBilin : Matrix ι ι R ≃ₗ[R] LinearMap.BilinForm R M :=
  (LinearMap.BilinForm.toMatrix b).symm

@[simp]
theorem Matrix.toBilin_single (B : Matrix ι ι R) (i j : ι) : toBilin b B (b i) (b j) = B i j := by
  simp [toBilin, LinearMap.BilinForm.toMatrix, Function.comp]

section real

/-! ### Positive definite symmetric bilinear forms on real vector spaces -/

open Real

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def Orthonormal {ι : Type*} (B : LinearMap.BilinForm ℝ V) (v : ι → V) :=
  (∀ (i : ι), B (v i) (v i) = 1) ∧ LinearMap.IsOrthoᵢ B v

/-- A positive definite symmetric bilinear form on a finite dimensional real vector space has an
orthonormal basis. -/
theorem exists_orthonormal_basis [FiniteDimensional ℝ V] (B : LinearMap.BilinForm ℝ V)
  (hB1 : B.IsSymm) (hB2 : B.IsNonneg) (hB3 : B.Nondegenerate) :
  ∃ (v : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V), Orthonormal B v := by
  rw [LinearMap.BilinForm.isSymm_iff] at hB1
  have ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hB1
  have h1 : ∀ (i : Fin (Module.finrank ℝ V)), B (v i) (v i) > 0 := by
    intro i
    unfold LinearMap.BilinForm.Nondegenerate at hB3
    rw [LinearMap.BilinForm.nondegenerate_iff' _ hB2.nonneg hB1] at hB3
    exact hB3 _ (v.ne_zero i)
  have h2 : ∀ (i : Fin (Module.finrank ℝ V)), IsUnit (1 / sqrt (B (v i) (v i))) := by
    intro i
    apply Ne.isUnit
    grind
  let w := v.unitsSMul (fun i => (h2 i).unit)
  exists w
  constructor
  · intro i
    rw [Module.Basis.unitsSMul_apply]
    simp
    grind
  · intro i j h
    change B (w i) (w j) = 0
    simp [w, Module.Basis.unitsSMul_apply, LinearMap.smul_apply, hv h]

variable {W : Submodule ℝ V} [FiniteDimensional ℝ W]

/-- If $V$ is an arbitrary real vector space equipped with a positive definite symmetric
bilinear form and $W$ is a finite dimensional subspace, then $V$ is a sum of $W$ and its
orthogonal complement. -/
theorem sup_orthogonal_eq_top (B : LinearMap.BilinForm ℝ V)
  (hB1 : B.IsSymm) (hB2 : (B.restrict W).IsNonneg) (hB3 : (B.restrict W).Nondegenerate) :
  W ⊔ W.orthogonalBilin B = ⊤ := by
  have hB1' : (B.restrict W).IsSymm := hB1.restrict W
  have ⟨v, hv1, hv2⟩ := exists_orthonormal_basis (B.restrict W) hB1' hB2 hB3
  rw [Submodule.sup_eq_top_iff]
  intro x
  let u : W := ∑ (i : Fin (Module.finrank ℝ W)), B x (v i) • v i
  exists u
  refine ⟨u.prop, x - u, ?_, by abel⟩
  rw [Submodule.mem_orthogonalBilin_iff]
  conv =>
    intro
    rw [hB1.eq, ←LinearMap.mem_ker]
  change W ≤ (B (x - ↑u)).ker
  have : Submodule.span ℝ (Set.range (Subtype.val ∘ v)) = W := by
    apply Submodule.span_eq_of_le
    · rw [Set.range_subset_iff]
      intro i
      simp
    · intro w hw
      rw [Submodule.mem_span_set']
      exists Module.finrank ℝ W, v.repr ⟨w, hw⟩, fun i => ⟨(v i).val, by simp⟩
      have h1 : ∑ (i : Fin (Module.finrank ℝ W)), (v.repr ⟨w, hw⟩ i) • (v i) = w := by simp
      conv =>
        lhs
        congr
        · skip
        · intro i
          change ((v.repr ⟨w, hw⟩) i • (v i)).val
      rwa [←Submodule.coe_sum]
  nth_rw 1 [←this]
  rw [Submodule.span_le, Set.range_subset_iff]
  intro i
  simp only [map_sub, Function.comp_apply, SetLike.mem_coe, LinearMap.mem_ker,
    LinearMap.sub_apply]
  rw [sub_eq_zero]
  symm
  unfold u
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, map_sum, map_smul,
    LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  change ∑ j, B x (v j) * B (v j) (v i) = B x (v i)
  have : ∀ (i j : Fin (Module.finrank ℝ W)), (B x (v j)) * B (v j) (v i)
    = Set.indicator {i} (fun j => B x (v j)) j := by
    intro i j
    by_cases h : j = i
    · simp only [h, Set.mem_singleton_iff, Set.indicator_of_mem]
      have : B (v i).val (v i).val = 1 := hv1 i
      rw [this, mul_one]
    · simp only [Set.mem_singleton_iff, h, not_false_eq_true, Set.indicator_of_notMem,
        mul_eq_zero]
      right
      exact hv2 h
  conv =>
    lhs
    congr
    · skip
    · intro j
      rw [this]
  simp

end real

end Coxeter

/-
Copyright (c) 2026 Ming Yean Lim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ming Yean Lim
-/


/-!
# Two dimensional Euclidean spaces

This file proves that the composition of two reflections is a rotation.

## Main statements

* `Coxeter.reflect_reflect`
-/


namespace Coxeter

theorem cos_two_nsmul (θ : Real.Angle) :
  (2 • θ).cos = θ.cos * θ.cos - θ.sin * θ.sin := by
  rw [two_nsmul, Real.Angle.cos_add]

open scoped RealInnerProductSpace
open Function Module Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [hdim2 : Fact (finrank ℝ E = 2)]
variable (o : Orientation ℝ E (Fin 2))

instance : FiniteDimensional ℝ E := FiniteDimensional.of_fact_finrank_eq_two


noncomputable def reflect {x : E} (hx : ‖x‖ = 1) : E ≃ₗ[ℝ] E :=
  @Module.reflection ℝ E _ _ _ x (2 • InnerProductSpace.toDual ℝ E x) (by simp [hx])

theorem reflect_apply {x : E} (hx : ‖x‖ = 1) (y : E) : reflect hx y = y - (2 * ⟪x, y⟫) • x := by
  simp [reflect, Module.reflection_apply]

theorem reflect_reflect {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
  reflect hx ≪≫ₗ reflect hy = o.rotation (2 • o.oangle x y) := by
  let b := o.basisRightAngleRotation x ?_
  on_goal 2 =>
    intro h
    subst h
    simp at hx
  apply_fun LinearEquiv.toLinearMap using LinearEquiv.toLinearMap_injective
  apply b.ext
  let θ := o.oangle x y
  have hy2 : y = (θ.cos) • x + (θ.sin) • (o.rightAngleRotation) x := by
    rw [←Orientation.rotation_apply]
    symm
    rw [Orientation.rotation_oangle_eq_iff_norm_eq, hx, hy]
  intro i
  match i with
  | 0 =>
      simp only [Fin.isValue, Orientation.coe_basisRightAngleRotation, Nat.succ_eq_add_one,
        Nat.reduceAdd, Matrix.cons_val_zero, LinearEquiv.coe_coe, LinearEquiv.trans_apply, b]
      calc
        reflect hy (reflect hx x) = reflect hy (-x) := by simp [reflect]
        _ = -x - (2 * ⟪y, -x⟫) • y := by rw [reflect_apply]
        _ = -x - (2 * ⟪(θ.cos) • x + (θ.sin) • (o.rightAngleRotation) x, -x⟫) • ((θ.cos) • x + (θ.sin) • (o.rightAngleRotation) x) := by
          rw [hy2]
        _ = -x - (-2 * θ.cos) • ((θ.cos) • x + (θ.sin) • (o.rightAngleRotation) x) := ?_
        _ = (2 • θ).cos • x + (2 • θ).sin • (o.rightAngleRotation) x  := ?_
        _ = (o.rotation (2 • θ)) x := by rw [Orientation.rotation_apply]
      · congr 2
        simp only [inner_neg_right, mul_neg, neg_mul, neg_inj, mul_eq_mul_left_iff,
          OfNat.ofNat_ne_zero, or_false]
        rw [inner_add_left, inner_smul_left, inner_smul_left]
        simp [hx]
      · match_scalars
        · simp only [neg_mul, sub_neg_eq_add]
          rw [cos_two_nsmul]
          nlinarith [Real.Angle.cos_sq_add_sin_sq θ]
        · simp only [neg_mul, neg_neg]
          rw [Real.Angle.sin_two_nsmul]
          ring
  | 1 =>
      simp only [Fin.isValue, Orientation.coe_basisRightAngleRotation, Nat.succ_eq_add_one,
        Nat.reduceAdd, Matrix.cons_val_one, Matrix.cons_val_fin_one, LinearEquiv.coe_coe,
        LinearEquiv.trans_apply, b]
      calc
        reflect hy (reflect hx ((o.rightAngleRotation) x)) = reflect hy ((o.rightAngleRotation) x) := ?_
        _ = (o.rightAngleRotation) x - (2 * ⟪y, (o.rightAngleRotation) x⟫) • y := by rw [reflect_apply]
        _ = (o.rightAngleRotation) x - (2 * ⟪(θ.cos) • x + (θ.sin) • (o.rightAngleRotation) x, (o.rightAngleRotation) x⟫) • ((θ.cos) • x + (θ.sin) • (o.rightAngleRotation) x) := by
          rw [hy2]
        _ = (o.rightAngleRotation) x - (2 * θ.sin) • ((θ.cos) • x + (θ.sin) • (o.rightAngleRotation) x) := ?_
        _ = (2 • θ).cos • ((o.rightAngleRotation) x) - (2 • θ).sin • x := ?_
        _ = (2 • θ).cos • ((o.rightAngleRotation) x) + (2 • θ).sin • ((o.rightAngleRotation) ((o.rightAngleRotation) x)) := by simp [sub_eq_add_neg]
        _ = o.rotation (2 • θ) ((o.rightAngleRotation) x) := by rw [Orientation.rotation_apply]
      · simp only [reflect, EmbeddingLike.apply_eq_iff_eq]
        rw [reflection_apply]
        simp
      · congr
        rw [inner_add_left, inner_smul_left, inner_smul_left]
        simp [hx]
      · match_scalars
        · rw [cos_two_nsmul]
          nlinarith [Real.Angle.cos_sq_add_sin_sq θ]
        · simp only [neg_inj]
          rw [Real.Angle.sin_two_nsmul]
          ring

theorem reflect_reflect_apply {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (v : E) :
  reflect hy ((reflect hx) v) = o.rotation (2 • o.oangle x y) v := by
  change (reflect hx ≪≫ₗ reflect hy) v = o.rotation (2 • o.oangle x y) v
  rw [reflect_reflect o]
  rfl

theorem rotation_inj : Injective o.rotation := by
  intro θ₁ θ₂ h
  have : Nontrivial E := nontrivial_of_finrank_eq_succ hdim2.out
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have h2 : o.rotation (θ₂ - θ₁) (o.rotation θ₁ x) = o.rotation θ₁ x := by
    simp only [Orientation.rotation_rotation, sub_add_cancel]
    rw [h]
  rw [Orientation.rotation_eq_self_iff_angle_eq_zero] at h2
  · rw [sub_eq_zero] at h2
    rw [h2]
  · simpa

theorem rotation_pow (n : ℕ) (θ : Real.Angle) : (o.rotation θ) ^ n = o.rotation (n • θ) := by
  induction n with
  | zero =>
      simp
      rfl
  | succ n ih =>
      rw [pow_add, ih, add_smul]
      ext x
      simp

theorem addOrderOf_two_pi_div (m : ℕ) (hm : m > 0) : addOrderOf (Angle.coe (2 * π / m)) = m := by
  rw [addOrderOf_eq_iff hm]
  constructor
  · rw [←Real.Angle.coe_nsmul, nsmul_eq_mul]
    field_simp
    simp
  · intro k hk1 hk2 h
    rw [←Real.Angle.coe_nsmul, Real.Angle.coe_eq_zero_iff] at h
    obtain ⟨r, hr⟩ := h
    simp at hr
    field_simp at hr
    change (r : ℝ) * ((m : ℤ) : ℝ) = ((k : ℤ) : ℝ) at hr
    rw [←Int.cast_mul, Int.cast_inj] at hr
    zify at hk1 hk2
    rw [←hr] at hk1 hk2
    qify at hk1 hk2
    have hm_pos : (m : ℚ) > 0 := by
      positivity
    rw [mul_lt_iff_lt_one_left hm_pos] at hk1
    change (r : ℚ) < ((1 : ℤ) : ℚ) at hk1
    rw [Rat.intCast_lt_intCast] at hk1
    rw [mul_pos_iff_of_pos_right hm_pos, Int.cast_pos] at hk2
    lia

theorem order_rotation_two_pi_div (m : ℕ) (hm : m > 0) :
  orderOf (o.rotation ((2 * π / m) : ℝ)) = m := by
  rw [orderOf_eq_iff hm]
  have h := addOrderOf_two_pi_div m hm
  rw [addOrderOf_eq_iff hm] at h
  constructor
  · rw [rotation_pow, h.1, Orientation.rotation_zero]
    rfl
  · intro k hk1 hk2
    rw [rotation_pow]
    intro h2
    replace h2 : o.rotation (k • (2 * π / m : ℝ)) = o.rotation 0 := by
      rwa [Orientation.rotation_zero]
    exact h.2 k hk1 hk2 (rotation_inj o h2)

end Coxeter

/-
Copyright (c) 2026 Ming Yean Lim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ming Yean Lim
-/


/-!# Geometric representation of Coxeter groups

This file defines the geometric representation of a Coxeter group.

## Main definitions

* `Coxeter.geomRep` : The geometric representation

## Main statements

* `Coxeter.orderOf_simple_mul_simple` : $s_i s_{i'}$ has the expected order
* `Coxeter.simple_inj`

## TODO

* Pin down the orientation in `Coxeter.oangle_stdBasisE`

## References

* [bourbaki2007] N. Bourbaki, *Groupes et algèbres de Lie*
-/


namespace Coxeter

open CoxeterGroup Real Function Finsupp

noncomputable section

abbrev V (W : Type*) [CoxeterGroup W] := B W →₀ ℝ

variable {W : Type*} [CoxeterGroup W]

def stdBasis : Module.Basis (B W) ℝ (V W) := Finsupp.basisSingleOne

def bil : LinearMap.BilinForm ℝ (V W) := Matrix.toBilin stdBasis (fun i i' => -cos (π / M i i'))

@[simp]
theorem bil_eq (i i' : B W) : bil (stdBasis i) (stdBasis i') = -cos (π / M i i') := by
  unfold bil
  rw [@Matrix.toBilin_single (B := fun i i' ↦ -cos (π / M.M i i'))]

theorem bil_isSymm : (@bil W _).IsSymm := by
  simp [LinearMap.BilinForm.isSymm_iff_basis stdBasis, M.symmetric]

@[simp]
theorem bil_diag (i : B W) : bil (stdBasis i) (stdBasis i) = 1 := by simp

theorem bil_off_diag_le (i i' : B W) (h : i ≠ i') : bil (stdBasis i) (stdBasis i') ≤ 0 := by
  rw [bil_eq, neg_nonpos]
  apply cos_nonneg_of_neg_pi_div_two_le_of_le
  · rw [neg_le_iff_add_nonneg]
    positivity
  · cases Nat.eq_zero_or_pos (M i i') with
    | inl h2 =>
        rw [h2]
        norm_num
        positivity
    | inr h2 =>
        apply M.off_diagonal i i' at h
        gcongr
        norm_num
        lia

def geomRepAux (i : B W) : V W ≃ₗ[ℝ] V W where
  toFun x := x - (2 * bil (stdBasis i) x) • stdBasis i
  invFun x := x - (2 * bil (stdBasis i) x) • stdBasis i
  map_add' := by
    repeat intro
    simp; module
  map_smul' := by
    repeat intro
    simp; module
  left_inv := by
    repeat intro
    simp; module
  right_inv := by
    repeat intro
    simp; module

theorem geomRepAux_apply (i : B W) (x : V W) :
  geomRepAux i x = x - (2 * bil (stdBasis i) x) • stdBasis i := rfl

theorem geomRepAux_involutive (i : B W) : Involutive (geomRepAux i) := (geomRepAux i).left_inv

theorem orderOf_geomRepAux_mul_geomRepAux₁ (i i' : B W) (h : M i i' = 1) :
  orderOf (geomRepAux i * geomRepAux i') = 1 := by
  rw [(M.off_diagonal i i').mtr h, orderOf_eq_one_iff]
  apply LinearEquiv.ext
  intro x
  rw [mul_apply_eq_comp, one_apply_eq_self]
  apply geomRepAux_involutive

@[simp]
theorem geomRepAux_stdBasis (i : B W) : geomRepAux i (stdBasis i) = -stdBasis i := by
  rw [geomRepAux_apply, bil_diag]
  module

def E (i i' : B W) : Submodule ℝ (V W) := supported ℝ _ {i, i'}

theorem E_eq_span (i i' : B W) : E i i' = Submodule.span ℝ {stdBasis i, stdBasis i'} := by
  unfold E stdBasis
  rw [supported_eq_span_single, Set.image_pair]
  rfl

theorem mem_E_iff (i i' : B W) (v : V W) :
  v ∈ E i i' ↔ ∃ (x y : ℝ), v = x • stdBasis i + y • stdBasis i' := by
  rw [E_eq_span, Submodule.mem_span_pair]
  tauto

theorem E_symm (i i' : B W) : E i i' = E i' i := by
  unfold E
  rw [Set.pair_comm]

theorem bil_restrict_E_diag (i i' : B W) (x y : ℝ) :
  bil (x • stdBasis i + y • stdBasis i') (x • stdBasis i + y • stdBasis i')
  = (x - y * cos (π / M i i')) ^ 2 + (y * sin (π / M i i')) ^ 2 := by
  calc
    bil (x • stdBasis i + y • stdBasis i') (x • stdBasis i + y • stdBasis i')
      = x ^ 2 - 2 * x * y * cos (π / M i i') + y ^ 2 := ?_
    _ = (x - y * cos (π / M i i')) ^ 2 + (y * sin (π / M i i')) ^ 2 := ?_
  · simp [M.symmetric i' i]
    ring
  · conv in y ^ 2 =>
      rw [←one_mul (y ^ 2), ←sin_sq_add_cos_sq (π / M i i')]
    ring

theorem bil_restrict_E_isSymm (i i' : B W) : (bil.restrict (E i i')).IsSymm := by
  apply bil_isSymm.restrict

theorem bil_restrict_E_nonneg (i i' : B W) : (bil.restrict (E i i')).IsNonneg := by
  rw [LinearMap.BilinForm.isNonneg_def]
  intro ⟨z, hz⟩
  rw [mem_E_iff] at hz
  obtain ⟨x, y, h⟩ := hz
  rw [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, Subtype.coe_mk,
    h, bil_restrict_E_diag]
  positivity

/-- Bourbaki Ch V, §4, Proposition 1 -/
theorem bil_restrict_E_isPosSemidef (i i' : B W) : (bil.restrict (E i i')).IsPosSemidef := by
  rw [LinearMap.BilinForm.isPosSemidef_def]
  exact ⟨bil_restrict_E_isSymm i i', bil_restrict_E_nonneg i i'⟩

/-- Bourbaki Ch V, §4, Proposition 1 (continued) -/
theorem bil_restrict_E_nondegenerate_iff (i i' : B W) (h : i ≠ i') :
  (bil.restrict (E i i')).Nondegenerate ↔ M i i' ≠ 0 := by
  refine (_root_.LinearMap.BilinForm.nondegenerate_iff'
    (R := ℝ) (M := E i i') (B := bil.restrict (E i i'))
    (hs := (bil_restrict_E_nonneg i i').nonneg)
    (hB := (show _root_.LinearMap.IsSymm (bil.restrict (E i i')) from
      ⟨fun x y => bil_isSymm.eq x.val y.val⟩))).trans ?_
  obtain h2 | h2 | h2 : M i i' = 0 ∨ M i i' = 1 ∨ M i i' ≥ 2 := by lia
  · rw [h2]
    simp only [ne_eq,  not_true_eq_false, iff_false]
    push Not
    exists ⟨cos (π / M i i') • stdBasis i + 1 • stdBasis i', ?_⟩
    · rw [mem_E_iff]
      exists cos (π / M i i'), 1
      norm_num
    · constructor
      · norm_num
        rw [←ne_eq, Finsupp.ne_iff]
        exists i'
        simp [stdBasis, h]
      · simp [M.symmetric i' i, h2]
  · absurd h2
    exact M.off_diagonal i i' h
  · simp only [ne_eq, LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
      Subtype.forall, Submodule.mk_eq_zero, show M i i' ≠ 0 by lia, not_false_eq_true, iff_true]
    intro z hz1 hz2
    apply lt_of_le_of_ne
    · exact (bil_restrict_E_nonneg i i').nonneg ⟨z, hz1⟩
    · rw [mem_E_iff] at hz1
      obtain ⟨x, y, h⟩ := hz1
      rw [h, bil_restrict_E_diag]
      intro h3
      symm at h3
      rw [sq, sq, mul_self_add_mul_self_eq_zero] at h3
      replace ⟨h3, h4⟩ := h3
      have h5 : sin (π / M i i') ≠ 0 := by
        apply ne_of_gt
        apply sin_pos_of_pos_of_lt_pi
        · positivity
        · apply div_lt_self
          · positivity
          · norm_num
            exact h2
      rw [mul_eq_zero_iff_right h5] at h4
      subst h4
      rw [zero_mul, sub_zero] at h3
      subst h3
      rw [zero_smul, zero_smul, add_zero] at h
      contradiction


theorem geomRepAux_E_perp_left (i i' : B W) :
  ∀ z ∈ (E i i').orthogonalBilin bil, geomRepAux i z = z := by
  intro z hz
  rw [geomRepAux_apply, hz]
  · module
  · rw [E_eq_span]
    apply Submodule.mem_span_of_mem
    tauto

theorem geomRepAux_E_perp_right (i i' : B W) :
  ∀ z ∈ (E i i').orthogonalBilin bil, geomRepAux i' z = z := by
  rw [E_symm]
  apply geomRepAux_E_perp_left

theorem geomRepAux_E_left (i i' : B W) : Set.MapsTo (geomRepAux i) (E i i') (E i i') := by
  rw [Set.mapsTo_iff_image_subset]
  change Submodule.map (geomRepAux i).toLinearMap (E i i') ≤ E i i'
  rw [E_eq_span, LinearMap.map_span_le]
  simp only [LinearEquiv.coe_coe, geomRepAux_apply]
  aesop

theorem geomRepAux_E_right (i i' : B W) : Set.MapsTo (geomRepAux i') (E i i') (E i i') := by
  rw [E_symm]
  apply geomRepAux_E_left

theorem geomRepAux_E_2 (i i' : B W) : Set.MapsTo (geomRepAux i * geomRepAux i') (E i i') (E i i') :=
  (geomRepAux_E_left i i').comp (geomRepAux_E_right i i')

theorem restrict_geomRepAux_mul (i i' : B W) :
  (geomRepAux i * geomRepAux i').restrict (geomRepAux_E_2 i i')
  = (geomRepAux i).restrict (geomRepAux_E_left i i')
    ∘ₗ (geomRepAux i').restrict (geomRepAux_E_right i i') := rfl

section finite_order

variable (i i' : B W) [Fact (M i i' ≥ 2)]

theorem index_ne : i ≠ i' := by
  have h := (inferInstance : Fact (M i i' ≥ 2)).out
  intro heq
  subst heq
  simp at h

open scoped Classical in
def e : ({i, i'} : Set (B W)) ≃ Fin 2 where
  toFun x := if x.val = i then 0 else 1
  invFun
  | 0 => ⟨i, by tauto⟩
  | 1 => ⟨i', by tauto⟩
  left_inv x := by grind
  right_inv
  | 0 => by simp
  | 1 => by
      simp only [ite_eq_right_iff, zero_ne_one, imp_false]
      rw [←ne_eq]
      symm
      apply index_ne

def stdBasisE : Module.Basis (Fin 2) ℝ (E i i') :=
  (Finsupp.basisSingleOne.map (supportedEquivFinsupp {i, i'}).symm).reindex (e i i')

@[simp]
theorem stdBasisE_0 : stdBasisE i i' 0 = stdBasis i := by
  unfold stdBasisE E
  simp [Module.Basis.reindex_apply, stdBasis, e]

@[simp]
theorem stdBasisE_1 : stdBasisE i i' 1 = stdBasis i' := by
  unfold stdBasisE E
  simp [Module.Basis.reindex_apply, stdBasis, e]

instance : FiniteDimensional ℝ (E i i') := (stdBasisE i i').finiteDimensional_of_finite

theorem finrank_E_eq_two : Module.finrank ℝ (E i i') = 2 := by
  simp [Module.finrank_eq_card_basis (stdBasisE i i')]

instance : Fact (Module.finrank ℝ (E i i') = 2) := ⟨finrank_E_eq_two i i'⟩

theorem E_sup_orthogonal : E i i' ⊔ (E i i').orthogonalBilin bil = ⊤ := by
  apply sup_orthogonal_eq_top _ bil_isSymm (bil_restrict_E_nonneg i i')
  rw [bil_restrict_E_nondegenerate_iff i i' (index_ne i i')]
  have := (inferInstance : Fact (M i i' ≥ 2)).out
  lia

theorem orderOf_geomRepAux_mul_geomRepAux_eq_orderOf_restrict (m : ℕ) :
  (geomRepAux i * geomRepAux i') ^ m = 1
  ↔ (geomRepAux i * geomRepAux i').restrict (geomRepAux_E_2 i i') ^ m = 1 := by
  simp only [LinearEquiv.coe_toLinearMap_mul]
  rw [Module.End.pow_restrict]
  constructor
  · intro h2
    ext ⟨x, hx⟩ : 1
    rw [LinearMap.restrict_apply, Module.End.one_apply, Subtype.mk.injEq, Module.End.pow_apply]
    have := LinearEquiv.congr_fun h2 x
    rwa [pow_apply_eq_iterate] at this
  · intro h2
    apply LinearEquiv.ext
    intro z
    rw [one_apply_eq_self]
    have h3 := E_sup_orthogonal i i'
    rw [Submodule.sup_eq_top_iff] at h3
    have ⟨u, hu, v, hv, hz⟩ := h3 z
    rw [hz]
    simp only [map_add]
    congr
    · have hh := congrArg Subtype.val (LinearMap.congr_fun h2 ⟨u, hu⟩)
      change (((geomRepAux i).toLinearMap * (geomRepAux i').toLinearMap) ^ m) u = u at hh
      rw [Module.End.pow_apply] at hh
      rw [LinearEquiv.pow_apply]
      exact hh
    · clear h2
      induction m with
      | zero => simp
      | succ m ih =>
          rw [pow_succ]
          change ((geomRepAux i * geomRepAux i') ^ m) (geomRepAux i (geomRepAux i' v)) = v
          rw [geomRepAux_E_perp_right i i' v hv, geomRepAux_E_perp_left i i' v hv, ih]

instance : PreInnerProductSpace.Core ℝ (E i i') where
  inner x y := bil.restrict (E i i') x y
  conj_inner_symm x y := bil_isSymm.eq _ _
  re_inner_nonneg := (bil_restrict_E_nonneg i i').nonneg
  add_left := by simp
  smul_left := by simp

instance : InnerProductSpace.Core ℝ (E i i') where
  definite x h := by
    have h2 := (inferInstance : Fact (M i i' ≥ 2)).out
    change bil.restrict (E i i') x x = 0 at h
    have h3 : (bil.restrict (E i i')).Nondegenerate := by
      rw [bil_restrict_E_nondegenerate_iff]
      · lia
      · intro h3
        simp [h3] at h2
    exact ((LinearMap.BilinForm.nondegenerate_iff _
      (bil_restrict_E_nonneg i i').nonneg
      (show LinearMap.IsSymm (bil.restrict (E i i')) from ⟨fun x y => bil_isSymm.eq x.val y.val⟩)).mp h3 x).mp h


instance : NormedAddCommGroup (E i i') := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

instance : InnerProductSpace ℝ (E i i') := InnerProductSpace.ofCore inferInstance

open scoped RealInnerProductSpace

@[simp]
theorem norm_stdBasisE_0 : ‖stdBasisE i i' 0‖ = 1 := by
  rw [@norm_eq_sqrt_re_inner ℝ (E i i')]
  change √((bil.restrict (E i i') (stdBasisE i i' 0) (stdBasisE i i' 0))) = 1
  rw [LinearMap.BilinForm.restrict_apply]
  simp

@[simp]
theorem norm_stdBasisE_1 : ‖stdBasisE i i' 1‖ = 1 := by
  rw [@norm_eq_sqrt_re_inner ℝ (E i i')]
  change √((bil.restrict (E i i') (stdBasisE i i' 1) (stdBasisE i i' 1))) = 1
  rw [LinearMap.BilinForm.restrict_apply]
  simp

@[simp]
theorem inner_stdBasisE_0_1 : ⟪stdBasisE i i' 0, stdBasisE i i' 1⟫ = -cos (π / M i i') := by
  simp [inner]

theorem oangle_stdBasisE : ∃ (o : Orientation ℝ (E i i') (Fin 2)),
  o.oangle (stdBasisE i i' 0) (stdBasisE i i' 1) = Angle.coe (π - π / M i i') := by
  let o := (stdBasisE i i').orientation
  have h2 := o.inner_eq_norm_mul_norm_mul_cos_oangle (stdBasisE i i' 0) (stdBasisE i i' 1)
  symm at h2
  simp only [norm_stdBasisE_0, norm_stdBasisE_1, one_mul, inner_stdBasisE_0_1] at h2
  rw [←cos_pi_sub, Angle.cos_eq_real_cos_iff_eq_or_eq_neg] at h2
  cases h2 with
  | inl h2 =>
      exists o
  | inr h2 =>
      exists -o
      rw [Orientation.oangle_neg_orientation_eq_neg, h2, neg_neg]

theorem restrict_geomRepAux_left_eq_reflect :
  (geomRepAux i).restrict (geomRepAux_E_left i i') = reflect (norm_stdBasisE_0 i i') := by
  ext x : 1
  rw [@LinearMap.restrict_apply (hf := geomRepAux_E_left i i')]
  simp only [LinearEquiv.coe_coe]
  rw [reflect_apply, ←Subtype.coe_inj]
  simp only [AddSubgroupClass.coe_sub, SetLike.val_smul, stdBasisE_0]
  rw [geomRepAux_apply]
  congr 3
  change (bil (stdBasis i)) x.val = bil.restrict (E i i') (stdBasisE i i' 0) x
  rw [LinearMap.BilinForm.restrict_apply, stdBasisE_0]
  rfl

theorem restrict_geomRepAux_right_eq_reflect :
  (geomRepAux i').restrict (geomRepAux_E_right i i') = reflect (norm_stdBasisE_1 i i') := by
  ext x : 1
  rw [@LinearMap.restrict_apply (hf := geomRepAux_E_right i i')]
  simp only [LinearEquiv.coe_coe]
  rw [reflect_apply, ←Subtype.coe_inj]
  simp only [Fin.isValue, AddSubgroupClass.coe_sub, SetLike.val_smul, stdBasisE_1]
  rw [geomRepAux_apply]
  congr 3
  change bil (stdBasis i') x.val = bil.restrict (E i i') (stdBasisE i i' 1) x
  rw [LinearMap.BilinForm.restrict_apply, stdBasisE_1]
  rfl

theorem restrict_geomRepAux_mul_geomRepAux_eq_rotate : ∃ (o : Orientation ℝ (E i i') (Fin 2)),
  (geomRepAux i * geomRepAux i').restrict (geomRepAux_E_2 i i')
  = (o.rotation (2 * π / M i i' : ℝ)).toLinearMap := by
  have h := (inferInstance : Fact (M i i' ≥ 2)).out
  have ⟨o, ho⟩ := oangle_stdBasisE i i'
  exists o
  rw [restrict_geomRepAux_mul, restrict_geomRepAux_left_eq_reflect,
    restrict_geomRepAux_right_eq_reflect]
  simp only [Fin.isValue, LinearEquiv.comp_coe, LinearEquiv.toLinearMap_inj]
  rw [reflect_reflect o, Orientation.oangle_rev, ho, ←mul_div]
  conv in 2 • -Angle.coe (π - π / M i i') =>
    rw [Angle.coe_sub, smul_neg, smul_sub, neg_sub, ←Angle.coe_nsmul]
    simp
  rfl

/-- d8 compatibility simplification: only the defining power relation is needed. -/
theorem geomRepAux_pair_pow : (geomRepAux i * geomRepAux i') ^ M i i' = 1 := by
  have h := (inferInstance : Fact (M i i' ≥ 2)).out
  have ⟨o, ho⟩ := restrict_geomRepAux_mul_geomRepAux_eq_rotate i i'
  have h2 := order_rotation_two_pi_div o (M i i') (by lia)
  rw [orderOf_eq_iff (by lia)] at h2
  have rot_pow : ∀ (m : ℕ) (x : E i i'), (o.rotation (Angle.coe (2 * π / M i i')) ^ m) x
    = (⇑(o.rotation (Angle.coe (2 * π / M i i'))))^[m] x := by
    intro m x
    induction m with
    | zero => simp
    | succ m ih =>
        rw [add_comm, pow_add, iterate_add, comp_apply, ←ih]
        rfl
  rw [orderOf_geomRepAux_mul_geomRepAux_eq_orderOf_restrict, ho]
  ext x : 1
  rw [one_apply_eq_self, pow_apply_eq_iterate, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, ← rot_pow, h2.1]
  rfl

end finite_order

theorem geomRepAux_liftable : (@M W).IsLiftable geomRepAux := by
  intro i i'
  obtain h | h | h : M i i' = 0 ∨ M i i' = 1 ∨ M i i' ≥ 2 := by lia
  · rw [h, pow_zero]
  · rw [h, ←(M.off_diagonal i i').mtr h]
    ext : 1
    apply geomRepAux_involutive i
  · have : Fact (M i i' ≥ 2) := { out := h }
    exact geomRepAux_pair_pow i i'

/-- The geometric representation -/
def geomRep : W →* (V W ≃ₗ[ℝ] V W) := cs.lift ⟨geomRepAux, geomRepAux_liftable⟩

theorem geomRep_simple (i : B W) : geomRep (cs.simple i) = geomRepAux i := cs.lift_apply_simple ..

theorem geomRep_simple_apply (i : B W) (x : V W) :
  geomRep (cs.simple i) x = x - (2 * bil (stdBasis i) x) • stdBasis i := by
  rw [geomRep_simple]
  rfl

/-- d8 proof: distinguish the corresponding standard-basis coordinate. -/
theorem simple_inj : Injective ((@cs W).simple) := by
  intro i j hij
  by_contra hne
  have hh := LinearEquiv.congr_fun (congrArg geomRep hij) (stdBasis i)
  rw [geomRep_simple, geomRep_simple, geomRepAux_stdBasis, geomRepAux_apply] at hh
  have hc := congrArg (fun z : V W => z i) hh
  norm_num [stdBasis, hne, Ne.symm hne] at hc

end

end Coxeter


namespace D8Hecke
open Coxeter CoxeterSystem Coxeter.CoxeterGroup
variable {W : Type*} [Coxeter.CoxeterGroup W]
noncomputable section

def dl (i : B W) (w : W) : W := if cs.IsLeftDescent w i then w else cs.simple i * w

def dr (i : B W) (w : W) : W := (dl i w⁻¹)⁻¹

lemma dl_cases (i : B W) (w : W) : dl i w = w ∨ dl i w = cs.simple i * w := by
  unfold dl
  split_ifs <;> simp

lemma dr_cases (i : B W) (w : W) : dr i w = w ∨ dr i w = w * cs.simple i := by
  rcases dl_cases i w⁻¹ with h | h
  · left; simp [dr, h]
  · right; simp [dr, h]

lemma le_dl (i : B W) (w : W) : w ≤ dl i w := by
  by_cases h : cs.IsLeftDescent w i
  · simp [dl, h]
  · simpa [dl, h] using ((Coxeter.lt_simple_mul_self_iff i w).mpr h).le

lemma mul_le_dl (i : B W) (w : W) : cs.simple i * w ≤ dl i w := by
  by_cases h : cs.IsLeftDescent w i
  · simpa [dl, h] using ((Coxeter.simple_mul_lt_self_iff i w).mpr h).le
  · simp [dl, h]

lemma dl_mono (i : B W) : Monotone (dl (W := W) i) := by
  intro u w huw
  by_cases hu : cs.IsLeftDescent u i
  · simpa [dl, hu] using huw.trans (le_dl i w)
  · by_cases hw : cs.IsLeftDescent w i
    · simpa [dl, hu, hw] using (Coxeter.lifting_property huw hw hu).2
    · have hw' : cs.IsLeftDescent (cs.simple i * w) i := by
        rwa [cs.isLeftDescent_iff_not_isLeftDescent_mul, cs.simple_mul_simple_cancel_left]
      have h := (Coxeter.lifting_property (huw.trans (le_dl i w))
        (show cs.IsLeftDescent (dl i w) i by simpa [dl, hw] using hw') hu).2
      simpa [dl, hu] using h

lemma dr_mono (i : B W) : Monotone (dr (W := W) i) := by
  intro u w h
  exact Coxeter.monotone_inv (dl_mono i (Coxeter.monotone_inv h))

lemma le_dr (i : B W) (w : W) : w ≤ dr i w := by
  simpa [dr] using Coxeter.monotone_inv (le_dl i w⁻¹)

lemma mul_le_dr (i : B W) (w : W) : w * cs.simple i ≤ dr i w := by
  simpa [dr] using Coxeter.monotone_inv (mul_le_dl i w⁻¹)

/-- Left and right elementary Demazure operators commute. -/
lemma dl_dr (i j : B W) (w : W) : dl i (dr j w) = dr j (dl i w) := by
  apply le_antisymm
  · rcases dl_cases i (dr j w) with h | h
    · rw [h]; exact dr_mono j (le_dl i w)
    · rw [h]
      rcases dr_cases j w with h' | h'
      · rw [h']; exact (mul_le_dl i w).trans (le_dr j _)
      · rw [h', ← mul_assoc]
        exact (mul_le_dr j (cs.simple i * w)).trans (dr_mono j (mul_le_dl i w))
  · rcases dr_cases j (dl i w) with h | h
    · rw [h]; exact dl_mono i (le_dr j w)
    · rw [h]
      rcases dl_cases i w with h' | h'
      · rw [h']; exact (mul_le_dr j w).trans (le_dl i _)
      · rw [h', mul_assoc]
        exact (mul_le_dl i (w * cs.simple j)).trans (dl_mono i (mul_le_dr j w))

def act : List (B W) → W → W
  | [], w => w
  | i :: xs, w => dl i (act xs w)

lemma act_append (xs ys : List (B W)) (w : W) : act (xs ++ ys) w = act xs (act ys w) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.cons_append, act, ih]

lemma act_mono (xs : List (B W)) : Monotone (act (W := W) xs) := by
  induction xs with
  | nil => exact monotone_id
  | cons i xs ih => exact (dl_mono i).comp ih

lemma le_act (xs : List (B W)) (w : W) : w ≤ act xs w := by
  induction xs with
  | nil => exact le_rfl
  | cons i xs ih => exact ih.trans (le_dl i _)

lemma act_reduced {xs : List (B W)} (h : cs.IsReduced xs) : act xs 1 = cs.wordProd xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
      have ht : cs.IsReduced xs := h.drop 1
      have hn : ¬ cs.IsLeftDescent (cs.wordProd xs) i := (Coxeter.isReduced_cons ht i).mp h
      simp [act, ih ht, dl, hn, cs.wordProd_cons]

lemma act_dr (xs : List (B W)) (j : B W) (w : W) : act xs (dr j w) = dr j (act xs w) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [act, ih, dl_dr]

def rightAct (xs : List (B W)) (w : W) : W := (act xs w⁻¹)⁻¹

lemma rightAct_cons (i : B W) (xs : List (B W)) (w : W) :
    rightAct (i :: xs) w = dr i (rightAct xs w) := by simp [rightAct, act, dr]

lemma act_rightAct (xs ys : List (B W)) (w : W) :
    act xs (rightAct ys w) = rightAct ys (act xs w) := by
  induction ys with
  | nil => simp [rightAct, act]
  | cons j ys ih => simp only [rightAct_cons, act_dr, ih]

lemma act_eq_of_eval_eq {xs ys : List (B W)} (h : act xs (1 : W) = act ys 1) :
    act xs = act ys := by
  funext w
  obtain ⟨zs, hz, hw⟩ := cs.exists_isReduced w⁻¹
  have hr : rightAct zs 1 = w := by simp [rightAct, act_reduced hz, ← hw]
  calc
    act xs w = act xs (rightAct zs 1) := congrArg (act xs) hr.symm
    _ = rightAct zs (act xs 1) := act_rightAct xs zs 1
    _ = rightAct zs (act ys 1) := congrArg (rightAct zs) h
    _ = act ys (rightAct zs 1) := (act_rightAct ys zs 1).symm
    _ = act ys w := congrArg (act ys) hr

def actMonoid : Submonoid (Function.End W) where
  carrier := {f | ∃ xs : List (B W), act xs = f}
  one_mem' := ⟨[], rfl⟩
  mul_mem' := by
    intro f g ⟨xs, hx⟩ ⟨ys, hy⟩
    refine ⟨xs ++ ys, ?_⟩
    funext w
    change act (xs ++ ys) w = f (g w)
    rw [← hx, ← hy]
    exact act_append xs ys w

abbrev H0 (W : Type*) [Coxeter.CoxeterGroup W] := ↥(actMonoid (W := W))

def gen (i : B W) : H0 W := ⟨dl i, ⟨[i], rfl⟩⟩

def ofWord (xs : List (B W)) : H0 W := ⟨act xs, ⟨xs, rfl⟩⟩

def ev (f : H0 W) : W := f.val 1

lemma ev_injective : Function.Injective (ev (W := W)) := by
  intro f g h
  obtain ⟨xs, hx⟩ := f.prop
  obtain ⟨ys, hy⟩ := g.prop
  apply Subtype.ext
  rw [← hx, ← hy]
  apply act_eq_of_eval_eq
  simpa only [ev, ← hx, ← hy] using h

lemma ofWord_prod (xs : List (B W)) : ofWord xs = (xs.map (gen (W := W))).prod := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
      simp only [List.map_cons, List.prod_cons, ← ih]
      rfl

lemma generated (f : H0 W) : ∃ xs : List (B W), (xs.map gen).prod = f := by
  obtain ⟨xs, hx⟩ := f.prop
  refine ⟨xs, ?_⟩
  rw [← ofWord_prod]
  exact Subtype.ext hx

lemma ev_mono_left (f g : H0 W) : ev f ≤ ev (f * g) := by
  obtain ⟨xs, hx⟩ := f.prop
  change f.val 1 ≤ f.val (g.val 1)
  rw [← hx]
  exact (act_mono xs) (show 1 ≤ ev g from bot_le)

lemma ev_mono_right (f g : H0 W) : ev g ≤ ev (f * g) := by
  obtain ⟨xs, hx⟩ := f.prop
  change g.val 1 ≤ f.val (g.val 1)
  rw [← hx]
  exact le_act xs (ev g)

lemma eq_left_of_length_eq (f g : H0 W) (h : cs.length (ev (f * g)) = cs.length (ev f)) :
    f * g = f := by
  apply ev_injective
  exact (Coxeter.eq_of_le_of_length_eq (ev_mono_left f g) h.symm).symm

lemma eq_right_of_length_eq (f g : H0 W) (h : cs.length (ev (f * g)) = cs.length (ev g)) :
    f * g = g := by
  apply ev_injective
  exact (Coxeter.eq_of_le_of_length_eq (ev_mono_right f g) h.symm).symm

end
end D8Hecke


namespace D8Hecke
open List Coxeter CoxeterSystem Coxeter.CoxeterGroup
variable {W : Type*} [Coxeter.CoxeterGroup W]
noncomputable section

def Supported (J : Set (B W)) (w : W) : Prop :=
  ∃ xs : List (B W), cs.IsReduced xs ∧ cs.wordProd xs = w ∧ ∀ i ∈ xs, i ∈ J

lemma simple_le_word_iff {xs : List (B W)} (hx : cs.IsReduced xs) (i : B W) :
    cs.simple i ≤ cs.wordProd xs ↔ i ∈ xs := by
  constructor
  · intro h
    obtain ⟨mu, hm⟩ := Coxeter.exists_reduced_subword_of_le
      (⟨xs, hx, rfl⟩ : Coxeter.ReducedWord (cs.wordProd xs)) h
    have hlen : mu.val.length = 1 := by rw [mu.length_eq, cs.length_simple]
    obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp hlen
    have heq : cs.simple i = cs.simple j := by simpa [hj] using mu.prop.2
    have hij : i = j := Coxeter.simple_inj heq
    subst i
    exact hm.subset (by simp [hj])
  · intro hi
    exact Coxeter.le_of_reduced_subword
      (⟨[i], Coxeter.isReduced_singleton i, by simp⟩ : Coxeter.ReducedWord (cs.simple i))
      (⟨xs, hx, rfl⟩ : Coxeter.ReducedWord (cs.wordProd xs)) (List.singleton_sublist.mpr hi)

lemma Supported.all_reduced {J : Set (B W)} {w : W} (h : Supported J w)
    {xs : List (B W)} (hx : cs.IsReduced xs) (hp : cs.wordProd xs = w) :
    ∀ i ∈ xs, i ∈ J := by
  obtain ⟨ys, hy, hyp, hall⟩ := h
  intro i hi
  have hs : cs.simple i ≤ cs.wordProd ys := by
    rw [hyp, ← hp]
    exact (simple_le_word_iff hx i).mpr hi
  exact hall i ((simple_le_word_iff hy i).mp hs)

lemma reduced_subword_act (xs : List (B W)) :
    ∃ ys, ys <+ xs ∧ cs.IsReduced ys ∧ cs.wordProd ys = act xs 1 := by
  induction xs with
  | nil => exact ⟨[], List.Sublist.refl [], Coxeter.isReduced_nil, rfl⟩
  | cons i xs ih =>
      obtain ⟨ys, hs, hr, hp⟩ := ih
      by_cases hd : cs.IsLeftDescent (act xs 1) i
      · refine ⟨ys, List.Sublist.cons i hs, hr, ?_⟩
        simpa [act, dl, hd] using hp
      · refine ⟨i :: ys, List.Sublist.cons_cons i hs, ?_, ?_⟩
        · apply (Coxeter.isReduced_cons hr i).mpr
          simpa [hp] using hd
        · simp [cs.wordProd_cons, hp, act, dl, hd]

lemma subword_prod_le_act {xs ys : List (B W)} (h : ys <+ xs) :
    cs.wordProd ys ≤ act xs 1 := by
  induction h with
  | slnil => exact le_rfl
  | cons a h ih => exact ih.trans (le_dl a _)
  | cons_cons a h ih =>
      rw [cs.wordProd_cons]
      exact (mul_le_dl a _).trans (dl_mono a ih)

lemma reduced_subword_of_le_act {xs : List (B W)} {w : W} (h : w ≤ act xs 1) :
    ∃ ys, ys <+ xs ∧ cs.IsReduced ys ∧ cs.wordProd ys = w := by
  obtain ⟨zs, hz, hr, hp⟩ := reduced_subword_act xs
  obtain ⟨mu, hm⟩ := Coxeter.exists_reduced_subword_of_le
    (⟨zs, hr, hp.symm⟩ : Coxeter.ReducedWord (act xs 1)) h
  exact ⟨mu.val, hm.trans hz, mu.prop.1, mu.prop.2.symm⟩

lemma act_sublist_le {xs ys : List (B W)} (h : ys <+ xs) : act ys 1 ≤ act xs 1 := by
  obtain ⟨zs, hz, _, hp⟩ := reduced_subword_act ys
  rw [← hp]
  exact subword_prod_le_act (hz.trans h)

lemma filter_supported (J : Set (B W)) (xs : List (B W)) :
    Supported J (act (xs.filter (· ∈ J)) 1) := by
  obtain ⟨ys, hy, hr, hp⟩ := reduced_subword_act (xs.filter (· ∈ J))
  refine ⟨ys, hr, hp, ?_⟩
  intro i hi
  simpa using (List.mem_filter.mp (hy.subset hi)).2

lemma le_filter_act {J : Set (B W)} {xs : List (B W)} {w : W}
    (hw : Supported J w) (h : w ≤ act xs 1) : w ≤ act (xs.filter (· ∈ J)) 1 := by
  obtain ⟨ys, hy, hr, hp⟩ := reduced_subword_of_le_act h
  have hall : ∀ i ∈ ys, i ∈ J := hw.all_reduced hr hp
  have hf : ys <+ xs.filter (· ∈ J) := by
    have hff : ys.filter (fun i => decide (i ∈ J)) = ys :=
      List.filter_eq_self.mpr (fun i hi => by simpa using hall i hi)
    rw [← hff]
    exact hy.filter (fun i => decide (i ∈ J))
  rw [← hp]
  exact subword_prod_le_act hf

lemma filter_act_independent (J : Set (B W)) {xs ys : List (B W)}
    (h : act xs (1 : W) = act ys 1) :
    act (xs.filter (· ∈ J)) 1 = act (ys.filter (· ∈ J)) 1 := by
  apply le_antisymm
  · apply le_filter_act (filter_supported J xs)
    rw [← h]
    exact act_sublist_le List.filter_sublist
  · apply le_filter_act (filter_supported J ys)
    rw [h]
    exact act_sublist_le List.filter_sublist

def chosenWord (f : H0 W) : List (B W) := f.prop.choose
lemma chosenWord_spec (f : H0 W) : act (chosenWord f) = f.val := f.prop.choose_spec

def eraseFn (J : Set (B W)) (f : H0 W) : H0 W :=
  ofWord ((chosenWord f).filter (· ∈ J))

lemma eraseFn_ofWord (J : Set (B W)) (xs : List (B W)) :
    eraseFn J (ofWord xs) = ofWord (xs.filter (· ∈ J)) := by
  apply ev_injective
  apply filter_act_independent
  exact congrFun (chosenWord_spec (ofWord xs)) 1

lemma ofWord_append (xs ys : List (B W)) : ofWord (xs ++ ys) = ofWord xs * ofWord ys := by
  apply Subtype.ext
  funext w
  change act (xs ++ ys) w = act xs (act ys w)
  exact act_append xs ys w

def erase (J : Set (B W)) : H0 W →* H0 W where
  toFun := eraseFn J
  map_one' := by
    change eraseFn J (ofWord []) = ofWord []
    rw [eraseFn_ofWord]; rfl
  map_mul' := by
    intro f g
    obtain ⟨xs, hx⟩ := f.prop
    obtain ⟨ys, hy⟩ := g.prop
    have hf : f = ofWord xs := Subtype.ext hx.symm
    have hg : g = ofWord ys := Subtype.ext hy.symm
    rw [hf, hg, ← ofWord_append, eraseFn_ofWord, eraseFn_ofWord, eraseFn_ofWord,
      List.filter_append, ofWord_append]

lemma erase_ofWord (J : Set (B W)) (xs : List (B W)) :
    erase J (ofWord xs) = ofWord (xs.filter (· ∈ J)) := eraseFn_ofWord J xs

lemma erase_gen (J : Set (B W)) (i : B W) :
    erase J (gen i) = if i ∈ J then gen i else 1 := by
  change erase J (ofWord [i]) = _
  rw [erase_ofWord]
  by_cases hi : i ∈ J <;> simp [hi, gen, ofWord, act] <;> rfl

end
end D8Hecke


/-!
An independent abstract lattice argument by d8, instantiated below for H_0(W).
The hypotheses describe length on a monoid in which neither left nor right
multiplication decreases length, with equality only when the product stays put.
-/
namespace D8Erasure

structure Data (I H : Type*) [Monoid H] where
  gen : I → H
  generated : ∀ a : H, ∃ xs : List I, (xs.map gen).prod = a
  erase : Set I → H →* H
  erase_gen : ∀ (J : Set I) (i : I), erase J (gen i) = if i ∈ J then gen i else 1
  rank : H → ℕ
  rank_left : ∀ a b, rank a ≤ rank (a * b)
  rank_right : ∀ a b, rank b ≤ rank (a * b)
  eq_left : ∀ a b, rank (a * b) = rank a → a * b = a
  eq_right : ∀ a b, rank (a * b) = rank b → a * b = b

namespace Data
variable {I H : Type*} [Monoid H] (d : Data I H)
include d

def BP (w : H) (J : Set I) : Prop := ∃ a, w = a * d.erase J w

lemma hom_agree (f g : H →* H) (h : ∀ i, f (d.gen i) = g (d.gen i)) (x : H) :
    f x = g x := by
  obtain ⟨xs, rfl⟩ := d.generated x
  induction xs with
  | nil => simp
  | cons i xs ih => simpa [h i] using congrArg (fun z => f (d.gen i) * z) ih

lemma erase_comp (J K : Set I) (x : H) :
    d.erase J (d.erase K x) = d.erase (J ∩ K) x := by
  classical
  apply d.hom_agree ((d.erase J).comp (d.erase K)) (d.erase (J ∩ K)) _ x
  intro i
  by_cases hJ : i ∈ J <;> by_cases hK : i ∈ K <;>
    simp [d.erase_gen, hJ, hK]

lemma erase_idem (J : Set I) (x : H) : d.erase J (d.erase J x) = d.erase J x := by
  simpa using d.erase_comp J J x

lemma erase_comm (J K : Set I) (x : H) :
    d.erase J (d.erase K x) = d.erase K (d.erase J x) := by
  rw [d.erase_comp, d.erase_comp, Set.inter_comm]

lemma BP_erase {w : H} {J : Set I} (h : d.BP w J) (L : Set I) :
    d.BP (d.erase L w) J := by
  obtain ⟨a, ha⟩ := h
  refine ⟨d.erase L a, ?_⟩
  calc
    d.erase L w = d.erase L (a * d.erase J w) := congrArg (d.erase L) ha
    _ = d.erase L a * d.erase J (d.erase L w) := by rw [map_mul, d.erase_comm]

lemma BP_extend {w v : H} {J : Set I} (h : d.BP w J)
    (hv : d.erase J v = v) : d.BP (w * v) J := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, ?_⟩
  calc
    w * v = (a * d.erase J w) * v := congrArg (· * v) ha
    _ = a * d.erase J (w * v) := by rw [map_mul, hv, mul_assoc]

lemma absorb_letters_left (xs : List H) (b : H) (h : xs.prod * b = b) :
    ∀ z ∈ xs, z * b = b := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      have ht : d.rank (xs.prod * b) = d.rank b := by
        apply Nat.le_antisymm
        · have hh := d.rank_right a (xs.prod * b)
          have hh0 : a * (xs.prod * b) = b := by simpa [List.prod_cons, mul_assoc] using h
          rwa [hh0] at hh
        · exact d.rank_right xs.prod b
      have hb : xs.prod * b = b := d.eq_right _ _ ht
      have ha : a * b = b := by simpa [List.prod_cons, mul_assoc, hb] using h
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ha
      · exact ih hb z hz

lemma absorb_letters_right (xs : List H) (b : H) (h : b * xs.prod = b) :
    ∀ z ∈ xs, b * z = b := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      have ht : d.rank (b * a) = d.rank b := by
        apply Nat.le_antisymm
        · have hh := d.rank_left (b * a) xs.prod
          have hh0 : (b * a) * xs.prod = b := by simpa [List.prod_cons, mul_assoc] using h
          rwa [hh0] at hh
        · exact d.rank_left b a
      have hb : b * a = b := d.eq_left _ _ ht
      have hxs : b * xs.prod = b := by simpa [List.prod_cons, ← mul_assoc, hb] using h
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hb
      · exact ih hxs z hz

lemma prod_absorb_left (xs : List H) (b : H) (h : ∀ z ∈ xs, z * b = b) :
    xs.prod * b = b := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      rw [List.prod_cons, mul_assoc, ih (fun z hz => h z (by simp [hz])), h a (by simp)]

lemma prod_absorb_right (xs : List H) (b : H) (h : ∀ z ∈ xs, b * z = b) :
    b * xs.prod = b := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      rw [List.prod_cons, ← mul_assoc, h a (by simp)]
      exact ih (fun z hz => h z (by simp [hz]))

lemma erase_absorb_left (J : Set I) (a b : H)
    (h : ∀ i ∈ J, d.gen i * b = b) : d.erase J a * b = b := by
  classical
  obtain ⟨xs, rfl⟩ := d.generated a
  rw [map_list_prod]
  apply d.prod_absorb_left
  intro z hz
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
  by_cases hi : i ∈ J
  · simpa [d.erase_gen, hi] using h i hi
  · simp [d.erase_gen, hi]

lemma fixed_word (xs : List I) (J : Set I) (h : ∀ i ∈ xs, i ∈ J) :
    d.erase J (xs.map d.gen).prod = (xs.map d.gen).prod := by
  classical
  induction xs with
  | nil => simp
  | cons i xs ih =>
      simp only [List.map_cons, List.prod_cons, map_mul]
      rw [d.erase_gen, if_pos (h i (by simp)), ih (fun j hj => h j (by simp [hj]))]

lemma shortening {w : H} {J : Set I} (h : d.BP w J) :
    ∃ z, (∀ K, d.BP w K → d.BP z K) ∧ z * d.erase J w = w ∧
      (z = w → d.erase J w * d.erase J w = d.erase J w) := by
  classical
  obtain ⟨a, ha⟩ := h
  let v := d.erase J w
  let D : Set I := {i | i ∈ J ∧ d.gen i * v = v}
  let L : Set I := Jᶜ ∪ D
  have hDL : J ∩ L = D := by ext i; simp [L, D]; tauto
  have hDJ : D ⊆ J := fun _ hi => hi.1
  have hav : d.erase J a * v = v := by
    have hh := congrArg (d.erase J) ha
    simpa [v, map_mul, d.erase_idem] using hh.symm
  obtain ⟨xs, hxs⟩ := d.generated a
  have hm : ∀ i ∈ xs, i ∈ J → d.gen i * v = v := by
    intro i hi hiJ
    have hprod : (((xs.map d.gen).map (d.erase J)).prod) * v = v := by
      simpa only [← map_list_prod, hxs] using hav
    have hi' : d.erase J (d.gen i) ∈ (xs.map d.gen).map (d.erase J) := by
      exact List.mem_map.mpr ⟨d.gen i, List.mem_map.mpr ⟨i, hi, rfl⟩, rfl⟩
    simpa [d.erase_gen, hiJ] using d.absorb_letters_left _ v hprod _ hi'
  have haL : d.erase L a = a := by
    rw [← hxs]
    apply d.fixed_word
    intro i hi
    by_cases hiJ : i ∈ J
    · exact Or.inr ⟨hiJ, hm i hi hiJ⟩
    · exact Or.inl hiJ
  let e := d.erase D v
  have hev : e * v = v := d.erase_absorb_left D v v (fun _ hi => hi.2)
  have hei : ∀ i ∈ D, d.gen i * e = e := by
    intro i hi
    have hh := congrArg (d.erase D) hi.2
    simpa [e, map_mul, d.erase_gen, hi] using hh
  have hee : e * e = e := d.erase_absorb_left D v e hei
  have hLv : d.erase L v = e := by
    dsimp [v, e]
    rw [d.erase_comp, d.erase_comp, Set.inter_comm L J, hDL]
    rw [Set.inter_eq_left.mpr hDJ]
  let z := d.erase L w
  have hz : z = a * e := by
    dsimp [z]
    rw [ha, map_mul, haL]
    exact congrArg (a * ·) hLv
  refine ⟨z, (fun K hK => d.BP_erase hK L), ?_, ?_⟩
  · rw [hz, mul_assoc, hev]
    exact ha.symm
  · intro hzw
    have heq : e = v := by
      calc
        e = d.erase D w := by dsimp [e, v]; rw [d.erase_comp, Set.inter_eq_left.mpr hDJ]
        _ = d.erase J z := by dsimp [z]; rw [d.erase_comp, hDL]
        _ = v := by rw [hzw]
    simpa only [heq] using hee

lemma union_absorption {w : H} {J K : Set I}
    (hJ : w * d.erase J w = w) (hK : w * d.erase K w = w) :
    w * d.erase (J ∪ K) w = w := by
  classical
  obtain ⟨xs, hxs⟩ := d.generated w
  have letter (T : Set I) (hT : w * d.erase T w = w) (i : I)
      (hi : i ∈ xs) (hiT : i ∈ T) : w * d.gen i = w := by
    have hp : w * ((xs.map d.gen).map (d.erase T)).prod = w := by
      simpa only [← map_list_prod, hxs] using hT
    have hm : d.erase T (d.gen i) ∈ (xs.map d.gen).map (d.erase T) :=
      List.mem_map.mpr ⟨d.gen i, List.mem_map.mpr ⟨i, hi, rfl⟩, rfl⟩
    simpa [d.erase_gen, hiT] using d.absorb_letters_right _ w hp _ hm
  have hev : d.erase (J ∪ K) w = ((xs.map d.gen).map (d.erase (J ∪ K))).prod := by
    rw [← hxs, map_list_prod]
  rw [hev]
  apply d.prod_absorb_right
  intro z hz
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
  by_cases hiU : i ∈ J ∪ K
  · rw [d.erase_gen, if_pos hiU]
    rcases hiU with hiJ | hiK
    · exact letter J hJ i hi hiJ
    · exact letter K hK i hi hiK
  · simp [d.erase_gen, hiU]

lemma intersection_closed {w : H} {J K : Set I} (hJ : d.BP w J) (hK : d.BP w K) :
    d.BP w (J ∩ K) := by
  obtain ⟨a, ha⟩ := hJ
  obtain ⟨b, hb⟩ := d.BP_erase hK J
  refine ⟨a * b, ?_⟩
  calc
    w = a * d.erase J w := ha
    _ = a * (b * d.erase K (d.erase J w)) := congrArg (a * ·) hb
    _ = (a * b) * d.erase (J ∩ K) w := by rw [d.erase_comp, Set.inter_comm K J, mul_assoc]

lemma union_closed {w : H} {J K : Set I} (hJ : d.BP w J) (hK : d.BP w K) :
    d.BP w (J ∪ K) := by
  induction w using Nat.strongRecMeasure d.rank with
  | ind w ih =>
    obtain ⟨z, hp, hz, hze⟩ := d.shortening hJ
    have hzle : d.rank z ≤ d.rank w := by rw [← hz]; exact d.rank_left _ _
    by_cases hzlt : d.rank z < d.rank w
    · have hu := ih z hzlt (hp J hJ) (hp K hK)
      have hv : d.erase (J ∪ K) (d.erase J w) = d.erase J w := by
        rw [d.erase_comp, Set.inter_eq_right.mpr Set.subset_union_left]
      simpa only [hz] using d.BP_extend hu hv
    · have hzw : z = w := by
        have heq : d.rank (z * d.erase J w) = d.rank z := by rw [hz]; omega
        simpa [hz] using (d.eq_left z (d.erase J w) heq).symm
      have hJJ := hze hzw
      obtain ⟨y, hpy, hy, hye⟩ := d.shortening hK
      have hyle : d.rank y ≤ d.rank w := by rw [← hy]; exact d.rank_left _ _
      by_cases hylt : d.rank y < d.rank w
      · have hu := ih y hylt (hpy J hJ) (hpy K hK)
        have hv : d.erase (J ∪ K) (d.erase K w) = d.erase K w := by
          rw [d.erase_comp, Set.inter_eq_right.mpr Set.subset_union_right]
        simpa only [hy] using d.BP_extend hu hv
      · have hyw : y = w := by
          have heq : d.rank (y * d.erase K w) = d.rank y := by rw [hy]; omega
          simpa [hy] using (d.eq_left y (d.erase K w) heq).symm
        have hKK := hye hyw
        obtain ⟨a, ha⟩ := hJ
        obtain ⟨b, hb⟩ := hK
        have hJa : w * d.erase J w = w := by
          calc
            w * d.erase J w = (a * d.erase J w) * d.erase J w := by rw [← ha]
            _ = w := by rw [mul_assoc, hJJ, ← ha]
        have hKa : w * d.erase K w = w := by
          calc
            w * d.erase K w = (b * d.erase K w) * d.erase K w := by rw [← hb]
            _ = w := by rw [mul_assoc, hKK, ← hb]
        exact ⟨w, (d.union_absorption hJa hKa).symm⟩

theorem lattice_closed {w : H} {J K : Set I} (hJ : d.BP w J) (hK : d.BP w K) :
    d.BP w (J ∩ K) ∧ d.BP w (J ∪ K) :=
  ⟨d.intersection_closed hJ hK, d.union_closed hJ hK⟩

end Data
end D8Erasure

namespace D8Hecke
open List Coxeter CoxeterSystem Coxeter.CoxeterGroup
variable {W : Type*} [Coxeter.CoxeterGroup W]
noncomputable section

def par (J : Set (B W)) : Subgroup W := Subgroup.closure (cs.simple '' J)

lemma par_words (J : Set (B W)) {w : W} :
    w ∈ par J ↔ ∃ xs : List (B W), (∀ i ∈ xs, i ∈ J) ∧ cs.wordProd xs = w := by
  constructor
  · intro hw
    induction hw using Subgroup.closure_induction with
    | mem x hx =>
        obtain ⟨i, hi, rfl⟩ := hx
        exact ⟨[i], by simpa using hi, by simp⟩
    | one => exact ⟨[], by simp, by simp⟩
    | mul x y hx hy ihx ihy =>
        obtain ⟨xs, hxs, hp⟩ := ihx
        obtain ⟨ys, hys, hq⟩ := ihy
        refine ⟨xs ++ ys, ?_, ?_⟩
        · intro i hi
          rcases List.mem_append.mp hi with hi | hi
          · exact hxs i hi
          · exact hys i hi
        · rw [cs.wordProd_append, hp, hq]
    | inv x hx ih =>
        obtain ⟨xs, hxs, hp⟩ := ih
        exact ⟨xs.reverse, fun i hi => hxs i (List.mem_reverse.mp hi), by simp [hp]⟩
  · rintro ⟨xs, hxs, rfl⟩
    induction xs with
    | nil => exact (par J).one_mem
    | cons i xs ih =>
        rw [cs.wordProd_cons]
        apply (par J).mul_mem
        · exact Subgroup.subset_closure ⟨i, hxs i (by simp), rfl⟩
        · exact ih (fun j hj => hxs j (by simp [hj]))

lemma supported_iff_par (J : Set (B W)) (w : W) : Supported J w ↔ w ∈ par J := by
  constructor
  · rintro ⟨xs, _, hp, hall⟩
    exact (par_words J).mpr ⟨xs, hall, hp⟩
  · intro hw
    obtain ⟨xs, hall, hp⟩ := (par_words J).mp hw
    obtain ⟨ys, hs, hr, hprod⟩ := Coxeter.exists_reduced_subword xs
    exact ⟨ys, hr, hprod.symm.trans hp, fun i hi => hall i (hs.subset hi)⟩

lemma minimal_add {J : Set (B W)} {u v : W} (hv : v ∈ par J)
    (hmin : ∀ x ∈ par J, cs.length u ≤ cs.length (u * x)) :
    cs.length (u * v) = cs.length u + cs.length v := by
  obtain ⟨a, ha, hu⟩ := cs.exists_isReduced u
  obtain ⟨b, hb, hvp⟩ := cs.exists_isReduced v
  have hbJ := ((supported_iff_par J v).mpr hv).all_reduced hb hvp.symm
  obtain ⟨c, hc, hcred, hcp⟩ := Coxeter.exists_reduced_subword (a ++ b)
  obtain ⟨a', b', heq, hasub, hbsub⟩ := List.sublist_append_iff.mp hc
  have hprod : u * v = cs.wordProd a' * cs.wordProd b' := by
    calc
      u * v = cs.wordProd (a ++ b) := by rw [cs.wordProd_append, ← hu, ← hvp]
      _ = cs.wordProd c := hcp
      _ = cs.wordProd a' * cs.wordProd b' := by rw [heq, cs.wordProd_append]
  have hbmem : cs.wordProd b' ∈ par J :=
    (par_words J).mpr ⟨b', fun i hi => hbJ i (hbsub.subset hi), rfl⟩
  have hcoset : cs.wordProd a' = u * (v * (cs.wordProd b')⁻¹) := by
    calc
      cs.wordProd a' = (cs.wordProd a' * cs.wordProd b') * (cs.wordProd b')⁻¹ := by group
      _ = u * v * (cs.wordProd b')⁻¹ := by rw [← hprod]
      _ = u * (v * (cs.wordProd b')⁻¹) := mul_assoc _ _ _
  have hu_le : cs.length u ≤ cs.length (cs.wordProd a') := by
    rw [hcoset]
    exact hmin _ ((par J).mul_mem hv ((par J).inv_mem hbmem))
  have hla : a.length ≤ a'.length := by
    calc
      a.length = cs.length u := by rw [hu, ha]
      _ ≤ cs.length (cs.wordProd a') := hu_le
      _ ≤ a'.length := cs.length_wordProd_le a'
  have hae : a' = a := hasub.eq_of_length_le hla
  subst a'
  have hbp : cs.wordProd b' = v := by
    apply mul_left_cancel (a := u)
    simpa [← hu] using hprod.symm
  have hlb : b.length ≤ b'.length := by
    calc
      b.length = cs.length v := by rw [hvp, hb]
      _ = cs.length (cs.wordProd b') := congrArg cs.length hbp.symm
      _ ≤ b'.length := cs.length_wordProd_le b'
  have hbe : b' = b := hbsub.eq_of_length_le hlb
  subst b'
  have hred : cs.IsReduced (a ++ b) := by simpa only [heq] using hcred
  calc
    cs.length (u * v) = cs.length (cs.wordProd (a ++ b)) := by rw [cs.wordProd_append, ← hu, ← hvp]
    _ = (a ++ b).length := hred
    _ = cs.length u + cs.length v := by rw [List.length_append, hu, hvp, ha, hb]

lemma exists_minimal_parabolic (J : Set (B W)) (w : W) :
    ∃ u v : W, w = u * v ∧ v ∈ par J ∧
      ∀ x ∈ par J, cs.length u ≤ cs.length (u * x) := by
  let A : Set W := {u | ∃ v ∈ par J, w = u * v}
  have hn : A.Nonempty := ⟨w, 1, (par J).one_mem, by simp⟩
  obtain ⟨u, hu, hmin⟩ := (measure cs.length).wf.has_min A hn
  obtain ⟨v, hv, hw⟩ := hu
  refine ⟨u, v, hw, hv, ?_⟩
  intro x hx
  have hux : u * x ∈ A := by
    refine ⟨x⁻¹ * v, (par J).mul_mem ((par J).inv_mem hx) hv, ?_⟩
    rw [hw]
    group
  have hh := hmin (u * x) hux
  change ¬ cs.length (u * x) < cs.length u at hh
  exact Nat.le_of_not_lt hh

def erasureData : D8Erasure.Data (B W) (H0 W) where
  gen := gen
  generated := generated
  erase := erase
  erase_gen := erase_gen
  rank := fun f => cs.length (ev f)
  rank_left := fun f g => Coxeter.length_le_of_le (ev_mono_left f g)
  rank_right := fun f g => Coxeter.length_le_of_le (ev_mono_right f g)
  eq_left := eq_left_of_length_eq
  eq_right := eq_right_of_length_eq

lemma ev_ofWord (xs : List (B W)) : ev (ofWord xs) = act xs 1 := rfl

def lift (w : W) : H0 W := ofWord (cs.exists_isReduced w).choose

lemma ev_lift (w : W) : ev (lift w) = w := by
  obtain ⟨hr, hp⟩ := (cs.exists_isReduced w).choose_spec
  exact (act_reduced hr).trans hp.symm

lemma lift_ev (f : H0 W) : lift (ev f) = f := ev_injective (ev_lift (ev f))

lemma lift_of_reduced {xs : List (B W)} (hr : cs.IsReduced xs) :
    lift (cs.wordProd xs) = ofWord xs := by
  apply ev_injective
  rw [ev_lift, ev_ofWord, act_reduced hr]

lemma lift_mul {u v : W} (h : cs.length (u * v) = cs.length u + cs.length v) :
    lift (u * v) = lift u * lift v := by
  obtain ⟨a, ha, hu⟩ := cs.exists_isReduced u
  obtain ⟨b, hb, hv⟩ := cs.exists_isReduced v
  have hr : cs.IsReduced (a ++ b) := by
    unfold CoxeterSystem.IsReduced
    rw [cs.wordProd_append, ← hu, ← hv, h, hu, hv, ha, hb, List.length_append]
  calc
    lift (u * v) = lift (cs.wordProd (a ++ b)) := by rw [cs.wordProd_append, ← hu, ← hv]
    _ = ofWord (a ++ b) := lift_of_reduced hr
    _ = lift u * lift v := by rw [ofWord_append, hu, hv, lift_of_reduced ha, lift_of_reduced hb]

lemma ev_erase_supported (J : Set (B W)) (f : H0 W) : Supported J (ev (erase J f)) := by
  obtain ⟨xs, hx⟩ := f.prop
  have hf : f = ofWord xs := Subtype.ext hx.symm
  rw [hf, erase_ofWord]
  exact filter_supported J xs

lemma ev_erase_le (J : Set (B W)) (f : H0 W) : ev (erase J f) ≤ ev f := by
  obtain ⟨xs, hx⟩ := f.prop
  have hf : f = ofWord xs := Subtype.ext hx.symm
  rw [hf, erase_ofWord]
  exact act_sublist_le List.filter_sublist

lemma par_le_ev_erase {J : Set (B W)} {u : W} (hu : u ∈ par J) {f : H0 W}
    (h : u ≤ ev f) : u ≤ ev (erase J f) := by
  obtain ⟨xs, hx⟩ := f.prop
  have hf : f = ofWord xs := Subtype.ext hx.symm
  rw [hf, erase_ofWord]
  apply le_filter_act ((supported_iff_par J u).mpr hu)
  simpa only [hf, ev_ofWord] using h

lemma erase_fixed_par {J : Set (B W)} {u : W} (hu : u ∈ par J) : erase J (lift u) = lift u := by
  apply ev_injective
  apply le_antisymm
  · simpa [ev_lift] using ev_erase_le J (lift u)
  · rw [ev_lift]
    exact par_le_ev_erase hu (by rw [ev_lift])

lemma ev_gen_mul (i : B W) (f : H0 W) : ev (gen i * f) = dl i (ev f) := rfl

lemma dl_eq_self_iff (i : B W) (w : W) : dl i w = w ↔ cs.IsLeftDescent w i := by
  by_cases h : cs.IsLeftDescent w i
  · simp [dl, h]
  · simp only [dl, h, if_false, iff_false]
    intro heq
    have hh : cs.simple i = 1 := mul_right_cancel (b := w) (by simpa using heq)
    exact Coxeter.simple_ne_one i hh

lemma gen_mul_eq_iff (i : B W) (f : H0 W) : gen i * f = f ↔ cs.IsLeftDescent (ev f) i := by
  constructor
  · intro h
    apply (dl_eq_self_iff i (ev f)).mp
    simpa only [ev_gen_mul] using congrArg ev h
  · intro h
    apply ev_injective
    rw [ev_gen_mul]
    exact (dl_eq_self_iff i (ev f)).mpr h

lemma act_suffix (xs : List (B W)) (v : W) :
    ∃ u : W, act xs v = u * v ∧ cs.length (act xs v) = cs.length u + cs.length v := by
  induction xs with
  | nil => exact ⟨1, by simp [act], by simp [act]⟩
  | cons i xs ih =>
      obtain ⟨u, hu, hl⟩ := ih
      by_cases hd : cs.IsLeftDescent (act xs v) i
      · exact ⟨u, by simpa [act, dl, hd] using hu, by simpa [act, dl, hd] using hl⟩
      · have hlen := cs.not_isLeftDescent_iff.mp hd
        have hle : cs.length (cs.simple i * u) ≤ cs.length u + 1 := by
          simpa [cs.length_simple, add_comm] using cs.length_mul_le (cs.simple i) u
        have hle' : cs.length (cs.simple i * act xs v) ≤ cs.length (cs.simple i * u) + cs.length v := by
          rw [hu, ← mul_assoc]
          exact cs.length_mul_le _ _
        have heq : cs.length (cs.simple i * u) = cs.length u + 1 := by omega
        refine ⟨cs.simple i * u, ?_, ?_⟩
        · simp only [act, dl, hd, if_false]
          rw [hu, mul_assoc]
        · simp only [act, dl, hd, if_false]
          omega

lemma mul_suffix (f g : H0 W) : ∃ u : W,
    ev (f * g) = u * ev g ∧ cs.length (ev (f * g)) = cs.length u + cs.length (ev g) := by
  obtain ⟨xs, hx⟩ := f.prop
  change ∃ u, f.val (ev g) = u * ev g ∧ cs.length (f.val (ev g)) = cs.length u + cs.length (ev g)
  rw [← hx]
  exact act_suffix xs (ev g)

end
end D8Hecke


namespace D8Hecke
open List Coxeter CoxeterSystem Coxeter.CoxeterGroup
variable {W : Type*} [Coxeter.CoxeterGroup W]
noncomputable section

/-- Exactly the definition in the site's statement, expressed in the fixed Coxeter class. -/
def BPGroup (w : W) (J : Set (B W)) : Prop :=
  ∃ u v : W, w = u * v ∧ v ∈ par J ∧
    (∀ x ∈ par J, cs.length u ≤ cs.length (u * x)) ∧
    ∀ i ∈ J, (∃ word : List (B W), cs.IsReduced word ∧ cs.wordProd word = u ∧ i ∈ word) →
      cs.IsLeftDescent v i

lemma group_to_monoid {w : W} {J : Set (B W)} (h : BPGroup w J) :
    erasureData.BP (lift w) J := by
  obtain ⟨u, v, hw, hv, hmin, hcond⟩ := h
  have hmul : lift w = lift u * lift v := by rw [hw, lift_mul (minimal_add hv hmin)]
  have habs : erase J (lift u) * lift v = lift v := by
    obtain ⟨xs, hr, hp⟩ := cs.exists_isReduced u
    have he : lift u = ofWord xs := by rw [hp, lift_of_reduced hr]
    rw [he, erase_ofWord, ofWord_prod]
    apply erasureData.prod_absorb_left
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    have hiJ : i ∈ J := by simpa using (List.mem_filter.mp hi).2
    have hiw : i ∈ xs := (List.mem_filter.mp hi).1
    apply (gen_mul_eq_iff i (lift v)).mpr
    rw [ev_lift]
    exact hcond i hiJ ⟨xs, hr, hp.symm, hiw⟩
  have hq : erase J (lift w) = lift v := by
    rw [hmul, map_mul, erase_fixed_par hv, habs]
  change ∃ a, lift w = a * erase J (lift w)
  exact ⟨lift u, by rw [hq]; exact hmul⟩

lemma monoid_to_group {w : W} {J : Set (B W)}
    (h : erasureData.BP (lift w) J) : BPGroup w J := by
  obtain ⟨u, v, hw, hv, hmin⟩ := exists_minimal_parabolic J w
  have hlen : cs.length w = cs.length u + cs.length v := by
    rw [hw]; exact minimal_add hv hmin
  have hmul : lift w = lift u * lift v := by rw [hw, lift_mul (minimal_add hv hmin)]
  let b := erase J (lift w)
  have hbpar : ev b ∈ par J := (supported_iff_par J _).mp (ev_erase_supported J (lift w))
  obtain ⟨a, ha⟩ := h
  change lift w = a * b at ha
  obtain ⟨c, hc, hclen⟩ := mul_suffix a b
  have hwa : ev (a * b) = w := by rw [← ha, ev_lift]
  have hwc : w = c * ev b := by rwa [hwa] at hc
  have hlc : cs.length w = cs.length c + cs.length (ev b) := by rwa [hwa] at hclen
  have hcoset : c = u * (v * (ev b)⁻¹) := by
    have heq : u * v = c * ev b := hw.symm.trans hwc
    calc
      c = (c * ev b) * (ev b)⁻¹ := by group
      _ = (u * v) * (ev b)⁻¹ := by rw [← heq]
      _ = u * (v * (ev b)⁻¹) := mul_assoc _ _ _
  have hul : cs.length u ≤ cs.length c := by
    rw [hcoset]
    exact hmin _ ((par J).mul_mem hv ((par J).inv_mem hbpar))
  have hbl : cs.length (ev b) ≤ cs.length v := by omega
  have hvw : v ≤ w := by
    have hh := ev_mono_right (lift u) (lift v)
    simpa only [← hmul, ev_lift] using hh
  have hvb : v ≤ ev b := par_le_ev_erase hv (by simpa only [ev_lift] using hvw)
  have hev : ev b = v := (Coxeter.eq_of_le_of_length_ge hvb hbl).symm
  have hb : b = lift v := by
    apply ev_injective
    rw [ev_lift]
    exact hev
  have hq : erase J (lift w) = lift v := hb
  have habs : erase J (lift u) * lift v = lift v := by
    calc
      erase J (lift u) * lift v = erase J (lift u * lift v) := by rw [map_mul, erase_fixed_par hv]
      _ = erase J (lift w) := congrArg (erase J) hmul.symm
      _ = lift v := hq
  refine ⟨u, v, hw, hv, hmin, ?_⟩
  intro i hiJ hword
  obtain ⟨xs, hr, hp, hi⟩ := hword
  have he : lift u = ofWord xs := by rw [← hp, lift_of_reduced hr]
  have hl : ((xs.map gen).map (erase J)).prod * lift v = lift v := by
    rw [← map_list_prod, ← ofWord_prod, ← he]
    exact habs
  have hm : erase J (gen i) ∈ (xs.map gen).map (erase J) :=
    List.mem_map.mpr ⟨gen i, List.mem_map.mpr ⟨i, hi, rfl⟩, rfl⟩
  have hgi : gen i * lift v = lift v := by
    simpa [erase_gen, hiJ] using erasureData.absorb_letters_left _ (lift v) hl _ hm
  have hd := (gen_mul_eq_iff i (lift v)).mp hgi
  simpa only [ev_lift] using hd

/-- The type-free lattice argument after constructing and identifying H_0(W). -/
theorem group_lattice {w : W} {J K : Set (B W)} (hJ : BPGroup w J) (hK : BPGroup w K) :
    BPGroup w (J ∩ K) ∧ BPGroup w (J ∪ K) := by
  have hh := erasureData.lattice_closed (group_to_monoid hJ) (group_to_monoid hK)
  exact ⟨monoid_to_group hh.1, monoid_to_group hh.2⟩

end
end D8Hecke

/-- Closure of BP subsets for arbitrary Coxeter systems, by 0-Hecke erasures. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2512_08168.main := by
  intro I W inst M cs0 w J K hJ hK
  letI : Coxeter.CoxeterGroup W :=
    { toGroup := inst, B := I, M := M, cs := cs0 }
  change D8Hecke.BPGroup w J at hJ
  change D8Hecke.BPGroup w K at hK
  change D8Hecke.BPGroup w (J ∩ K) ∧ D8Hecke.BPGroup w (J ∪ K)
  exact D8Hecke.group_lattice hJ hK

