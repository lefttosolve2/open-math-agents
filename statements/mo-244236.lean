import Mathlib

/-!
# Nichols–Richmond alternatives for integral fusion rings
Source: https://mathoverflow.net/questions/244236

The question asks whether the dimension-two alternatives for fusion categories
also hold for integral fusion rings. Yes. Right multiplication by the selected
basis element and by its dual produces a bipartite graph. The dimensions satisfy
the eigenvalue-two equation, and the component of the unit yields one of the
three displayed fusion-subring types whenever the stabilizer is trivial.

The basis is finite, has a distinguished unit and a duality, and the structure
constants are associative nonnegative integers with the based-ring duality
axioms. The positive integral dimension character is the Frobenius–Perron
dimension. A fusion subring is specified by its subset of basis elements;
its type counts those elements in each dimension. The question page attributes
an affirmative answer to Sonia Natale by email. Dong, Natale and Vendramin
state the fusion-category result in Theorem 3.4 of arXiv:1209.1726.
-/

open scoped BigOperators
open Classical

namespace OMA.S_mo_244236

structure IntegralFusionRules (B : Type*) [Fintype B] where
  unit : B
  dual : B → B
  dual_involution : Function.Involutive dual
  mulCoeff : B → B → B → ℕ
  left_unit : ∀ a b, mulCoeff unit a b = if a = b then 1 else 0
  right_unit : ∀ a b, mulCoeff a unit b = if a = b then 1 else 0
  unit_coeff : ∀ a b, mulCoeff a b unit = if dual a = b then 1 else 0
  dual_mul : ∀ a b c, mulCoeff (dual b) (dual a) (dual c) = mulCoeff a b c
  frobenius : ∀ a b c, mulCoeff c (dual b) a = mulCoeff a b c
  assoc : ∀ a b c d,
    (∑ e, mulCoeff a b e * mulCoeff e c d) = ∑ e, mulCoeff b c e * mulCoeff a e d
  dim : B → ℕ
  dim_pos : ∀ a, 0 < dim a
  dim_unit : dim unit = 1
  dim_dual : ∀ a, dim (dual a) = dim a
  dim_mul : ∀ a b, ∑ c, mulCoeff a b c * dim c = dim a * dim b

namespace IntegralFusionRules

variable {B : Type*} [Fintype B] (R : IntegralFusionRules B)

def IsFusionSubring (S : Finset B) : Prop :=
  R.unit ∈ S ∧ (∀ a ∈ S, R.dual a ∈ S) ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c, 0 < R.mulCoeff a b c → c ∈ S

def HasType (S : Finset B) (counts : ℕ → ℕ) : Prop :=
  ∀ d, (S.filter fun a => R.dim a = d).card = counts d

end IntegralFusionRules

theorem main :
    ∀ (B : Type) [Fintype B] (R : IntegralFusionRules B) (x : B),
      R.dim x = 2 →
      (∃ g, g ≠ R.unit ∧ R.dim g = 1 ∧ R.mulCoeff g x x = 1) ∨
      (∃ S, R.IsFusionSubring S ∧
        R.HasType S (fun d => if d = 1 then 2 else if d = 2 then 1 else if d = 3 then 2 else 0) ∧
        x ∉ S ∧
        ∃ g ∈ S, g ≠ R.unit ∧ R.dim g = 1 ∧ R.mulCoeff g g R.unit = 1 ∧
          R.mulCoeff g x x = 0) ∨
      (∃ S, R.IsFusionSubring S ∧
        R.HasType S (fun d => if d = 1 then 3 else if d = 3 then 1 else 0)) ∨
      (∃ S, R.IsFusionSubring S ∧
        R.HasType S (fun d => if d = 1 then 1 else if d = 3 then 2
          else if d = 4 ∨ d = 5 then 1 else 0)) := by
  sorry

end OMA.S_mo_244236
