import Mathlib

/-!
# Regular-like element in a right ideal of a semiprime right nonsingular Goldie-dim ring

Source: https://mathoverflow.net/questions/471764

Status: known result (MathOverflow, sara, 2024-05-22)

Let `R` be a semiprime, right nonsingular ring of finite right uniform (Goldie) dimension.
The asker asks how to show that for every nonzero right ideal `I` of `R`, there exists an
element `y ∈ I` such that `I ∩ r.ann_R(y) = {0}`.

Conventions:
* Right ideals of a ring `R` are modeled as `Submodule Rᵐᵒᵖ R`, where `MulOpposite.op r • x = x * r`.
* `IsSemiprime R` is the standard condition `∀ a : R, (∀ r : R, a * r * a = 0) → a = 0`.
* `rAnn y` is the right annihilator `{r : R | y * r = 0}` as a right ideal of `R`.
* `IsRightNonsingular R` states that the right singular ideal is zero: if `rAnn x` is an
  essential right ideal of `R`, then `x = 0`.
* `HasFiniteRightUniformDim R` states that `R` contains no infinite direct sum of nonzero
  right ideals (i.e., no sequence `J : ℕ → Submodule Rᵐᵒᵖ R` of nonzero right ideals with
  `J n ⊓ ⨆ k < n, J k = ⊥` for all `n`).
* `main` states that every nonzero right ideal `I` contains an element `y ∈ I` with
  `I ⊓ rAnn y = ⊥`.
-/

namespace OMA.S_mo_471764

/-- The right annihilator `{r : R | y * r = 0}` of `y : R`, as a right ideal of `R`. -/
def rAnn {R : Type} [Ring R] (y : R) : Submodule Rᵐᵒᵖ R where
  carrier := { r : R | y * r = 0 }
  add_mem' := fun {a b} ha hb => by
    change y * (a + b) = 0
    rw [mul_add, ha, hb, add_zero]
  zero_mem' := by
    change y * 0 = 0
    exact mul_zero y
  smul_mem' := fun r {a} ha => by
    change y * (a * r.unop) = 0
    rw [← mul_assoc, ha, zero_mul]

/-- A ring `R` is semiprime if `a * R * a = 0` implies `a = 0`. -/
def IsSemiprime (R : Type) [Ring R] : Prop :=
  ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0

/-- A right ideal `E` is essential if it intersects every nonzero right ideal nontrivially. -/
def IsEssentialRightIdeal {R : Type} [Ring R] (E : Submodule Rᵐᵒᵖ R) : Prop :=
  ∀ J : Submodule Rᵐᵒᵖ R, J ≠ ⊥ → E ⊓ J ≠ ⊥

/-- A ring `R` is right nonsingular if its right singular ideal is zero. -/
def IsRightNonsingular (R : Type) [Ring R] : Prop :=
  ∀ x : R, IsEssentialRightIdeal (rAnn x) → x = 0

/-- A ring `R` has finite right uniform dimension if it contains no infinite direct sum
of nonzero right ideals. -/
def HasFiniteRightUniformDim (R : Type) [Ring R] : Prop :=
  ¬ ∃ J : ℕ → Submodule Rᵐᵒᵖ R,
    (∀ n, J n ≠ ⊥) ∧ ∀ n, J n ⊓ (⨆ (k : ℕ) (_ : k < n), J k) = ⊥

/-- Every nonzero right ideal `I` of a semiprime, right nonsingular ring of finite right
uniform dimension contains an element `y ∈ I` with `I ⊓ rAnn y = ⊥`. -/
theorem main : ∀ (R : Type) [Ring R],
    IsSemiprime R → IsRightNonsingular R → HasFiniteRightUniformDim R →
    ∀ I : Submodule Rᵐᵒᵖ R, I ≠ ⊥ →
      ∃ y ∈ I, I ⊓ rAnn y = ⊥ := by
  sorry

end OMA.S_mo_471764
