import OMAStatements.S_mo_155506
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic

/-!
# Disproof for MathOverflow 155506

Refutes `x₁ * x₂ = x₂ * x₁` in `MonoidAlgebra ℚ (Equiv.Perm ℤ)` for `x₁ = y₁` and `x₂ = y₂ + s₁`.
Comparing coefficients at `y₁ * s₁` shows `(y₁ * s₁) 0 = 1`, whereas `(y₁ * y₂) 0 = 2`,
`(y₂ * y₁) 0 = 2`, and `(s₁ * y₁) 0 = 3`, so `(x₁ * x₂).coeff (y₁ * s₁) = 1 ≠ 0 = (x₂ * x₁).coeff (y₁ * s₁)`.
-/

open OMA.S_mo_155506

/-- `x₁` and `x₂ = y₂ + s₁` do not commute in `MonoidAlgebra ℚ (Equiv.Perm ℤ)` because the
coefficient of `y₁ * s₁` is `1` in `x₁ * x₂` and `0` in `x₂ * x₁`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155506.main) := by
  intro h
  have hcoeff := congrArg (fun f : MonoidAlgebra ℚ (Equiv.Perm ℤ) => f.coeff (y₁ * s₁)) h
  have hy1s1_0 : (y₁ * s₁) 0 = 1 := by simp [Equiv.Perm.mul_apply, y₁, s₁]
  have hy1y2_0 : (y₁ * y₂) 0 = 2 := by simp [Equiv.Perm.mul_apply, y₁, y₂]
  have hy2y1_0 : (y₂ * y₁) 0 = 2 := by simp [Equiv.Perm.mul_apply, y₁, y₂]
  have hs1y1_0 : (s₁ * y₁) 0 = 3 := by simp [Equiv.Perm.mul_apply, y₁, s₁]
  have hne1 : y₁ * y₂ ≠ y₁ * s₁ := fun heq => by
    have := congrArg (fun σ : Equiv.Perm ℤ => σ 0) heq
    omega
  have hne2 : y₂ * y₁ ≠ y₁ * s₁ := fun heq => by
    have := congrArg (fun σ : Equiv.Perm ℤ => σ 0) heq
    omega
  have hne3 : s₁ * y₁ ≠ y₁ * s₁ := fun heq => by
    have := congrArg (fun σ : Equiv.Perm ℤ => σ 0) heq
    omega
  have hx12 : x₁ * x₂ = MonoidAlgebra.single (y₁ * y₂) (1 : ℚ) +
      MonoidAlgebra.single (y₁ * s₁) (1 : ℚ) := by
    unfold x₁ x₂
    simp only [MonoidAlgebra.of_apply, mul_add, MonoidAlgebra.single_mul_single, one_mul]
  have hx21 : x₂ * x₁ = MonoidAlgebra.single (y₂ * y₁) (1 : ℚ) +
      MonoidAlgebra.single (s₁ * y₁) (1 : ℚ) := by
    unfold x₁ x₂
    simp only [MonoidAlgebra.of_apply, add_mul, MonoidAlgebra.single_mul_single, one_mul]
  rw [hx12, hx21] at hcoeff
  simp [hne1, hne2, hne3] at hcoeff
