import OMAStatements.S_mo_437250
import Mathlib

/-!
# MO 437250: a 2×2 determinant vanishes

With `A = w₁^(qⁿ)`, `B = w₂^(qⁿ)`, `C = w₁^(qᵐ)`, `D = w₂^(qᵐ)`, the hypotheses are `b₁ A + b₂ B = 0`
and `b₁ C + b₂ D = 0`. Then `b₁ (A D - C B) = (b₁ A) D - (b₁ C) B = -b₂ B D + b₂ D B = 0`, and
`b₁ ≠ 0`.
-/

namespace OMA.P437250

theorem main' : ∀ (K : Type*) [Field K] (q n m : ℕ) (b₁ b₂ w₁ w₂ : K),
    b₁ ≠ 0 → b₁*w₁^(q^n)+b₂*w₂^(q^n)=0 →
    b₁*w₁^(q^m)+b₂*w₂^(q^m)=0 →
    w₁^(q^n)*w₂^(q^m)=w₁^(q^m)*w₂^(q^n) := by
  intro K _ q n m b₁ b₂ w₁ w₂ hb h1 h2
  have key : b₁ * (w₁^(q^n)*w₂^(q^m) - w₁^(q^m)*w₂^(q^n)) = 0 := by
    linear_combination w₂^(q^m) * h1 - w₂^(q^n) * h2
  have := (mul_eq_zero.mp key).resolve_left hb
  exact sub_eq_zero.mp this

end OMA.P437250

theorem OMA.solution : type_of% @OMA.S_mo_437250.main := OMA.P437250.main'
