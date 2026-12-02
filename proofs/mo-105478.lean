import OMAStatements.S_mo_105478
import Mathlib

/-!
Disproof of mo-105478. On `ℝ² ≅ ℂ` take `m(x, y) = conj(x) · conj(y)`, i.e.
`m x y = (x₀y₀ - x₁y₁, -(x₀y₁ + x₁y₀))`. It is bilinear and commutative, and has no zero divisors
since `|m x y|² = |x|²|y|²`, but it is not associative:
`m (m i i) 1 = -1` while `m i (m i 1) = 1`.
-/

namespace OMA.P_mo_105478

def mm : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => ![x 0 * y 0 - x 1 * y 1, -(x 0 * y 1 + x 1 * y 0)])
    (fun x x' y => by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y => by ext i; fin_cases i <;> simp <;> ring)
    (fun x y y' => by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y => by ext i; fin_cases i <;> simp <;> ring)

end OMA.P_mo_105478

open OMA.P_mo_105478 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_105478.main) := by
  intro h
  have hc : ∀ x y, mm x y = mm y x := by
    intro x y; ext i; fin_cases i <;> simp [mm] <;> ring
  have hz : ∀ x y, mm x y = 0 → x = 0 ∨ y = 0 := by
    intro x y hxy
    have h0 := congrFun hxy 0
    have h1 := congrFun hxy 1
    simp [mm] at h0 h1
    have key : (x 0 ^ 2 + x 1 ^ 2) * (y 0 ^ 2 + y 1 ^ 2) = 0 := by
      have : (x 0 * y 0 - x 1 * y 1) ^ 2 + (x 0 * y 1 + x 1 * y 0) ^ 2 = 0 := by
        rw [h0]; nlinarith [h1]
      nlinarith [this]
    rcases mul_eq_zero.1 key with hx | hy
    · left; ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    · right; ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  have := (h 2 mm hc hz).1 ![0, 1] ![0, 1] ![1, 0]
  have := congrFun this 0
  simp [mm] at this
  norm_num at this
