import OMAStatements.S_mo_431657
import Mathlib

/-!
# Proof for MathOverflow 431657

Source: https://mathoverflow.net/questions/431657

We prove `OMA.S_mo_431657.main` with `k = 2`, `l = 2`, `n = 5` (`2 + 2 < 5`), taking
observations `(x₀ y₀, x₀ y₁, x₁ y₀, 0, 0)` and target `b = (0, 1, 1, 0, 0)`.
No pair `(x, y)` attains `0` objective (since `x₀ y₀ = 0` forces either `x₀ y₁ = 0` or
`x₁ y₀ = 0`), while `u = ![ε, ε⁻¹]`, `v = ![ε, ε⁻¹]` yields objective `ε ^ 4`, which can
be made strictly smaller than any attained positive objective.
-/

namespace OMA.P_mo_431657

open scoped Matrix

private theorem mo_431657_proof : type_of% @OMA.S_mo_431657.main := by
  let A : Fin 5 → Matrix (Fin 2) (Fin 2) ℝ := fun i =>
    Matrix.of fun r c =>
      if i = 0 ∧ r = 0 ∧ c = 0 then 1
      else if i = 1 ∧ r = 0 ∧ c = 1 then 1
      else if i = 2 ∧ r = 1 ∧ c = 0 then 1
      else 0
  let b : Fin 5 → ℝ := fun i => if i = 1 ∨ i = 2 then 1 else 0
  refine ⟨2, 2, 5, A, b, by norm_num, ?_⟩
  rintro ⟨x, y, hmin⟩
  have heval : ∀ (u v : Fin 2 → ℝ),
      (∑ i : Fin 5, (b i - u ⬝ᵥ (A i *ᵥ v)) ^ 2) =
        (0 - u 0 * v 0) ^ 2 + (1 - u 0 * v 1) ^ 2 + (1 - u 1 * v 0) ^ 2 := by
    intro u v
    rw [Fin.sum_univ_five]
    simp [A, b, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hpos : 0 < (0 - x 0 * y 0) ^ 2 + (1 - x 0 * y 1) ^ 2 + (1 - x 1 * y 0) ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : x 0 * y 0 = 0 := by
      nlinarith [sq_nonneg (0 - x 0 * y 0), sq_nonneg (1 - x 0 * y 1), sq_nonneg (1 - x 1 * y 0)]
    have h1 : x 0 * y 1 = 1 := by
      nlinarith [sq_nonneg (0 - x 0 * y 0), sq_nonneg (1 - x 0 * y 1), sq_nonneg (1 - x 1 * y 0)]
    have h2 : x 1 * y 0 = 1 := by
      nlinarith [sq_nonneg (0 - x 0 * y 0), sq_nonneg (1 - x 0 * y 1), sq_nonneg (1 - x 1 * y 0)]
    rcases mul_eq_zero.mp h0 with hx0 | hy0
    · rw [hx0, zero_mul] at h1; norm_num at h1
    · rw [hy0, mul_zero] at h2; norm_num at h2
  set S : ℝ := (0 - x 0 * y 0) ^ 2 + (1 - x 0 * y 1) ^ 2 + (1 - x 1 * y 0) ^ 2
  let ε : ℝ := min (1 / 2) (S / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos hpos)
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_S : ε ≤ S / 2 := min_le_right _ _
  have hε2 : ε ^ 2 ≤ ε / 2 := by nlinarith
  have hε4_le : ε ^ 4 ≤ ε ^ 2 / 4 := by nlinarith [sq_nonneg ε]
  have hε4 : ε ^ 4 < S := by linarith
  let u : Fin 2 → ℝ := ![ε, ε⁻¹]
  let v : Fin 2 → ℝ := ![ε, ε⁻¹]
  have hle := hmin u v
  rw [heval x y, heval u v] at hle
  have huv : (0 - u 0 * v 0) ^ 2 + (1 - u 0 * v 1) ^ 2 + (1 - u 1 * v 0) ^ 2 = ε ^ 4 := by
    simp only [u, v, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_inv_cancel₀ hε_pos.ne', inv_mul_cancel₀ hε_pos.ne']
    ring
  rw [huv] at hle
  linarith

end OMA.P_mo_431657

open OMA.P_mo_431657

theorem OMA.solution : type_of% @OMA.S_mo_431657.main := mo_431657_proof
