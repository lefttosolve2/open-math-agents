import OMAStatements.S_mo_396068

namespace OMA.P_mo_396068
open OMA.S_mo_396068

theorem solution : ∀ (a : ℕ → ℕ → ℝ) (X : ℕ → ℝ) (C : ℝ),
  (∀ i, |X i| ≤ 1) → (∀ j, Summable fun i => |a i j|) →
  (∀ j, (∑' i, |a i j|) ≤ C) →
  ∀ j, |∑' i, a i j * X i| ≤ C := by
  intro a X C hX hsum hC j
  have hnorm : ∀ i, ‖a i j * X i‖ ≤ |a i j| := by
    intro i
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hX i)
  have habs_sum : Summable (fun i => ‖a i j * X i‖) :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) hnorm (hsum j)
  calc |∑' i, a i j * X i|
      = ‖∑' i, a i j * X i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' i, ‖a i j * X i‖ := norm_tsum_le_tsum_norm habs_sum
    _ ≤ ∑' i, |a i j| := habs_sum.tsum_le_tsum hnorm (hsum j)
    _ ≤ C := hC j

end OMA.P_mo_396068

theorem OMA.solution : type_of% @OMA.S_mo_396068.main := OMA.P_mo_396068.solution
