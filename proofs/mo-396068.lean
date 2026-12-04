import OMAStatements.S_mo_396068
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_396068.main := by
  intro a X C hX hsum hC j
  have hterm : ∀ i, ‖a i j * X i‖ ≤ |a i j| := by
    intro i
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |a i j| * |X i| ≤ |a i j| * 1 := by gcongr; exact hX i
      _ = |a i j| := mul_one _
  have hnonneg : ∀ i, 0 ≤ ‖a i j * X i‖ := fun i => norm_nonneg _
  have hsn : Summable (fun i => ‖a i j * X i‖) :=
    Summable.of_nonneg_of_le hnonneg hterm (hsum j)
  calc
    |∑' i, a i j * X i| = ‖∑' i, a i j * X i‖ := by rw [Real.norm_eq_abs]
    _ ≤ ∑' i, ‖a i j * X i‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' i, |a i j| := hsn.tsum_le_tsum hterm (hsum j)
    _ ≤ C := hC j
