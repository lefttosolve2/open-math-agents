import OMAStatements.S_mo_396068
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_396068.main := by
  intro a X C hX hs hC j
  have hb : ∀ i, ‖a i j * X i‖ ≤ |a i j| := by
    intro i
    rw [Real.norm_eq_abs, abs_mul]
    calc |a i j| * |X i| ≤ |a i j| * 1 := mul_le_mul_of_nonneg_left (hX i) (abs_nonneg _)
      _ = |a i j| := mul_one _
  have hsum : Summable (fun i => a i j * X i) := Summable.of_norm_bounded (hs j) hb
  calc |∑' i, a i j * X i| = ‖∑' i, a i j * X i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' i, ‖a i j * X i‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' i, |a i j| := hsum.norm.tsum_le_tsum hb (hs j)
    _ ≤ C := hC j
