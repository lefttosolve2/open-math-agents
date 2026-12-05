import OMAStatements.S_mo_396068
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_396068.main := by
  intro a X C hX hs hC j
  have hb : ∀ i, |a i j * X i| ≤ |a i j| := fun i => by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hX i)
  have hsum : Summable (fun i => |a i j * X i|) := Summable.of_nonneg_of_le (fun i => abs_nonneg _) hb (hs j)
  calc |∑' i, a i j * X i| ≤ ∑' i, |a i j * X i| := by
        have := norm_tsum_le_tsum_norm (f := fun i => a i j * X i) (by simpa [Real.norm_eq_abs] using hsum)
        simpa [Real.norm_eq_abs] using this
    _ ≤ ∑' i, |a i j| := by
        first
        | exact hsum.tsum_le_tsum hb (hs j)
        | exact tsum_le_tsum hb hsum (hs j)
    _ ≤ C := hC j
