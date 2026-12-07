import OMAStatements.S_mse_4566005
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4566005.main := by
  intro a ha
  have hb : ∀ k, |a k| ≤ ∑' j, |a j| := fun k => ha.le_tsum k (fun j _ => abs_nonneg _)
  refine Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => ?_) (ha.mul_left ((∑' j, |a j|) ^ 2))
  rw [abs_pow]
  have h0 := abs_nonneg (a k)
  have h1 := hb k
  have h3 := mul_le_mul h1 h1 h0 (h0.trans h1)
  nlinarith
