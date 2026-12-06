import OMAReductions.R_Erdos789_erdos_789_variants_sq_R1_H2_R1
import Mathlib

/-!
# Erdos789.erdos_789.variants.sq.R1.H2.R1.H1: `n ≤ C t(n)^2` gives `√n = O(t(n))`

`√n ≤ √(C t^2) = √C t` for `n ≥ N`.
-/

theorem OMA.solution : OMA.R_Erdos789_erdos_789_variants_sq_R1_H2_R1.H1 := by
  rintro ⟨C, N, hC, hN⟩
  refine Asymptotics.IsBigO.of_bound (Real.sqrt C) (Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have h : (n : ℝ) ≤ (C : ℝ) * ((Erdos789.subsetSumThreshold n : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hN n hn
  calc Real.sqrt n ≤ Real.sqrt ((C : ℝ) * ((Erdos789.subsetSumThreshold n : ℕ) : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h
    _ = Real.sqrt C * (Erdos789.subsetSumThreshold n : ℝ) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
