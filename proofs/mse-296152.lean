import OMAStatements.S_mse_296152
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_296152.main := by
  intro x y p t hp ht0 ht1
  have hs : 0 ≤ 1 - t := by linarith
  have h1 := (convexOn_rpow hp).2 (Set.mem_Ici.mpr (abs_nonneg x)) (Set.mem_Ici.mpr (abs_nonneg y)) ht0 hs (by ring)
  simp only [smul_eq_mul] at h1
  have h2 : |t * x + (1 - t) * y| ≤ t * |x| + (1 - t) * |y| := by
    calc |t * x + (1 - t) * y| ≤ |t * x| + |(1 - t) * y| := by
          first
            | exact abs_add_le _ _
            | exact abs_add _ _
      _ = t * |x| + (1 - t) * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg hs]
  calc |t * x + (1 - t) * y| ^ p ≤ (t * |x| + (1 - t) * |y|) ^ p := Real.rpow_le_rpow (abs_nonneg _) h2 (by linarith)
    _ ≤ t * |x| ^ p + (1 - t) * |y| ^ p := h1
