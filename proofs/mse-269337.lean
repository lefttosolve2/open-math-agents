import OMAStatements.S_mse_269337
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_269337.main := by
  have heq : (fun n : ℕ => Real.sqrt ((n : ℝ) + 1000) - Real.sqrt (n : ℝ)) =
      fun n : ℕ => 1000 / (Real.sqrt ((n : ℝ) + 1000) + Real.sqrt (n : ℝ)) := by
    funext n
    have h1 : (0 : ℝ) < Real.sqrt ((n : ℝ) + 1000) := Real.sqrt_pos.mpr (by positivity)
    have h2 := Real.sqrt_nonneg (n : ℝ)
    rw [eq_div_iff (by positivity)]
    have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) + 1000 by positivity)
    have h4 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
    linear_combination h3 - h4
  rw [heq]
  apply Filter.Tendsto.div_atTop tendsto_const_nhds
  apply Filter.tendsto_atTop_mono (f := fun n : ℕ => Real.sqrt (n : ℝ))
  · intro n
    have := Real.sqrt_nonneg ((n : ℝ) + 1000)
    linarith
  · exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
