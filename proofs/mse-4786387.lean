import OMAStatements.S_mse_4786387
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4786387.main := by
  intro hb
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hb
  have hpos : (0 : ℝ) < |R| + 1 := by positivity
  have hm : ((-(|R| + 1), 0) : ℝ × ℝ) ∈ {p : ℝ × ℝ | p.1 + p.2 < 0} := by
    show -(|R| + 1) + 0 < 0
    linarith
  have h1 := hR _ hm
  have h2 : |R| + 1 ≤ ‖((-(|R| + 1), 0) : ℝ × ℝ)‖ := by
    have e : ‖((-(|R| + 1), 0) : ℝ × ℝ).1‖ = |R| + 1 := by
      show ‖-(|R| + 1)‖ = |R| + 1
      rw [Real.norm_eq_abs, abs_neg, abs_of_pos hpos]
    calc |R| + 1 = ‖((-(|R| + 1), 0) : ℝ × ℝ).1‖ := e.symm
      _ ≤ ‖((-(|R| + 1), 0) : ℝ × ℝ)‖ := norm_fst_le _
  linarith [le_abs_self R]
