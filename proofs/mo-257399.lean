import OMAStatements.S_mo_257399
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257399.main) := by
  intro h
  unfold OMA.S_mo_257399.e at h
  have h1 := Complex.abs_arg_le_pi ((-Complex.I) / Complex.exp (Real.pi / 4 * Complex.I))
  have hpi := Real.pi_gt_three
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hle : |Complex.arg ((-Complex.I) / Complex.exp (Real.pi / 4 * Complex.I))| / (2 * Real.pi)
      ≤ 1 / 2 := by
    rw [div_le_iff₀ hpos]
    linarith
  rw [h] at hle
  linarith
