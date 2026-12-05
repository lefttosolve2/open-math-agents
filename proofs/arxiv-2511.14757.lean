import OMAStatements.S_arxiv_2511_14757
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_14757.main := by
  intro d η s hη hs x y p
  have h1s : 0 < 1 - s := sub_pos.mpr hs
  have hbase : 0 < 2 * Real.pi * η * (1 - s) :=
    mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) hη) h1s
  have hc : 0 < (2 * Real.pi * η * (1 - s)) ^ (-(d : ℝ) / 2) :=
    Real.rpow_pos_of_pos hbase _
  have hη0 : η ≠ 0 := hη.ne'
  have h1s0 : 1 - s ≠ 0 := h1s.ne'
  have hfun : (fun z => Real.log (p z)) = fun z : EuclideanSpace ℝ (Fin d) =>
      Real.log ((2 * Real.pi * η * (1 - s)) ^ (-(d : ℝ) / 2))
        - ‖z - y‖ ^ 2 * (2 * η * (1 - s))⁻¹ := by
    funext z
    show Real.log (_ * Real.exp _) = _
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hgrad : HasGradientAt (fun z : EuclideanSpace ℝ (Fin d) =>
      Real.log ((2 * Real.pi * η * (1 - s)) ^ (-(d : ℝ) / 2))
        - ‖z - y‖ ^ 2 * (2 * η * (1 - s))⁻¹)
      ((-(2 * (2 * η * (1 - s))⁻¹)) • (x - y)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h := (((hasFDerivAt_sub_const (𝕜 := ℝ) (x := x) y).norm_sq).mul_const
      ((2 * η * (1 - s))⁻¹)).const_sub
      (Real.log ((2 * Real.pi * η * (1 - s)) ^ (-(d : ℝ) / 2)))
    refine h.congr_fderiv ?_
    ext v
    simp
    ring
  rw [hfun, hgrad.gradient, smul_smul, ← neg_sub x y, smul_neg, ← neg_smul]
  congr 1
  field_simp
