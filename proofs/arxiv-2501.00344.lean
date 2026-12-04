import OMAStatements.S_arxiv_2501_00344
import Mathlib

open OMA.S_arxiv_2501_00344 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_00344.main := by
  intro τ _
  have hν : 0 < nu τ := by
    unfold nu
    have : (0:ℝ) < max 1 (Real.log τ) := lt_of_lt_of_le one_pos (le_max_left _ _)
    positivity
  set ν := nu τ with hνdef
  have hc : 0 < ν ^ (3/2 : ℝ) := Real.rpow_pos_of_pos hν _
  refine ⟨?_, ?_⟩
  · unfold profile
    rw [← hνdef, mul_zero, zero_add, ← Real.rpow_mul hν.le]
    norm_num
  · intro x hx
    set u := (3/2 : ℝ) * x + ν ^ (3/2 : ℝ) with hu
    have hu0 : 0 < u := by positivity
    have hd : HasDerivAt (fun y : ℝ => (3/2 : ℝ) * y + ν ^ (3/2 : ℝ)) (3/2) x := by
      simpa using ((hasDerivAt_id x).const_mul (3/2 : ℝ)).add_const (ν ^ (3/2 : ℝ))
    have hd2 := (hd.rpow_const (p := (2/3 : ℝ)) (Or.inl hu0.ne')).sub_const ν
    have hprof : profile τ = fun y => ((3/2 : ℝ) * y + ν ^ (3/2 : ℝ)) ^ (2/3 : ℝ) - ν := by
      funext y; rfl
    rw [hprof]
    refine hd2.congr_deriv ?_
    show 3/2 * (2/3 : ℝ) * u ^ ((2/3 : ℝ) - 1) = 1 / Real.sqrt (ν + (u ^ (2/3 : ℝ) - ν))
    have e1 : ν + (u ^ (2/3 : ℝ) - ν) = u ^ (2/3 : ℝ) := by ring
    rw [e1, Real.sqrt_eq_rpow, ← Real.rpow_mul hu0.le]
    have e2 : u ^ ((2/3 : ℝ) - 1) = (u ^ ((2/3 : ℝ) * (1/2)))⁻¹ := by
      rw [← Real.rpow_neg hu0.le]; norm_num
    rw [e2]
    norm_num
