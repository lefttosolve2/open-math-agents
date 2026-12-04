import OMAStatements.S_arxiv_2501_00344
import Mathlib

open OMA.S_arxiv_2501_00344 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_00344.main := by
  intro τ _
  have hν : 0 < nu τ := by
    unfold nu
    apply div_pos one_pos
    apply Real.rpow_pos_of_pos
    exact lt_of_lt_of_le one_pos (le_max_left _ _)
  set ν := nu τ with hν_def
  have h32 : 0 < ν ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hν _
  refine ⟨?_, ?_⟩
  · simp only [profile, mul_zero, zero_add, ← hν_def]
    rw [← Real.rpow_mul hν.le]
    norm_num
  · intro x hx
    have hw : 0 < (3 / 2 : ℝ) * x + ν ^ (3 / 2 : ℝ) := by positivity
    have hd : HasDerivAt (fun y => (3 / 2 : ℝ) * y + ν ^ (3 / 2 : ℝ)) (3 / 2) x := by
      simpa using ((hasDerivAt_id x).const_mul (3 / 2 : ℝ)).add_const (ν ^ (3 / 2 : ℝ))
    have := (hd.rpow_const (p := (2 / 3 : ℝ)) (Or.inl hw.ne')).sub_const ν
    have h2 : HasDerivAt (profile τ) ((3 / 2 : ℝ) * (2 / 3) * ((3 / 2 : ℝ) * x + ν ^ (3 / 2 : ℝ)) ^ ((2 / 3 : ℝ) - 1)) x := this
    refine h2.congr_deriv ?_
    simp only [profile, ← hν_def, add_sub_cancel]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hw.le, show (2 / 3 : ℝ) - 1 = -(1 / 3) by norm_num,
      Real.rpow_neg hw.le]
    norm_num
