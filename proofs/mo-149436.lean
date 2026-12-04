import OMAStatements.S_mo_149436
import Mathlib

private lemma df (x : ℝ) : HasDerivAt (fun y : ℝ => 3 * Real.exp (-y^2)) (3 * Real.exp (-x^2) * (-2*x)) x := by
  have hi : HasDerivAt (fun y : ℝ => -y^2) (-2*x) x := by
    have h := (hasDerivAt_pow 2 x).neg
    change HasDerivAt (fun y : ℝ => -y^2) (-(↑(2:ℕ) * x^(2-1))) x at h
    simpa using h
  simpa [mul_assoc] using hi.exp.const_mul 3

theorem OMA.solution : type_of% @OMA.S_mo_149436.main := by
  dsimp only
  have heq : deriv (fun y : ℝ => 3 * Real.exp (-y^2)) = fun x => 3 * Real.exp (-x^2) * (-2*x) := funext fun x => (df x).deriv
  have hq : HasDerivAt (fun y : ℝ => -2*y) (-2) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).const_mul (-2 : ℝ)
  have hs : deriv (fun x : ℝ => 3 * Real.exp (-x^2) * (-2*x)) 0 = -6 := by
    have h := ((df 0).mul hq).deriv
    change deriv (fun x : ℝ => 3 * Real.exp (-x^2) * (-2*x)) 0 = _ at h
    exact h.trans (by norm_num)
  refine ⟨by norm_num, ?_, ?_⟩
  · intro x
    have hx : Real.exp (-x^2) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg x))
    linarith
  · rw [heq, hs]
    norm_num
