import OMAStatements.S_mo_484400
import Mathlib
open OMA.S_mo_484400 Real
theorem OMA.solution : type_of% @OMA.S_mo_484400.main := by
  intro a ha _ K hK
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (Real.pi / ((1/K) ^ (1/a))))
  have hn1 : (1:ℝ) < n := (le_max_left _ _).trans_lt hn
  have hp : (0:ℝ) < n := by linarith
  have H (x : ℝ) := (hasDerivAt_id x).const_mul (n : ℝ)
  let u := fun x : ℝ => cos (n*x) / (n:ℝ)^2
  have du : deriv u = fun x => -sin (n*x) * n / (n:ℝ)^2 := by
    funext x
    simpa [u] using ((H x).cos.div_const ((n:ℝ)^2)).deriv
  have dd : lap u = fun x => -cos (n*x) := by
    unfold lap
    rw [du]
    funext x
    convert (((H x).sin.neg.mul_const n).div_const ((n:ℝ)^2)).deriv using 1 <;> simp [field] <;> ring
  have per : Function.Periodic (fun x : ℝ => cos (n*x)) (2*Real.pi) := by
    intro x
    change cos (n*(x+2*Real.pi)) = _
    rw [mul_add]
    simpa using (cos_periodic.nat_mul n) (n*x)
  have hlog (x : ℝ) : 0 < 1 + -cos (n*x)/4 := by
    linarith [cos_le_one (n*x)]
  refine ⟨u, fun x => log (1 + -cos (n*x)/4), ?_, ?_, ?_, ?_, ?_, Real.pi/n, div_pos pi_pos hp, ?_, ?_⟩
  · dsimp [u]; fun_prop
  · exact ContDiff.log (by fun_prop) (fun x => (hlog x).ne')
  · intro x; exact congrArg (fun v : ℝ => v / (n:ℝ)^2) (per x)
  · intro x; exact congrArg (fun v : ℝ => log (1 + -v/4)) (per x)
  · intro x
    rw [dd]
    dsimp [u]
    refine ⟨?_, by simpa using abs_cos_le_one (n*x), ?_⟩
    · rw [abs_div, abs_of_nonneg (sq_nonneg (n:ℝ)), div_le_one (sq_pos_of_pos hp)]
      nlinarith [abs_cos_le_one (n*x)]
    · exact (exp_log (hlog x)).symm
  · exact div_le_self pi_pos.le hn1.le
  · have he : (n:ℝ)*(Real.pi/n) = Real.pi := by field_simp
    norm_num [dd, he]
    have hh : Real.pi / n < (1/K) ^ (1/a) := by
      rw [div_lt_iff₀ hp, mul_comm]
      exact (div_lt_iff₀ (rpow_pos_of_pos (by positivity) _)).mp ((le_max_right _ _).trans_lt hn)
    have hb := rpow_lt_rpow (div_pos pi_pos hp).le hh ha
    rw [← rpow_mul (by positivity), one_div_mul_cancel ha.ne', rpow_one] at hb
    linarith [mul_lt_mul_of_pos_left hb hK, mul_one_div_cancel hK.ne']
