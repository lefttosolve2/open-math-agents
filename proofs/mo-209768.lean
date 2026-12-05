import OMAStatements.S_mo_209768
import Mathlib

private lemma affineDeriv (a b : ℝ) : deriv (fun t : ℝ => a * t + b) = fun _ => a := by
  funext x
  simpa only [id_eq, mul_one] using ((((hasDerivAt_id x).const_mul a).add_const b).deriv)

theorem OMA.solution : type_of% @OMA.S_mo_209768.main := by
  intro a b
  rw [affineDeriv]
  constructor
  · intro x
    simp
  · intro s
    have hn : Real.sqrt (1 + a ^ 2) ≠ 0 := by positivity
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact ⟨s / _, div_mul_cancel₀ s hn, fun y hy => (eq_div_iff hn).2 hy⟩
