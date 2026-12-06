import OMAStatements.S_mo_209768
import Mathlib

/-!
Proof of mo-209768:
For an affine initial function `t ↦ a * t + b`, its derivative is identically `a` and its
second derivative is identically `0`, so the curvature vanishes identically and the arc-length
parameter `x ↦ ∫ t in 0..x, √(1 + a^2) = x * √(1 + a^2)` is bijective onto `ℝ`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_209768.main := by
  intro a b
  have hderiv : deriv (fun u : ℝ => a * u + b) = fun _ => a := by
    funext t
    have hd : HasDerivAt (fun u : ℝ => a * u + b) (a * 1) t :=
      ((hasDerivAt_id t).const_mul a).add_const b
    simpa using hd.deriv
  refine ⟨?_, ?_⟩
  · intro x
    rw [hderiv, deriv_const]
    simp
  · intro s
    simp_rw [hderiv]
    set c : ℝ := Real.sqrt (1 + a ^ 2)
    have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
    refine ⟨s / c, ?_, ?_⟩
    · simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      exact div_mul_cancel₀ s hc.ne'
    · intro y hy
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hy
      exact (eq_div_iff hc.ne').mpr hy
