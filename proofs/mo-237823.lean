import OMAStatements.S_mo_237823
import Mathlib

/-!
The first claim is a direct computation. For the second, g w = f (star w) has real derivative
h ↦ star h * f'(star z) at z. If f'(star z) = 0 this map is complex linear (zero), so g and
hence F = f / g are complex differentiable. Conversely, if F is complex differentiable then so
is g = f / F near z, with derivative c; comparing the real derivatives at 1 and at I gives
c = f'(star z) and I * c = star I * f'(star z), whence f'(star z) = 0.
-/

open Complex in
theorem OMA.solution : type_of% @OMA.S_mo_237823.main := by
  intro f z hf hfs h1 h2 F
  refine ⟨?_, ?_⟩
  · show f z / f (star z) * (f (star z) / f (star (star z))) = 1
    rw [star_star, div_mul_div_comm, mul_comm (f z), div_self (mul_ne_zero h2 h1)]
  have hgR := (hfs.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp z
    (hasFDerivAt_id (𝕜 := ℝ) z).star
  constructor
  · intro hF
    have hFz : F z ≠ 0 := div_ne_zero h1 h2
    have heq : (fun w => f (star w)) =ᶠ[nhds z] fun w => f w / F w :=
      (hf.continuousAt.eventually_ne h1).mono fun w hw => (div_div_cancel₀ hw).symm
    have hgd : DifferentiableAt ℂ (fun w => f (star w)) z :=
      (hf.div hF hFz).congr_of_eventuallyEq heq
    have e := (hgd.hasDerivAt.hasFDerivAt.restrictScalars ℝ).unique hgR
    have e1 := congrArg (fun T => T 1) e
    have eI := congrArg (fun T => T I) e
    simp at e1 eI
    rw [e1] at eI
    show deriv f ((starRingEnd ℂ) z) = 0
    have hII : I * I = -1 := Complex.I_mul_I
    linear_combination (-I / 2) * eI + deriv f ((starRingEnd ℂ) z) * hII
  · intro ha
    have hg0 : HasFDerivAt (fun w => f (star w)) (0 : ℂ →L[ℂ] ℂ) z :=
      hasFDerivAt_of_restrictScalars ℝ hgR (ContinuousLinearMap.ext fun v => by simp [show deriv f ((starRingEnd ℂ) z) = 0 from ha])
    exact hf.div hg0.differentiableAt h2
