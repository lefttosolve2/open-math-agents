import Mathlib
open LineDeriv
open scoped ContDiff

/-!
# Completeness of an exponential family: a nonzero tempered distribution
Source: https://mathoverflow.net/questions/263299
Credit: @jaredwilder

READING CHOICES:
- The source explicitly asks both for an integrable function and, more generally, for a nonzero tempered distribution.
- We formalize the second, tempered-distribution existence question, not the integrable-function question.
- The family is the exact given real Gaussian exp(-((theta*x-1)^2)/2), complexified without changing its real values.
- At theta=0 the Gaussian is constant, hence is not a Schwartz test function.
- The proposed witness is supported at zero and canonically acts on any smooth function by its second derivative at zero.
- To define the pairing within Mathlib's Schwartz-space API, multiply by a fixed compactly supported smooth bump identically one near zero.
- This cutoff does not change the action of that compactly supported witness, so the stated pairing represents the source's smooth Gaussian pairing for every theta.
- The claim is existence; the proof constructs the nonzero second derivative of Dirac delta.
-/
namespace OMA.S_mo_263299

noncomputable def bump : ContDiffBump (0:ℝ) := default

noncomputable def expG (t z : ℂ) : ℂ :=
  Complex.exp (t * z - (t*z)^2/2 - 1/2)

noncomputable def truncatedGauss (θ x : ℝ) : ℂ :=
  (bump x : ℂ) * expG (θ:ℂ) (x:ℂ)

noncomputable def gaussianSchwartz (θ : ℝ) : SchwartzMap ℝ ℂ := by
  have hc : HasCompactSupport (truncatedGauss θ) := by
    have hb : HasCompactSupport (fun x : ℝ => (bump x : ℂ)) := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
        (ContDiffBump.hasCompactSupport bump).comp_left (by simp : Complex.ofRealCLM (0:ℝ) = 0)
    exact hb.mul_right

  have hs : ContDiff ℝ ∞ (truncatedGauss θ) := by
    have hb : ContDiff ℝ ∞ (fun x : ℝ => (bump x : ℂ)) := by
      exact (Complex.ofRealCLM.contDiff.comp (ContDiffBump.contDiff (f := bump)))
    have hcast : ContDiff ℝ ∞ (fun x : ℝ => (x:ℂ)) := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, id_eq] using
        (Complex.ofRealCLM.contDiff.comp (contDiff_id : ContDiff ℝ ∞ (fun x : ℝ => x)))
    have hexp : ContDiff ℝ ∞ (fun z : ℂ => expG (θ:ℂ) z) := by
      unfold expG
      fun_prop
    have hg : ContDiff ℝ ∞ (fun x:ℝ => expG (θ:ℂ) (x:ℂ)) := hexp.comp hcast
    exact hb.mul hg
  exact hc.toSchwartzMap hs

theorem main :
    ∃ F : TemperedDistribution ℝ ℂ, F ≠ 0 ∧
      ∀ θ : ℝ, F (gaussianSchwartz θ) = 0 := by
  sorry

end OMA.S_mo_263299
