import OMAStatements.S_mo_392803
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

open MeasureTheory
open scoped ContDiff

private lemma parts {φ F : ℝ → ℝ} (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hf : Differentiable ℝ F) (hd : Continuous (deriv F)) :
    (∫ x, deriv φ x * F x) = -∫ x, φ x * deriv F x := by
  have hh : ContDiff ℝ ∞ (deriv φ) := h.deriv'
  have hpart := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := φ) (v := F) (u' := deriv φ) (v' := deriv F)
    (fun x _ => (h.differentiable (by simp) x).hasDerivAt) (fun x _ => (hf x).hasDerivAt)
    ((h.continuous.mul hd).integrable_of_hasCompactSupport hc.mul_right)
    ((hh.continuous.mul hf.continuous).integrable_of_hasCompactSupport hc.deriv.mul_right)
    ((h.continuous.mul hf.continuous).integrable_of_hasCompactSupport hc.mul_right)
  rw [hpart, neg_neg]

theorem OMA.solution : type_of% @OMA.S_mo_392803.main := by
  intro t p q A B hq ha ha' hb hb' hb'' h
  let R := fun x => -deriv A x + deriv (deriv B) x
  have hr : Continuous R := ha'.neg.add hb''
  suffices q =ᵐ[volume] R from fun x => congrFun ((Continuous.ae_eq_iff_eq volume hq hr).mp this) x
  apply ae_eq_of_integral_contDiff_smul_eq hq.locallyIntegrable hr.locallyIntegrable
  intro φ hs hc
  obtain ⟨hl,hd⟩ := h φ hs hc
  have he := hl.unique hd
  have hs' : ContDiff ℝ ∞ (deriv φ) := hs.deriv'
  rw [parts hs hc ha ha', parts hs' hc.deriv hb hb'.continuous,
    parts hs hc hb' hb'', neg_neg] at he
  simp only [smul_eq_mul, R, mul_add, mul_neg]
  have hi : Integrable (fun x => φ x * deriv A x) :=
    (hs.continuous.mul ha').integrable_of_hasCompactSupport hc.mul_right
  have hj : Integrable (fun x => φ x * deriv (deriv B) x) :=
    (hs.continuous.mul hb'').integrable_of_hasCompactSupport hc.mul_right
  have hk : Integrable (fun x => -(φ x * deriv A x)) := hi.neg
  rw [integral_add hk hj, integral_neg]
  exact he
