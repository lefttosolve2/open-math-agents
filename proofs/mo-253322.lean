import OMAStatements.S_mo_253322
import Mathlib

namespace OMA.P253322

open OMA.S_mo_253322

private theorem criterion (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (h : E → ℝ) (hd : Differentiable ℝ h) (hp : ∀ z, 0 < h z) :
    (∀ z v, chernForm h z v = 0) ↔ ∃ c : ℝ, ∀ z, h z = c := by
  constructor
  · intro hz
    have hzero (z : E) : fderiv ℝ h z = 0 := by
      ext v
      have hre := congrArg Complex.re (hz z v)
      have hratio : fderiv ℝ h z v / (2 * h z) = 0 := by
        simpa only [chernForm, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.ofReal_im, Complex.I_im, zero_mul, mul_zero, sub_zero,
          Complex.zero_re] using hre
      exact (div_eq_zero_iff.mp hratio).resolve_right (mul_ne_zero (by norm_num) (hp z).ne')
    exact ⟨h 0, fun z => is_const_of_fderiv_eq_zero hd hzero z 0⟩
  · rintro ⟨c, hc⟩
    have heq : h = fun _ => c := funext hc
    intro z v
    rw [heq]
    simp [chernForm]

end OMA.P253322

open OMA.S_mo_253322 OMA.P253322 in
theorem OMA.solution : type_of% @OMA.S_mo_253322.main := by
  refine ⟨fun E _ _ h hd hp => criterion E h hd hp, ?_⟩
  let h (z : ℂ) := Real.exp z.re
  have hs : ContDiff ℝ 1 h := Real.contDiff_exp.comp Complex.reCLM.contDiff
  have hp (z : ℂ) : 0 < h z := Real.exp_pos _
  refine ⟨h, hs, hp, ?_⟩
  by_contra! hz
  obtain ⟨c, hc⟩ := (criterion ℂ h (hs.differentiable (by norm_num)) hp).mp hz
  have hdiff := (hc 0).trans (hc 1).symm
  have hbad : Real.exp 0 = Real.exp 1 := by simpa [h] using hdiff
  exact (by norm_num : (0 : ℝ) ≠ 1) (Real.exp_injective hbad)
