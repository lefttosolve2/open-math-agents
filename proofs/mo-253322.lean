import OMAStatements.S_mo_253322
namespace D8Chern
open OMA.S_mo_253322
lemma vanishes_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (h : E → ℝ) (hd : Differentiable ℝ h) (hp : ∀ z, 0 < h z) :
    (∀ z v, chernForm h z v = 0) ↔ ∃ c : ℝ, ∀ z, h z = c := by
  constructor
  · intro hz
    have hdf (z : E) : fderiv ℝ h z = 0 := by
      ext v
      change fderiv ℝ h z v = 0
      have hr := congrArg Complex.re (hz z v)
      have he : fderiv ℝ h z v / (2 * h z) = 0 := by
        simpa only [chernForm,Complex.sub_re,Complex.ofReal_re,Complex.mul_re,
          Complex.I_re,Complex.I_im,Complex.zero_re,Complex.ofReal_im,mul_zero,mul_one,zero_mul,sub_zero] using hr
      exact (div_eq_zero_iff.mp he).resolve_right
        (ne_of_gt (mul_pos (by norm_num) (hp z)))
    exact ⟨h 0,fun z => is_const_of_fderiv_eq_zero hd hdf z 0⟩
  · rintro ⟨c,hc⟩
    have hh : h = fun _ => c := funext hc
    rw [hh]
    intro z v
    simp [chernForm]
noncomputable def metric (z : ℂ) : ℝ := Real.exp z.re
lemma metric_smooth : ContDiff ℝ 1 metric := by
  unfold metric
  exact Complex.reCLM.contDiff.exp
lemma metric_deriv : HasFDerivAt metric Complex.reCLM 0 := by
  have hr : HasFDerivAt (fun z : ℂ => z.re) Complex.reCLM (0 : ℂ) :=
    Complex.reCLM.hasFDerivAt
  have he := hr.exp
  change HasFDerivAt metric (Real.exp (0 : ℂ).re • Complex.reCLM) 0 at he
  simpa only [Complex.zero_re,Real.exp_zero,one_smul] using he
lemma metric_nonzero : chernForm metric 0 1 ≠ 0 := by
  norm_num [chernForm,metric,metric_deriv.fderiv]
lemma whole :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (h : E → ℝ),
      Differentiable ℝ h → (∀ z, 0 < h z) →
      ((∀ z v, chernForm h z v = 0) ↔ ∃ c : ℝ, ∀ z, h z = c)) ∧
    (∃ h : ℂ → ℝ, ContDiff ℝ 1 h ∧ (∀ z, 0 < h z) ∧
      ∃ z v, chernForm h z v ≠ 0) := by
  exact ⟨fun _ _ _ h hd hp => vanishes_iff h hd hp,
    ⟨metric,metric_smooth,fun z => Real.exp_pos z.re,0,1,metric_nonzero⟩⟩
end D8Chern

theorem OMA.solution : type_of% @OMA.S_mo_253322.main := D8Chern.whole
