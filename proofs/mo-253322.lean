import OMAStatements.S_mo_253322

open OMA.S_mo_253322

private lemma part1 :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (h : E → ℝ),
      Differentiable ℝ h → (∀ z, 0 < h z) →
      ((∀ z v, chernForm h z v = 0) ↔ ∃ c : ℝ, ∀ z, h z = c) := by
  intro E _ _ h hd hpos
  constructor
  · intro hzero
    refine ⟨h 0, fun z => ?_⟩
    apply is_const_of_fderiv_eq_zero hd
    intro x
    ext v
    have hzv := hzero x v
    have hre := congrArg Complex.re hzv
    simp only [chernForm, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, zero_mul, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.zero_re] at hre
    have hden : 2 * h x ≠ 0 := by linarith [hpos x]
    exact (div_eq_zero_iff.mp hre).resolve_right hden
  · rintro ⟨c, hc⟩ z v
    have hfun : h = fun _ => c := funext hc
    simp [chernForm, hfun, fderiv_const]

theorem OMA.solution : type_of% @OMA.S_mo_253322.main := by
  refine ⟨part1, ?_⟩
  refine ⟨fun z : ℂ => 1 + Complex.reCLM z ^ 2, ?_, ?_, ?_⟩
  · fun_prop
  · intro z
    positivity
  · by_contra hno
    push_neg at hno
    have hdiff : Differentiable ℝ (fun z : ℂ => 1 + Complex.reCLM z ^ 2) := by fun_prop
    have hpos : ∀ z : ℂ, 0 < 1 + Complex.reCLM z ^ 2 := fun z => by positivity
    obtain ⟨c, hc⟩ := (part1 ℂ (fun z : ℂ => 1 + Complex.reCLM z ^ 2) hdiff hpos).mp hno
    have h0 := hc 0
    have h1 := hc 1
    norm_num at h0 h1
    linarith
