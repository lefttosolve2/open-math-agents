import OMAStatements.S_mo_364296

open MeasureTheory Filter
open scoped FourierTransform SchwartzMap Topology ContDiff

namespace D7Fourier364296

lemma fourier_memLp_two {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    MemLp (𝓕 f) 2 := by
  have hl1 : MemLp f 1 := memLp_one_iff_integrable.mpr h1
  let F : Lp (α := ℝ) ℂ 2 := 𝓕 (h2.toLp)
  have hcont : Continuous (𝓕 f) := by
    rw [← Real.fourierTransform_toLp hl1]
    exact (Real.Lp.fourierTransform hl1.toLp).continuous
  have heq : (F : ℝ → ℂ) =ᵐ[volume] 𝓕 f := by
    apply ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp F).locallyIntegrable (by norm_num)) hcont.locallyIntegrable
    intro g hg hgc
    have hgc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
    have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
    let φ : 𝓢(ℝ, ℂ) := hgc'.toSchwartzMap hg'
    have he := congrArg (fun T : 𝓢'(ℝ, ℂ) => T φ)
      (Lp.fourier_toTemperedDistribution_eq h2.toLp)
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at he
    calc
      (∫ x, g x • (F : ℝ → ℂ) x) = ∫ x, φ x • (F : ℝ → ℂ) x := by simp [φ]
      _ = ∫ x, (𝓕 φ) x • (h2.toLp : ℝ → ℂ) x := he.symm
      _ = ∫ x, (𝓕 φ) x • f x := by
        apply integral_congr_ae
        filter_upwards [h2.coeFn_toLp] with x hx
        rw [hx]
      _ = ∫ x, φ x • (𝓕 f) x := by
        simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
          (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner φ.integrable h1
      _ = ∫ x, g x • (𝓕 f) x := by simp [φ]
    all_goals rfl
  exact (memLp_congr_ae heq).mp (Lp.memLp F)

lemma weight_memLp : MemLp (fun x : ℝ => (1 + |x|)⁻¹) 2 := by
  have hm : AEStronglyMeasurable (fun x : ℝ => (1 + |x|)⁻¹) volume := by fun_prop
  apply (memLp_two_iff_integrable_sq hm).2
  apply integrable_inv_one_add_sq.mono' (by fun_prop)
  filter_upwards with x
  have hp : 0 < 1 + |x| := by positivity
  have hq : 0 < 1 + x^2 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hsq : x^2 = |x|^2 := (sq_abs x).symm
  calc
    ((1+|x|)⁻¹)^2 = ((1+|x|)^2)⁻¹ := by rw [inv_pow]
    _ ≤ (1+x^2)⁻¹ := by
      apply inv_anti₀ hq
      nlinarith [abs_nonneg x]

lemma weighted_L1 {g : ℝ → ℂ} (h0 : MemLp g 2)
    (h1 : MemLp (fun x : ℝ => (x : ℂ) * g x) 2) : Integrable g := by
  have hx : MemLp (fun x : ℝ => |x| * ‖g x‖) 2 := by
    convert! h1.norm using 1
    ext x
    simp [norm_mul]
  have hs : MemLp (fun x : ℝ => (1+|x|) * ‖g x‖) 2 := by
    convert! h0.norm.add hx using 1
    ext x
    simp only [Pi.add_apply]
    ring
  have hh : MemLp (fun x : ℝ => (1+|x|)⁻¹ * ((1+|x|)*‖g x‖)) 1 :=
    hs.mul' weight_memLp
  have hi := memLp_one_iff_integrable.mp hh
  have he : (fun x : ℝ => (1+|x|)⁻¹ * ((1+|x|)*‖g x‖)) = fun x => ‖g x‖ := by
    funext x
    have hp : (1:ℝ)+|x| ≠ 0 := by positivity
    field_simp
  rw [he] at hi
  exact (integrable_norm_iff h0.aestronglyMeasurable).mp hi

lemma whole {f : ℝ → ℂ} (hf : HasCompactSupport f) (hc : ContDiff ℝ 1 f) :
    Integrable (deriv f) ∧ Integrable (𝓕 f) := by
  have hi : Integrable f := hc.continuous.integrable_of_hasCompactSupport hf
  have hd : Integrable (deriv f) := hc.continuous_deriv_one.integrable_of_hasCompactSupport hf.deriv
  refine ⟨hd, ?_⟩
  apply weighted_L1 (fourier_memLp_two hi (hc.continuous.memLp_of_hasCompactSupport hf))
  have h2 : MemLp (𝓕 (deriv f)) 2 := fourier_memLp_two hd
    (hc.continuous_deriv_one.memLp_of_hasCompactSupport hf.deriv)
  rw [Real.fourier_deriv hi (hc.differentiable (by norm_num)) hd] at h2
  have he : (fun x : ℝ => (x : ℂ) * (𝓕 f) x) =
      fun x : ℝ => (2 * Real.pi * Complex.I : ℂ)⁻¹ * ((2*Real.pi*Complex.I*x) • (𝓕 f) x) := by
    funext x
    have hp : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    simp only [smul_eq_mul]
    field_simp
  rw [he]
  exact h2.const_mul _

end D7Fourier364296

theorem OMA.solution : type_of% @OMA.S_mo_364296.main := by
  intro f _ hf hc _
  exact D7Fourier364296.whole hf hc
