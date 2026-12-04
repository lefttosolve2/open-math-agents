import OMAStatements.S_mo_364549
import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology
open OMA.S_mo_364549

namespace OMA.S_mo_364549_Proof

private noncomputable def mixPDF (p μ t : ℝ) : ℝ :=
  (1 - p) * gaussianPDFReal μ 1 t + p * gaussianPDFReal (μ + 1) 1 t

private lemma mixPDF_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (μ t : ℝ) :
    0 < mixPDF p μ t := by
  have h1 : 0 < gaussianPDFReal μ 1 t := gaussianPDFReal_pos μ 1 t one_ne_zero
  have h2 : 0 < gaussianPDFReal (μ + 1) 1 t := gaussianPDFReal_pos (μ + 1) 1 t one_ne_zero
  unfold mixPDF
  nlinarith

private lemma measurable_mixPDF (p μ : ℝ) : Measurable (mixPDF p μ) := by
  unfold mixPDF
  exact (measurable_const.mul (measurable_gaussianPDFReal μ 1)).add
    (measurable_const.mul (measurable_gaussianPDFReal (μ + 1) 1))

private lemma sumLaw_eq_withDensity (θ : Set.Ioo (0 : ℝ) 1 × ℝ) :
    sumLaw θ = volume.withDensity (fun t => ENNReal.ofReal (mixPDF θ.1.1 θ.2 t)) := by
  rcases θ with ⟨⟨p, hp0, hp1⟩, μ⟩
  have h1p : 0 ≤ 1 - p := by linarith
  have hp : 0 ≤ p := le_of_lt hp0
  have : SFinite (bernoulliReal p) := by
    unfold bernoulliReal
    infer_instance
  have hadd : Measurable (fun xy : ℝ × ℝ => xy.1 + xy.2) := measurable_fst.add measurable_snd
  ext s hs
  rw [sumLaw, Measure.map_apply hadd hs]
  rw [Measure.prod_apply (hadd hs)]
  simp only [bernoulliReal, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
  have hpre0 : Prod.mk (0 : ℝ) ⁻¹' ((fun xy : ℝ × ℝ => xy.1 + xy.2) ⁻¹' s) = s := by
    ext y; simp
  have hpre1 : Prod.mk (1 : ℝ) ⁻¹' ((fun xy : ℝ × ℝ => xy.1 + xy.2) ⁻¹' s) = (1 + ·) ⁻¹' s := by
    ext y; simp
  rw [hpre0, hpre1]
  have hshift : gaussianReal μ 1 ((1 + ·) ⁻¹' s) = gaussianReal (μ + 1) 1 s := by
    have hadd1 : Measurable (fun x : ℝ => 1 + x) := measurable_const.add measurable_id
    rw [← Measure.map_apply hadd1 hs, gaussianReal_map_const_add]
  rw [hshift, gaussianReal_apply μ one_ne_zero s, gaussianReal_apply (μ + 1) one_ne_zero s]
  rw [withDensity_apply _ hs]
  simp only [smul_eq_mul]
  rw [← lintegral_const_mul _ (measurable_gaussianPDF μ 1),
      ← lintegral_const_mul _ (measurable_gaussianPDF (μ + 1) 1)]
  have hf1 : Measurable (fun a : ℝ => ENNReal.ofReal (1 - p) * gaussianPDF μ 1 a) :=
    measurable_const.mul (measurable_gaussianPDF μ 1)
  rw [← lintegral_add_left hf1]
  refine setLIntegral_congr_fun hs (fun t _ => ?_)
  simp only [gaussianPDF, mixPDF]
  rw [← ENNReal.ofReal_mul h1p, ← ENNReal.ofReal_mul hp,
    ← ENNReal.ofReal_add (mul_nonneg h1p (gaussianPDFReal_nonneg μ 1 t))
      (mul_nonneg hp (gaussianPDFReal_nonneg (μ + 1) 1 t))]

private lemma log_mixPDF_half_sub (μ t : ℝ) :
    Real.log (mixPDF (1 / 2) μ t) - Real.log (mixPDF (1 / 2) 0 t) =
      μ * t - μ ^ 2 / 2 + Real.log (1 + Real.exp (t - μ - 1 / 2)) -
        Real.log (1 + Real.exp (t - 1 / 2)) := by
  have hform : ∀ m : ℝ,
      mixPDF (1 / 2) m t =
        (1 / 2 * (Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (-(t - m) ^ 2 / 2) *
          (1 + Real.exp (t - m - 1 / 2)) := by
    intro m
    unfold mixPDF gaussianPDFReal
    simp only [NNReal.coe_one, mul_one, one_div]
    have hexp : Real.exp (-(t - (m + 1)) ^ 2 / 2) =
        Real.exp (-(t - m) ^ 2 / 2) * Real.exp (t - m - 1 / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  have hlog : ∀ m : ℝ,
      Real.log (mixPDF (1 / 2) m t) =
        Real.log (1 / 2 * (Real.sqrt (2 * Real.pi))⁻¹) + (-(t - m) ^ 2 / 2) +
          Real.log (1 + Real.exp (t - m - 1 / 2)) := by
    intro m
    rw [hform m]
    have hc : 0 < 1 / 2 * (Real.sqrt (2 * Real.pi))⁻¹ :=
      mul_pos (by norm_num) (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)))
    have he1 : 0 < Real.exp (-(t - m) ^ 2 / 2) := Real.exp_pos _
    have he2 : 0 < 1 + Real.exp (t - m - 1 / 2) := add_pos zero_lt_one (Real.exp_pos _)
    rw [Real.log_mul (mul_pos hc he1).ne' he2.ne', Real.log_mul hc.ne' he1.ne', Real.log_exp]
  rw [hlog μ, hlog 0]
  ring

private lemma eq_zero_of_continuous_of_ae_eq_zero {f : ℝ → ℝ} (hf : Continuous f)
    (hae : ∀ᵐ t ∂volume, f t = 0) : ∀ t : ℝ, f t = 0 := by
  intro t₀
  by_contra hne
  have hopen : IsOpen {t : ℝ | f t ≠ 0} := isOpen_ne_fun hf continuous_const
  have hmem : t₀ ∈ {t : ℝ | f t ≠ 0} := hne
  have hpos : 0 < volume {t : ℝ | f t ≠ 0} := hopen.measure_pos volume ⟨t₀, hmem⟩
  have hzero : volume {t : ℝ | f t ≠ 0} = 0 := by
    simpa [ae_iff] using hae
  exact hpos.ne' hzero

private lemma log_one_add_exp_linear_indep {n : ℕ} (β : Fin n → ℝ) (B C : ℝ)
    (h0 : ∀ t : ℝ, B * t + C + ∑ i : Fin n, β i * Real.log (1 + Real.exp (-(i : ℝ) - 1 / 2) * Real.exp t) = 0) :
    ∀ i : Fin n, β i = 0 := by
  -- Step 1: As t -> -∞, the sum tends to 0, hence B * t + C -> 0, forcing B = 0 and C = 0
  have hsum_tendsto : Tendsto
      (fun t : ℝ => ∑ i : Fin n, β i * Real.log (1 + Real.exp (-(i : ℝ) - 1 / 2) * Real.exp t))
      atBot (𝓝 0) := by
    have h0sum : (0 : ℝ) = ∑ _i : Fin n, (0 : ℝ) := by simp
    rw [h0sum]
    apply tendsto_finsetSum
    intro i _
    have hexp : Tendsto (fun t : ℝ => Real.exp (-(i : ℝ) - 1 / 2) * Real.exp t) atBot (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := Real.exp (-(i : ℝ) - 1 / 2))).mul Real.tendsto_exp_atBot
    have h1 : Tendsto (fun t : ℝ => 1 + Real.exp (-(i : ℝ) - 1 / 2) * Real.exp t) atBot (𝓝 1) := by
      simpa using tendsto_const_nhds.add hexp
    have hlog : Tendsto (fun t : ℝ => Real.log (1 + Real.exp (-(i : ℝ) - 1 / 2) * Real.exp t))
        atBot (𝓝 0) := by
      rw [← Real.log_one]
      exact (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    simpa using (tendsto_const_nhds (x := β i)).mul hlog
  have hlin_tendsto : Tendsto (fun t : ℝ => B * t + C) atBot (𝓝 0) := by
    have heq : (fun t : ℝ => B * t + C) =
        fun t : ℝ => -(∑ i : Fin n, β i * Real.log (1 + Real.exp (-(i : ℝ) - 1 / 2) * Real.exp t)) := by
      funext t; linarith [h0 t]
    rw [heq]
    simpa using hsum_tendsto.neg
  have hB : B = 0 := by
    have hshift : Tendsto (fun t : ℝ => B * (t - 1) + C) atBot (𝓝 0) :=
      hlin_tendsto.comp (tendsto_id.atBot_add tendsto_const_nhds)
    have hdiff : Tendsto (fun t : ℝ => (B * t + C) - (B * (t - 1) + C)) atBot (𝓝 0) := by
      simpa using hlin_tendsto.sub hshift
    have hconst : (fun t : ℝ => (B * t + C) - (B * (t - 1) + C)) = fun _ => B := by
      funext t; ring
    rw [hconst] at hdiff
    exact tendsto_nhds_unique tendsto_const_nhds hdiff
  have hC : C = 0 := by
    have hconst : (fun t : ℝ => B * t + C) = fun _ => C := by
      funext t; simp [hB]
    rw [hconst] at hlin_tendsto
    exact tendsto_nhds_unique tendsto_const_nhds hlin_tendsto
  -- Step 2: Change variables u = exp t for u > 0
  let lam : Fin n → ℝ := fun i => Real.exp (-(i : ℝ) - 1 / 2)
  have hlam_pos : ∀ i, 0 < lam i := fun i => Real.exp_pos _
  have hlam_inj : Function.Injective lam := by
    intro i j hij
    have h1 : -(i : ℝ) - 1 / 2 = -(j : ℝ) - 1 / 2 := Real.exp_injective hij
    have h2 : (i : ℝ) = (j : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective h2)
  have hu0 : ∀ u : ℝ, 0 < u → ∑ i : Fin n, β i * Real.log (1 + lam i * u) = 0 := by
    intro u hu
    have ht := h0 (Real.log u)
    rw [hB, hC, zero_mul, add_zero, zero_add, Real.exp_log hu] at ht
    exact ht
  -- Step 3: Differentiate in u > 0 to get a rational function identity
  have hrat : ∀ u : ℝ, 0 < u → ∑ i : Fin n, β i * lam i / (1 + lam i * u) = 0 := by
    intro u hu
    have hderiv : HasDerivAt (fun x : ℝ => ∑ i : Fin n, β i * Real.log (1 + lam i * x))
        (∑ i : Fin n, β i * lam i / (1 + lam i * u)) u := by
      apply HasDerivAt.fun_sum
      intro i _
      have hpos : 0 < 1 + lam i * u := by nlinarith [hlam_pos i]
      have hinner : HasDerivAt (fun x : ℝ => 1 + lam i * x) (lam i) u := by
        simpa using ((hasDerivAt_id u).const_mul (lam i)).const_add 1
      have hlogd : HasDerivAt (fun x : ℝ => Real.log (1 + lam i * x)) (lam i / (1 + lam i * u)) u :=
        hinner.log hpos.ne'
      have hmuld : HasDerivAt (fun x : ℝ => β i * Real.log (1 + lam i * x))
          (β i * (lam i / (1 + lam i * u))) u :=
        hlogd.const_mul (β i)
      rwa [mul_div_assoc'] at hmuld
    have hev : (fun x : ℝ => ∑ i : Fin n, β i * Real.log (1 + lam i * x)) =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hu] with x hx
      exact hu0 x hx
    have hderiv0 : HasDerivAt (fun x : ℝ => ∑ i : Fin n, β i * Real.log (1 + lam i * x)) 0 u :=
      (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
    exact hderiv.unique hderiv0
  -- Step 4: Clear denominators to get a polynomial vanishing on (0, ∞)
  let P : Polynomial ℝ :=
    ∑ i : Fin n, Polynomial.C (β i * lam i) *
      ∏ j ∈ Finset.univ.erase i, (1 + Polynomial.C (lam j) * Polynomial.X)
  have hP_eval : ∀ x : ℝ, P.eval x =
      ∑ i : Fin n, (β i * lam i) * ∏ j ∈ Finset.univ.erase i, (1 + lam j * x) := by
    intro x
    simp [P, Polynomial.eval_finsetSum, Polynomial.eval_prod]
  have hP_pos : ∀ u : ℝ, 0 < u → P.eval u = 0 := by
    intro u hu
    have hmul : P.eval u = (∏ j : Fin n, (1 + lam j * u)) *
        ∑ i : Fin n, β i * lam i / (1 + lam i * u) := by
      rw [hP_eval u, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hpos_i : 1 + lam i * u ≠ 0 := by
        have : 0 < 1 + lam i * u := by nlinarith [hlam_pos i]
        exact this.ne'
      rw [← Finset.mul_prod_erase Finset.univ (fun j => 1 + lam j * u) (Finset.mem_univ i)]
      calc β i * lam i * ∏ x ∈ Finset.univ.erase i, (1 + lam x * u)
          = ((1 + lam i * u) * (β i * lam i / (1 + lam i * u))) *
              ∏ x ∈ Finset.univ.erase i, (1 + lam x * u) := by
              rw [mul_div_cancel₀ _ hpos_i]
        _ = (1 + lam i * u) * (∏ x ∈ Finset.univ.erase i, (1 + lam x * u)) *
              (β i * lam i / (1 + lam i * u)) := by ring
    rw [hmul, hrat u hu, mul_zero]
  have hP_zero : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hinf : (Set.Ioi (0 : ℝ)).Infinite := Set.Ioi_infinite 0
    exact hinf.mono (fun u hu => hP_pos u hu)
  -- Step 5: Evaluate P at -1 / lam i₀ to force β i₀ = 0
  intro i₀
  have heval0 : P.eval (-(lam i₀)⁻¹) = 0 := by
    rw [hP_zero, Polynomial.eval_zero]
  rw [hP_eval] at heval0
  have hsingle : (∑ i : Fin n, (β i * lam i) *
      ∏ j ∈ Finset.univ.erase i, (1 + lam j * -(lam i₀)⁻¹)) =
      (β i₀ * lam i₀) * ∏ j ∈ Finset.univ.erase i₀, (1 + lam j * -(lam i₀)⁻¹) := by
    apply Finset.sum_eq_single i₀
    · intro i _ hi
      have hmem : i₀ ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ i₀⟩
      have hfac0 : 1 + lam i₀ * -(lam i₀)⁻¹ = 0 := by
        have hne := (hlam_pos i₀).ne'
        field_simp [hne]
        ring
      rw [Finset.prod_eq_zero hmem hfac0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  rw [hsingle] at heval0
  have hprod_ne : ∏ j ∈ Finset.univ.erase i₀, (1 + lam j * -(lam i₀)⁻¹) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hji : j ≠ i₀ := (Finset.mem_erase.mp hj).1
    have hne : lam j ≠ lam i₀ := fun h => hji (hlam_inj h)
    have hpos0 := (hlam_pos i₀).ne'
    intro hzero
    apply hne
    have h1 : lam j * (lam i₀)⁻¹ = 1 := by linarith
    have h2 : lam j / lam i₀ = 1 := by rwa [div_eq_mul_inv]
    exact (div_eq_one_iff_eq hpos0).mp h2
  have hbl : β i₀ * lam i₀ = 0 := (mul_eq_zero.mp heval0).resolve_right hprod_ne
  exact (mul_eq_zero.mp hbl).resolve_right (hlam_pos i₀).ne'

end OMA.S_mo_364549_Proof

open OMA.S_mo_364549_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_364549.main := by
  rintro ⟨k, ν, h, T, η, A, hh_meas, hT_meas, hh_nonneg, hlaw⟩
  let p₀ : Set.Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let θ : ℝ → Set.Ioo (0 : ℝ) 1 × ℝ := fun μ => (p₀, μ)
  -- Step 1: For every μ, log(mixPDF (1/2) μ t) - log(mixPDF (1/2) 0 t) equals
  -- ∑ r, (η (θ μ) r - η (θ 0) r) * T r t - (A (θ μ) - A (θ 0)) for a.e. t
  have hae_log : ∀ μ : ℝ, ∀ᵐ t ∂volume,
      Real.log (mixPDF (1 / 2) μ t) - Real.log (mixPDF (1 / 2) 0 t) =
        (∑ r : Fin k, (η (θ μ) r - η (θ 0) r) * T r t) - (A (θ μ) - A (θ 0)) := by
    intro μ
    let ratio : ℝ → ℝ := fun t =>
      Real.exp ((∑ r : Fin k, (η (θ μ) r - η (θ 0) r) * T r t) - (A (θ μ) - A (θ 0)))
    have hratio_meas : Measurable ratio := by
      apply Real.measurable_exp.comp
      exact (Finset.measurable_sum Finset.univ fun r _ =>
        measurable_const.mul (hT_meas r)).sub measurable_const
    have hg0_meas : Measurable (fun t : ℝ =>
        ENNReal.ofReal (h t * Real.exp ((∑ r : Fin k, η (θ 0) r * T r t) - A (θ 0)))) := by
      apply ENNReal.measurable_ofReal.comp
      exact hh_meas.mul (Real.measurable_exp.comp
        ((Finset.measurable_sum Finset.univ fun r _ =>
          measurable_const.mul (hT_meas r)).sub measurable_const))
    have hmul_eq : (fun t : ℝ =>
        ENNReal.ofReal (h t * Real.exp ((∑ r : Fin k, η (θ μ) r * T r t) - A (θ μ)))) =
        (fun t : ℝ =>
          ENNReal.ofReal (h t * Real.exp ((∑ r : Fin k, η (θ 0) r * T r t) - A (θ 0))) *
            ENNReal.ofReal (ratio t)) := by
      funext t
      rw [← ENNReal.ofReal_mul (mul_nonneg (hh_nonneg t) (Real.exp_pos _).le)]
      congr 1
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      have hsum : (∑ r : Fin k, η (θ 0) r * T r t) +
          (∑ r : Fin k, (η (θ μ) r - η (θ 0) r) * T r t) =
          ∑ r : Fin k, η (θ μ) r * T r t := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro r _; ring
      linarith
    have hratio_enn : Measurable (fun t : ℝ => ENNReal.ofReal (ratio t)) :=
      ENNReal.measurable_ofReal.comp hratio_meas
    have hmix0_enn : Measurable (fun t : ℝ => ENNReal.ofReal (mixPDF (1 / 2) 0 t)) :=
      ENNReal.measurable_ofReal.comp (measurable_mixPDF (1 / 2) 0)
    have hwd : sumLaw (θ μ) =
        (sumLaw (θ 0)).withDensity (fun t => ENNReal.ofReal (ratio t)) := by
      rw [hlaw (θ μ), hmul_eq]
      change ν.withDensity
          ((fun t => ENNReal.ofReal (h t * Real.exp ((∑ r : Fin k, η (θ 0) r * T r t) - A (θ 0)))) *
            (fun t => ENNReal.ofReal (ratio t))) = _
      rw [withDensity_mul ν hg0_meas hratio_enn, ← hlaw (θ 0)]
    rw [sumLaw_eq_withDensity (θ μ), sumLaw_eq_withDensity (θ 0)] at hwd
    dsimp only [θ, p₀] at hwd
    rw [← withDensity_mul volume hmix0_enn hratio_enn] at hwd
    have hae_enn : (fun t => ENNReal.ofReal (mixPDF (1 / 2) μ t)) =ᵐ[volume]
        (fun t => ENNReal.ofReal (mixPDF (1 / 2) 0 t) * ENNReal.ofReal (ratio t)) := by
      refine (withDensity_eq_iff_of_sigmaFinite ?_ ?_).mp hwd
      · exact (ENNReal.measurable_ofReal.comp (measurable_mixPDF (1 / 2) μ)).aemeasurable
      · exact (hmix0_enn.mul hratio_enn).aemeasurable
    filter_upwards [hae_enn] with t ht
    have hm1 : 0 < mixPDF (1 / 2) μ t := mixPDF_pos (by norm_num) (by norm_num) μ t
    have hm0 : 0 < mixPDF (1 / 2) 0 t := mixPDF_pos (by norm_num) (by norm_num) 0 t
    have hr : 0 < ratio t := Real.exp_pos _
    rw [← ENNReal.ofReal_mul hm0.le] at ht
    have hreal : mixPDF (1 / 2) μ t = mixPDF (1 / 2) 0 t * ratio t :=
      (ENNReal.ofReal_eq_ofReal_iff hm1.le (mul_pos hm0 hr).le).mp ht
    have hlog := congr_arg Real.log hreal
    rw [Real.log_mul hm0.ne' hr.ne', Real.log_exp] at hlog
    linarith
  -- Step 2: Linear dependence of k + 2 parameter vectors in ℝ^(k + 1)
  let v : Fin (k + 2) → (Fin (k + 1) → ℝ) := fun j =>
    Fin.cases (A (θ ((j : ℝ) + 1)) - A (θ 0))
      (fun r => η (θ ((j : ℝ) + 1)) r - η (θ 0) r)
  have hnot_indep : ¬ LinearIndependent ℝ v := by
    intro hind
    have hcard := hind.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_pi, Fintype.card_fin] at hcard
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot_indep
  obtain ⟨α, hα_sum, j₀, hj₀⟩ := hnot_indep
  have hα_A : ∑ j : Fin (k + 2), α j * (A (θ ((j : ℝ) + 1)) - A (θ 0)) = 0 := by
    have := congr_fun hα_sum 0
    simpa [v, Finset.sum_apply, smul_eq_mul] using this
  have hα_η : ∀ r : Fin k,
      ∑ j : Fin (k + 2), α j * (η (θ ((j : ℝ) + 1)) r - η (θ 0) r) = 0 := by
    intro r
    have := congr_fun hα_sum r.succ
    simpa [v, Finset.sum_apply, smul_eq_mul] using this
  -- Step 3: Combine the k + 2 a.e. equations to eliminate T and A
  have hae_all : ∀ᵐ t ∂volume, ∀ j : Fin (k + 2),
      Real.log (mixPDF (1 / 2) ((j : ℝ) + 1) t) - Real.log (mixPDF (1 / 2) 0 t) =
        (∑ r : Fin k, (η (θ ((j : ℝ) + 1)) r - η (θ 0) r) * T r t) -
          (A (θ ((j : ℝ) + 1)) - A (θ 0)) :=
    ae_all_iff.mpr (fun j => hae_log ((j : ℝ) + 1))
  have hae_comb : ∀ᵐ t ∂volume,
      ∑ j : Fin (k + 2),
        α j * (Real.log (mixPDF (1 / 2) ((j : ℝ) + 1) t) - Real.log (mixPDF (1 / 2) 0 t)) = 0 := by
    filter_upwards [hae_all] with t ht
    calc ∑ j : Fin (k + 2),
          α j * (Real.log (mixPDF (1 / 2) ((j : ℝ) + 1) t) - Real.log (mixPDF (1 / 2) 0 t))
        = ∑ j : Fin (k + 2),
            (∑ r : Fin k, α j * (η (θ ((j : ℝ) + 1)) r - η (θ 0) r) * T r t) -
          ∑ j : Fin (k + 2), α j * (A (θ ((j : ℝ) + 1)) - A (θ 0)) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          rw [ht j, mul_sub, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro r _; ring
      _ = (∑ r : Fin k, (∑ j : Fin (k + 2), α j * (η (θ ((j : ℝ) + 1)) r - η (θ 0) r)) * T r t) -
          ∑ j : Fin (k + 2), α j * (A (θ ((j : ℝ) + 1)) - A (θ 0)) := by
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.sum_mul]
      _ = 0 := by
          simp [hα_η, hα_A]
  -- Step 4: Expand and upgrade a.e. equality to everywhere equality by continuity
  let B : ℝ := ∑ j : Fin (k + 2), α j * ((j : ℝ) + 1)
  let C : ℝ := -(∑ j : Fin (k + 2), α j * ((j : ℝ) + 1) ^ 2 / 2)
  let β : Fin (k + 3) → ℝ := Fin.cases (-(∑ j : Fin (k + 2), α j)) α
  have hrewrite : ∀ t : ℝ,
      ∑ j : Fin (k + 2),
        α j * (Real.log (mixPDF (1 / 2) ((j : ℝ) + 1) t) - Real.log (mixPDF (1 / 2) 0 t)) =
      B * t + C + ∑ i : Fin (k + 3),
        β i * Real.log (1 + Real.exp (-(i : ℝ) - 1 / 2) * Real.exp t) := by
    intro t
    have hsplit : ∑ i : Fin (k + 3),
        β i * Real.log (1 + Real.exp (-(i : ℝ) - 1 / 2) * Real.exp t) =
        (-(∑ j : Fin (k + 2), α j)) * Real.log (1 + Real.exp (t - 1 / 2)) +
        ∑ j : Fin (k + 2), α j * Real.log (1 + Real.exp (t - ((j : ℝ) + 1) - 1 / 2)) := by
      rw [Fin.sum_univ_succ]
      congr 1
      · simp only [β, Fin.cases_zero, Fin.val_zero, Nat.cast_zero, neg_zero, zero_sub]
        congr 2
        rw [← Real.exp_add]
        congr 1; ring
      · apply Finset.sum_congr rfl
        intro j _
        simp only [β, Fin.cases_succ, Fin.val_succ, Nat.cast_add, Nat.cast_one]
        congr 2
        rw [← Real.exp_add]
        congr 1; ring
    rw [hsplit]
    have hlhs : ∑ j : Fin (k + 2),
        α j * (Real.log (mixPDF (1 / 2) ((j : ℝ) + 1) t) - Real.log (mixPDF (1 / 2) 0 t)) =
        (∑ j : Fin (k + 2), α j * ((j : ℝ) + 1)) * t -
        (∑ j : Fin (k + 2), α j * ((j : ℝ) + 1) ^ 2 / 2) +
        (∑ j : Fin (k + 2), α j * Real.log (1 + Real.exp (t - ((j : ℝ) + 1) - 1 / 2))) -
        (∑ j : Fin (k + 2), α j) * Real.log (1 + Real.exp (t - 1 / 2)) := by
      simp_rw [log_mixPDF_half_sub]
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [hlhs]
    dsimp only [B, C]
    ring
  have hcont : Continuous (fun t : ℝ =>
      B * t + C + ∑ i : Fin (k + 3),
        β i * Real.log (1 + Real.exp (-(i : ℝ) - 1 / 2) * Real.exp t)) := by
    refine ((continuous_const.mul continuous_id).add continuous_const).add ?_
    apply continuous_finsetSum
    intro i _
    apply continuous_const.mul
    apply Continuous.log
    · exact continuous_const.add (continuous_const.mul Real.continuous_exp)
    · intro t; exact (add_pos zero_lt_one (mul_pos (Real.exp_pos _) (Real.exp_pos _))).ne'
  have hall_t : ∀ t : ℝ,
      B * t + C + ∑ i : Fin (k + 3),
        β i * Real.log (1 + Real.exp (-(i : ℝ) - 1 / 2) * Real.exp t) = 0 := by
    apply eq_zero_of_continuous_of_ae_eq_zero hcont
    filter_upwards [hae_comb] with t ht
    rwa [← hrewrite t]
  have hβ0 := log_one_add_exp_linear_indep β B C hall_t j₀.succ
  simp only [β, Fin.cases_succ] at hβ0
  exact hj₀ hβ0
