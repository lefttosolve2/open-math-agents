import OMAStatements.S_mo_466697

open OMA.S_mo_466697
open MeasureTheory Set
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_466697.main := by
  intro M E _ μ _ _ _ _ d T hT u₀ u v hv hu G hg energy θ θ' D hd hz hm hb
  let ν : Measure ℝ := volume.restrict (Ioc 0 T)
  have hmem : ∀ᵐ t ∂ν, t ∈ Ioc 0 T := ae_restrict_mem measurableSet_Ioc
  have hu₀ : u 0 = u₀ := by
    simpa using hu 0 ⟨le_rfl, hT.le⟩
  have hn : ∀ t : ℝ, 0 ≤ ‖v t‖ ^ 2 := fun _ => sq_nonneg _
  have hi : Integrable (fun t => ‖v t‖ ^ 2) ν :=
    hv.integrable_norm_pow (p := 2) (by decide)
  have hzero : (∫ t, ‖v t‖ ^ 2 ∂ν) = 0 := by
    have h := energy 0 ⟨le_rfl, hT.le⟩
    rw [hu₀] at h
    change (∫ t, ‖v t‖ ^ 2 ∂ν) + _ ≤ _ at h
    exact le_antisymm (by linarith) (integral_nonneg hn)
  have hv₀ : ∀ᵐ t ∂ν, v t = 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi).mp hzero] with t ht
    change ‖v t‖ ^ 2 = 0 at ht
    simpa using ht
  have hs : ∀ t ∈ Icc 0 T, u t = u₀ := by
    intro t ht
    have hsub : Ioc 0 t ⊆ Ioc 0 T := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
    have hae : v =ᵐ[volume.restrict (Ioc 0 t)] (0 : ℝ → Lp E 2 μ) :=
      hv₀.filter_mono (ae_mono (Measure.restrict_mono_set volume hsub))
    rw [hu t ht, integral_congr_ae hae]
    simp
  refine ⟨hv₀, hs, ?_⟩
  let A : M → ℝ := fun x => ∑ i, ‖G u₀ x i‖ ^ 2
  let K : ℝ → M → ℝ := fun t x => -((1 / 2 : ℝ) * A x) * θ' t x
  obtain ⟨C, hC⟩ := hb
  have hX : ∀ᵐ x ∂μ, (0 : Lp E 2 μ) x = 0 := Lp.coeFn_zero E 2 μ
  have hfst : Measure.QuasiMeasurePreserving Prod.fst (ν.prod μ) ν :=
    Measure.quasiMeasurePreserving_fst
  have hsnd : Measure.QuasiMeasurePreserving Prod.snd (ν.prod μ) μ :=
    Measure.quasiMeasurePreserving_snd
  have hprod : ∀ᵐ z ∂ν.prod μ, v z.1 z.2 = 0 ∧ u z.1 = u₀ := by
    filter_upwards [hfst.ae hv₀,
      hfst.ae hmem,
      hsnd.ae hX] with z hvz htz hxz
    exact ⟨by rw [hvz]; exact hxz, hs z.1 ⟨htz.1.le, htz.2⟩⟩
  dsimp only
  have heq : Function.uncurry (fun t x => θ t x * ‖v t x‖ ^ 2 -
      (1 / 2 : ℝ) * (∑ i, ‖G (u t) x i‖ ^ 2) * θ' t x +
      ∑ i, ⟪v t x, G (u t) x i⟫ * D t x i) =ᵐ[ν.prod μ] Function.uncurry K := by
    filter_upwards [hprod] with z hz
    rcases hz with ⟨hvz, huz⟩
    simp [Function.uncurry, K, A, hvz, huz]
  have hgA : Integrable A μ := hg
  have hA : AEStronglyMeasurable (fun z : ℝ × M => A z.2) (ν.prod μ) :=
    (hgA.comp_snd ν).aestronglyMeasurable
  have hK : Integrable (Function.uncurry K) (ν.prod μ) := by
    apply ((hgA.comp_snd ν).norm.const_mul (|C| * |(1 / 2 : ℝ)|)).mono'
    · exact (hA.const_mul (1 / 2 : ℝ)).neg.mul hm.aestronglyMeasurable
    · filter_upwards [hfst.ae hmem] with z hz
      change ‖-((1 / 2 : ℝ) * A z.2) * θ' z.1 z.2‖ ≤ |C| * |(1 / 2 : ℝ)| * ‖A z.2‖
      rw [norm_mul, norm_neg, norm_mul]
      calc
        _ ≤ (‖(1 / 2 : ℝ)‖ * ‖A z.2‖) * |C| :=
          mul_le_mul_of_nonneg_left ((hC z.1 hz z.2).trans (le_abs_self _)) (by positivity)
        _ = _ := by rw [Real.norm_eq_abs]; ring
  refine ⟨hK.congr heq.symm, ?_⟩
  calc
    _ = ∫ t, ∫ x, K t x ∂μ ∂ν :=
      integral_congr_ae ((Measure.ae_ae_eq_of_ae_eq_uncurry heq).mono fun _ ht => integral_congr_ae ht)
    _ = ∫ x, ∫ t, K t x ∂ν ∂μ := integral_integral_swap hK
    _ = 0 := by
      have hθ : ∀ x, (∫ t, θ' t x ∂ν) = 0 := by
        intro x
        have hmeas : Measurable (fun t => θ' t x) :=
          hm.comp (measurable_id.prodMk measurable_const)
        have hInt : Integrable (fun t => θ' t x) ν := by
          apply (integrable_const C).mono' hmeas.aestronglyMeasurable
          filter_upwards [hmem] with t ht using hC t ht x
        have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hInt
        have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (by simpa only [uIcc_of_le hT.le] using hd x) hint
        rw [intervalIntegral.integral_of_le hT.le, (hz x).1, (hz x).2, sub_self] at hFTC
        exact hFTC
      simp only [K, integral_const_mul, hθ, mul_zero, integral_zero]
