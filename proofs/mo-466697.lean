import OMAStatements.S_mo_466697
import Mathlib

-- Problem: mo-466697
-- Upstream: https://mathoverflow.net/questions/466697
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory Set
open scoped RealInnerProductSpace


theorem OMA.solution : type_of% @OMA.S_mo_466697.main := by
  intro M E _ μ _ _ _ _ d T hT u₀ u v hv hu G hg energy θ θ' D hd hz hm hb
  let ν : Measure ℝ := volume.restrict (Ioc 0 T)
  have hvint : Integrable (fun t => ‖v t‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have he : (∫ t, ‖v t‖ ^ 2 ∂ν) = 0 := by
    have h := energy 0 ⟨le_rfl, hT.le⟩
    have hu0 : u 0 = u₀ := by simpa using hu 0 ⟨le_rfl, hT.le⟩
    rw [hu0] at h
    exact le_antisymm (le_of_add_le_add_right (by simpa only [zero_add] using h))
      (integral_nonneg (fun _ => sq_nonneg _))
  have hvzero : ∀ᵐ t ∂ν, v t = 0 := by
    have h := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg ‖v t‖) hvint).mp he
    filter_upwards [h] with t ht
    simpa using ht
  have huzero : ∀ t ∈ Icc 0 T, u t = u₀ := by
    intro t ht
    have hle : volume.restrict (Ioc 0 t) ≤ ν :=
      Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl
    have h : ∫ s in Ioc 0 t, v s = 0 := by
      exact (integral_congr_ae (ae_mono hle hvzero)).trans (integral_zero ℝ _)
    rw [hu t ht, h, add_zero]
  refine ⟨hvzero, huzero, ?_⟩
  let A : M → ℝ := fun x => -(1 / 2 : ℝ) * (∑ i, ‖G u₀ x i‖ ^ 2)
  have hA : Integrable A μ := hg.const_mul _
  let K : ℝ × M → ℝ := fun z => A z.2 * θ' z.1 z.2
  obtain ⟨C, hC⟩ := hb
  have htmem : ∀ᵐ t ∂ν, t ∈ Ioc 0 T := ae_restrict_mem measurableSet_Ioc
  have htm : ∀ᵐ z ∂ν.prod μ, z.1 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae htmem
  have hK : Integrable K (ν.prod μ) := by
    have hconst : Integrable (fun _ : ℝ => C) ν := integrable_const _
    refine (hconst.mul_prod hA.norm).mono' ?_ ?_
    · exact (hA.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).mul hm.aestronglyMeasurable
    · filter_upwards [htm] with z hzmem
      simpa [K, norm_mul, Real.norm_eq_abs, mul_comm] using
        mul_le_mul_of_nonneg_left (hC z.1 hzmem z.2) (norm_nonneg (A z.2))
  have hKint : (∫ z, K z ∂ν.prod μ) = 0 := by
    rw [integral_prod_symm K hK]
    have hslice (x : M) : (∫ t, θ' t x ∂ν) = 0 := by
      have hmeas : Measurable (fun t => θ' t x) :=
        hm.comp (measurable_id.prodMk measurable_const)
      have hint : Integrable (fun t => θ' t x) ν := by
        refine (integrable_const C : Integrable (fun _ : ℝ => C) ν).mono'
          hmeas.aestronglyMeasurable ?_
        filter_upwards [htmem] with t ht
        simpa [Real.norm_eq_abs] using hC t ht x
      have hfi : IntervalIntegrable (fun t => θ' t x) volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hint
      have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => θ t x) (f' := fun t => θ' t x)
        (a := 0) (b := T) (by simpa only [uIcc_of_le hT.le] using hd x) hfi
      rw [intervalIntegral.integral_of_le hT.le, (hz x).1, (hz x).2, sub_zero] at hft
      exact hft
    simp [K, integral_const_mul, hslice]
  let F : ℝ × M → ℝ := fun z => θ z.1 z.2 * ‖v z.1 z.2‖ ^ 2 -
      (1 / 2 : ℝ) * (∑ i, ‖G (u z.1) z.2 i‖ ^ 2) * θ' z.1 z.2 +
      ∑ i, ⟪v z.1 z.2, G (u z.1) z.2 i⟫ * D z.1 z.2 i
  have hFK : F =ᵐ[ν.prod μ] K := by
    have hvt : ∀ᵐ z ∂ν.prod μ, v z.1 = 0 :=
      Measure.quasiMeasurePreserving_fst.ae hvzero
    have hvx : ∀ᵐ z : ℝ × M ∂ν.prod μ, (0 : Lp E 2 μ) z.2 = 0 :=
      Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_zero E 2 μ)
    filter_upwards [htm, hvt, hvx] with z ht hvz hx
    have huz := huzero z.1 ⟨ht.1.le, ht.2⟩
    have hpoint : v z.1 z.2 = 0 := by
      rw [hvz]
      exact hx
    simp [F, K, A, huz, hpoint, neg_mul]
  have hF : Integrable F (ν.prod μ) := hK.congr hFK.symm
  refine ⟨hF, ?_⟩
  change (∫ t, ∫ x, F (t, x) ∂μ ∂ν) = 0
  rw [← integral_prod F hF, integral_congr_ae hFK, hKint]
