import OMAStatements.S_mo_466697
import Mathlib
-- Credit: @pankajarm

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace OMA.X177w2a

theorem vzero {M E : Type*} [MeasurableSpace M] (μ : Measure M)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : ℝ) (u₀ : Lp E 2 μ) (u v : ℝ → Lp E 2 μ)
    (hv : MemLp v 2 (volume.restrict (Ioc 0 T)))
    (h0 : u 0 = u₀)
    (G : Lp E 2 μ → M → Fin d → E)
    (energy : (∫ s in Ioc 0 T, ‖v s‖ ^ 2) + (∫ x, ∑ i, ‖G (u 0) x i‖ ^ 2 ∂μ) ≤
        ∫ x, ∑ i, ‖G u₀ x i‖ ^ 2 ∂μ) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), v t = 0 := by
  rw [h0] at energy
  have hle : (∫ s in Ioc 0 T, ‖v s‖ ^ 2) ≤ 0 := by linarith
  have hint : Integrable (fun s => ‖v s‖ ^ 2) (volume.restrict (Ioc 0 T)) := by
    have := hv.integrable_norm_pow (p := 2) (by norm_num)
    simpa using this
  have h0' : (∫ s in Ioc 0 T, ‖v s‖ ^ 2) = 0 :=
    le_antisymm hle (integral_nonneg fun _ => by positivity)
  rw [integral_eq_zero_iff_of_nonneg (fun _ => by positivity) hint] at h0'
  filter_upwards [h0'] with t ht
  simpa using ht

theorem solve {M E : Type*} [MeasurableSpace M] (μ : Measure M) [SigmaFinite μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (d : ℕ) (T : ℝ) (hT : 0 < T)
    (u₀ : Lp E 2 μ) (u v : ℝ → Lp E 2 μ)
    (hv : MemLp v 2 (volume.restrict (Ioc 0 T)))
    (hu : ∀ t ∈ Icc 0 T, u t = u₀ + ∫ s in Ioc 0 t, v s)
    (G : Lp E 2 μ → M → Fin d → E)
    (hg : Integrable (fun x => ∑ i, ‖G u₀ x i‖ ^ 2) μ)
    (energy : ∀ t ∈ Icc 0 T,
      (∫ s in Ioc 0 T, ‖v s‖ ^ 2) + (∫ x, ∑ i, ‖G (u t) x i‖ ^ 2 ∂μ) ≤
        ∫ x, ∑ i, ‖G u₀ x i‖ ^ 2 ∂μ)
    (θ θ' : ℝ → M → ℝ) (D : ℝ → M → Fin d → ℝ)
    (hd : ∀ x, ∀ t ∈ Icc 0 T, HasDerivAt (fun s => θ s x) (θ' t x) t)
    (hz : ∀ x, θ 0 x = 0 ∧ θ T x = 0)
    (hm : Measurable (Function.uncurry θ'))
    (hb : ∃ C : ℝ, ∀ t ∈ Ioc 0 T, ∀ x, |θ' t x| ≤ C) :
    (∀ᵐ t ∂volume.restrict (Ioc 0 T), v t = 0) ∧
    (∀ t ∈ Icc 0 T, u t = u₀) ∧
    let F := fun t x => θ t x * ‖v t x‖ ^ 2 -
      (1 / 2 : ℝ) * (∑ i, ‖G (u t) x i‖ ^ 2) * θ' t x +
      ∑ i, ⟪v t x, G (u t) x i⟫ * D t x i
    Integrable (Function.uncurry F) ((volume.restrict (Ioc 0 T)).prod μ) ∧
    (∫ t in Ioc 0 T, ∫ x, F t x ∂μ) = 0 := by
  have h0 : u 0 = u₀ := by
    rw [hu 0 ⟨le_rfl, hT.le⟩]; simp
  have hvz := vzero μ T u₀ u v hv h0 G (energy 0 ⟨le_rfl, hT.le⟩)
  have hut : ∀ t ∈ Icc 0 T, u t = u₀ := by
    intro t ht
    rw [hu t ht]
    have : ∀ᵐ s ∂volume.restrict (Ioc 0 t), v s = 0 :=
      ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hvz
    rw [integral_eq_zero_of_ae this, add_zero]
  refine ⟨hvz, hut, ?_⟩
  intro F
  obtain ⟨C, hC⟩ := hb
  set S : M → ℝ := fun x => ∑ i, ‖G u₀ x i‖ ^ 2 with hS
  let F' : ℝ → M → ℝ := fun t x => -((1 / 2 : ℝ) * S x * θ' t x)
  have hz0 : ∀ᵐ x ∂μ, ((0 : Lp E 2 μ) : M → E) x = 0 := Lp.coeFn_zero E 2 μ
  have hae1 : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x ∂μ, F t x = F' t x := by
    filter_upwards [hvz, ae_restrict_mem measurableSet_Ioc] with t ht htm
    filter_upwards [hz0] with x hx
    simp only [F, F', S, ht, hx, hut t (Ioc_subset_Icc_self htm)]
    simp
  have hae2 : Function.uncurry F =ᵐ[(volume.restrict (Ioc 0 T)).prod μ] Function.uncurry F' := by
    have A := (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioc 0 T)) (ν := μ)).ae
      (hvz.and (ae_restrict_mem measurableSet_Ioc))
    have B := (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Ioc 0 T)) (ν := μ)).ae hz0
    filter_upwards [A, B] with p hp hq
    obtain ⟨ht, htm⟩ := hp
    simp only [Function.uncurry, F, F', S, ht, hq, hut p.1 (Ioc_subset_Icc_self htm)]
    simp
  have hF'int : Integrable (Function.uncurry F') ((volume.restrict (Ioc 0 T)).prod μ) := by
    have hdom : Integrable (fun p : ℝ × M => (1 : ℝ) * ((1 / 2 : ℝ) * |C| * S p.2))
        ((volume.restrict (Ioc 0 T)).prod μ) :=
      (integrable_const (1 : ℝ)).mul_prod (hg.const_mul _)
    refine hdom.mono' ?_ ?_
    · have h1 : AEStronglyMeasurable (fun p : ℝ × M => S p.2)
          ((volume.restrict (Ioc 0 T)).prod μ) :=
        hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      exact ((h1.const_mul (1 / 2 : ℝ)).mul hm.aestronglyMeasurable).neg
    · have A := (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioc 0 T)) (ν := μ)).ae
        (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [A] with p hp
      have hS0 : 0 ≤ S p.2 := Finset.sum_nonneg fun _ _ => by positivity
      have hc := hC p.1 hp p.2
      simp only [Function.uncurry, F', norm_neg, Real.norm_eq_abs, one_mul, abs_mul,
        abs_of_nonneg hS0]
      have : |θ' p.1 p.2| ≤ |C| := hc.trans (le_abs_self C)
      have h12 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [h12]
      have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 1 / 2 * S p.2)
      linarith
  refine ⟨hF'int.congr hae2.symm, ?_⟩
  rw [integral_congr_ae (hae1.mono fun t ht => integral_congr_ae ht)]
  rw [integral_integral_swap hF'int]
  have : ∀ x, ∫ t in Ioc 0 T, F' t x = 0 := by
    intro x
    simp only [F']
    rw [integral_neg, integral_const_mul]
    have hmx : Measurable fun t => θ' t x := hm.comp (measurable_id.prodMk measurable_const)
    have hii : IntervalIntegrable (fun t => θ' t x) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      refine Measure.integrableOn_of_bounded (M := C) ?_ hmx.aestronglyMeasurable ?_
      · simp
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [Real.norm_eq_abs]; exact hC t ht x
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => θ s x) (f' := fun t => θ' t x) (a := 0) (b := T)
      (fun t ht => hd x t (by rwa [uIcc_of_le hT.le] at ht)) hii
    rw [intervalIntegral.integral_of_le hT.le] at this
    rw [this, (hz x).1, (hz x).2]; simp
  simp [this]

end OMA.X177w2a

theorem OMA.solution : type_of% @OMA.S_mo_466697.main := by
  intro M E _ μ _ _ _ _ d T hT u₀ u v hv hu G hg energy θ θ' D hd hz hm hb
  exact OMA.X177w2a.solve μ d T hT u₀ u v hv hu G hg energy θ θ' D hd hz hm hb
