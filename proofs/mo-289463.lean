import OMAStatements.S_mo_289463
open OMA.S_mo_289463
open MeasureTheory Filter Topology
namespace OMAAux_S_mo_289463
open MeasureTheory Filter Topology
theorem main_aux : ¬ (∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
    ∃ d : MetricSpace (Ω →ₘ[P] ℝ),
      (∀ (X : ℕ → (Ω →ₘ[P] ℝ)) (Y : Ω →ₘ[P] ℝ),
        Tendsto (fun n => d.dist (X n) Y) atTop (𝓝 0) ↔
          TendstoInMeasure P (fun n => (X n : Ω → ℝ)) atTop (Y : Ω → ℝ)) ∧
      (∀ (X : ℕ → (Ω →ₘ[P] ℝ)) (Y : Ω →ₘ[P] ℝ) (r : ℕ → ℝ),
        TendstoInMeasure P (fun n => (X n : Ω → ℝ)) atTop (Y : Ω → ℝ) →
        (∀ n, 0 < r n) → Tendsto r atTop (𝓝 0) →
        (RateDef1 d.dist X Y r ↔ RateDef2 P (fun n => (X n : Ω → ℝ)) (Y : Ω → ℝ) r))) := by
  intro h
  let P : Measure ℝ := volume.restrict (Set.Icc 0 1)
  have hP : IsProbabilityMeasure P := ⟨by simp [P]⟩
  obtain ⟨d, h1, h2⟩ := h ℝ inferInstance P hP
  let A : ℕ → Set ℝ := fun n => Set.Icc 0 (1/((n:ℝ)+1))
  have hAm : ∀ n, MeasurableSet (A n) := fun n => measurableSet_Icc
  have hmeas : ∀ n, AEStronglyMeasurable ((A n).indicator (fun _ => (1:ℝ))) P := fun n =>
    (stronglyMeasurable_const.indicator (hAm n)).aestronglyMeasurable
  let X : ℕ → (ℝ →ₘ[P] ℝ) := fun n => AEEqFun.mk _ (hmeas n)
  let Y : ℝ →ₘ[P] ℝ := AEEqFun.mk (fun _ => (0:ℝ)) aestronglyMeasurable_const
  have hPA : ∀ n, P (A n) = ENNReal.ofReal (1/((n:ℝ)+1)) := by
    intro n
    have hle : 1/((n:ℝ)+1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hsub : A n ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_right hle
    change (volume.restrict (Set.Icc (0:ℝ) 1)) (A n) = _
    rw [Measure.restrict_apply (hAm n), Set.inter_eq_left.2 hsub]
    simp [A]
  have hP0 : Tendsto (fun n => P (A n)) atTop (𝓝 0) := by
    simp only [hPA]
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hae : ∀ n, ∀ᵐ ω ∂P, (X n : ℝ → ℝ) ω - (Y : ℝ → ℝ) ω = (A n).indicator (fun _ => (1:ℝ)) ω := by
    intro n
    filter_upwards [AEEqFun.coeFn_mk _ (hmeas n),
      AEEqFun.coeFn_mk (fun _ : ℝ => (0:ℝ)) (μ := P) aestronglyMeasurable_const] with ω a b
    rw [show (X n : ℝ → ℝ) ω = _ from a, show (Y : ℝ → ℝ) ω = 0 from b, sub_zero]
  have hTM : TendstoInMeasure P (fun n => (X n : ℝ → ℝ)) atTop (Y : ℝ → ℝ) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hP0 (fun _ => zero_le) (fun n => ?_)
    refine measure_mono_ae ?_
    filter_upwards [hae n] with ω a
    intro hω
    change ε ≤ ‖(X n : ℝ → ℝ) ω - (Y : ℝ → ℝ) ω‖ at hω
    rw [a] at hω
    by_contra hn
    have hn' : ω ∉ A n := hn
    rw [Set.indicator_of_notMem hn', norm_zero] at hω
    linarith
  have hd0 := (h1 X Y).2 hTM
  have hpos : ∀ n, 0 < d.dist (X n) Y := by
    intro n
    refine lt_of_le_of_ne ?_ ?_
    · exact (letI := d; dist_nonneg (x := X n) (y := Y))
    · intro e
      have hXY : X n = Y := by
        letI := d
        exact eq_of_dist_eq_zero e.symm
      have h3 : ∀ᵐ ω ∂P, ω ∉ A n := by
        filter_upwards [hae n] with ω a hω
        rw [hXY, sub_self, Set.indicator_of_mem hω] at a
        exact zero_ne_one a
      have h4 : P (A n) = 0 := by
        rw [ae_iff] at h3
        simpa using h3
      rw [hPA, ENNReal.ofReal_eq_zero] at h4
      have : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
      linarith
  set r : ℕ → ℝ := fun n => (d.dist (X n) Y)^2 with hr
  have hrpos : ∀ n, 0 < r n := fun n => pow_pos (hpos n) 2
  have hr0 : Tendsto r atTop (𝓝 0) := by
    have := hd0.pow 2
    simpa [hr] using this
  have hD2 : RateDef2 P (fun n => (X n : ℝ → ℝ)) (Y : ℝ → ℝ) r := by
    intro ε hε
    have hev : ∀ᶠ n in atTop, P (A n) < ENNReal.ofReal ε :=
      hP0.eventually_lt_const (ENNReal.ofReal_pos.2 hε)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨(∑ n ∈ Finset.range N, (r n)⁻¹) + 1, ?_, fun n => ?_⟩
    · have : 0 ≤ ∑ n ∈ Finset.range N, (r n)⁻¹ :=
        Finset.sum_nonneg fun n _ => (inv_pos.2 (hrpos n)).le
      linarith
    set K := (∑ n ∈ Finset.range N, (r n)⁻¹) + 1 with hK
    have hK0 : 0 < K := by
      have : 0 ≤ ∑ n ∈ Finset.range N, (r n)⁻¹ :=
        Finset.sum_nonneg fun n _ => (inv_pos.2 (hrpos n)).le
      linarith
    by_cases hn : N ≤ n
    · refine lt_of_le_of_lt (measure_mono_ae ?_) (hN n hn)
      filter_upwards [hae n] with ω a
      intro hω
      change K < (r n)⁻¹ * |(X n : ℝ → ℝ) ω - (Y : ℝ → ℝ) ω| at hω
      rw [a] at hω
      by_contra hnA
      have hnA' : ω ∉ A n := hnA
      rw [Set.indicator_of_notMem hnA', abs_zero, mul_zero] at hω
      linarith
    · have hrK : (r n)⁻¹ < K := by
        have := Finset.single_le_sum (f := fun n => (r n)⁻¹) (fun m _ => (inv_pos.2 (hrpos m)).le)
          (Finset.mem_range.2 (not_le.1 hn))
        linarith
      have h0 : P {ω | K < (r n)⁻¹ * |(X n : ℝ → ℝ) ω - (Y : ℝ → ℝ) ω|} = 0 := by
        refine measure_eq_zero_iff_ae_notMem.2 ?_
        filter_upwards [hae n] with ω a
        intro hω
        change K < (r n)⁻¹ * |(X n : ℝ → ℝ) ω - (Y : ℝ → ℝ) ω| at hω
        rw [a] at hω
        have hle : |(A n).indicator (fun _ => (1:ℝ)) ω| ≤ 1 := by
          by_cases hm : ω ∈ A n
          · simp [Set.indicator_of_mem hm]
          · simp [Set.indicator_of_notMem hm]
        have := mul_le_mul_of_nonneg_left hle (inv_pos.2 (hrpos n)).le
        linarith
      rw [h0]
      exact ENNReal.ofReal_pos.2 hε
  obtain ⟨C, hC⟩ := (h2 X Y r hTM hrpos hr0).2 hD2
  have hsmall : ∀ᶠ n in atTop, d.dist (X n) Y < (max C 1)⁻¹ :=
    hd0.eventually_lt_const (inv_pos.2 (lt_of_lt_of_le one_pos (le_max_right _ _)))
  obtain ⟨n, hn1, hn2⟩ := (hC.and hsmall).exists
  have hdn := hpos n
  have e : (r n)⁻¹ * d.dist (X n) Y = (d.dist (X n) Y)⁻¹ := by
    simp only [hr]
    field_simp
  rw [e] at hn1
  have hm : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have h5 : max C 1 < (d.dist (X n) Y)⁻¹ := by
    have := (inv_lt_inv₀ (inv_pos.2 hm) hdn).2 hn2
    rwa [inv_inv] at this
  exact absurd (lt_of_lt_of_le h5 (hn1.trans (le_max_left _ _))) (lt_irrefl _)
end OMAAux_S_mo_289463

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289463.main) := by exact @OMAAux_S_mo_289463.main_aux
