import OMAStatements.S_mo_332926

namespace OMA.P_mo_332926

open OMA.S_mo_332926
open Filter MeasureTheory InformationTheory
open scoped ENNReal Topology

private lemma klDiv_finite_support {K : Type} [TopologicalSpace K]
    [TopologicalSpace.MetrizableSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ ρ : Measure K) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (S : Finset K) (hμ_supp : μ (↑S : Set K)ᶜ = 0)
    (hρ_pos : ∀ x ∈ S, 0 < ρ {x}) :
    klDiv μ ρ =
      (∑ x ∈ S, ENNReal.ofReal (klFun ((μ {x}).toReal / (ρ {x}).toReal)) * ρ {x}) +
        ρ (↑S : Set K)ᶜ := by
  classical
  have hμρ : μ ≪ ρ := by
    intro A hρA
    have hsub : A ⊆ (↑S : Set K)ᶜ := by
      intro x hxA hxS
      have hle : ρ {x} ≤ ρ A := measure_mono (Set.singleton_subset_iff.mpr hxA)
      rw [hρA] at hle
      exact not_lt_of_ge hle (hρ_pos x hxS)
    exact measure_mono_null hsub hμ_supp
  rw [klDiv_eq_lintegral_klFun_of_ac hμρ]
  have hS_meas : MeasurableSet (↑S : Set K) := S.measurableSet
  rw [← lintegral_add_compl _ hS_meas]
  congr 1
  · have hsum : (∫⁻ x in (↑S : Set K), ENNReal.ofReal (klFun (μ.rnDeriv ρ x).toReal) ∂ρ) =
        ∑ x ∈ S, ∫⁻ y in ({x} : Set K), ENNReal.ofReal (klFun (μ.rnDeriv ρ y).toReal) ∂ρ := by
      have hunion : (↑S : Set K) = ⋃ x ∈ S, ({x} : Set K) := by
        ext y; simp
      rw [hunion, lintegral_biUnion_finset (fun x _ y _ hxy => Set.disjoint_singleton.mpr hxy)
        (fun x _ => measurableSet_singleton x)]
    rw [hsum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hsing : ∀ (f : K → ℝ≥0∞), (∫⁻ y in ({x} : Set K), f y ∂ρ) = f x * ρ {x} := by
      intro f
      rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm]
    rw [hsing]
    have hrn_eq : μ.rnDeriv ρ x * ρ {x} = μ {x} := by
      have h1 := Measure.setLIntegral_rnDeriv hμρ ({x} : Set K)
      rwa [hsing] at h1
    have hρ_ne0 : ρ {x} ≠ 0 := (hρ_pos x hx).ne'
    have hρ_netop : ρ {x} ≠ ⊤ := measure_ne_top ρ _
    have hμ_netop : μ {x} ≠ ⊤ := measure_ne_top μ _
    have hrn_val : (μ.rnDeriv ρ x).toReal = (μ {x}).toReal / (ρ {x}).toReal := by
      have hmul : (μ.rnDeriv ρ x).toReal * (ρ {x}).toReal = (μ {x}).toReal := by
        rw [← ENNReal.toReal_mul, hrn_eq]
      have hρ_rpos : 0 < (ρ {x}).toReal := ENNReal.toReal_pos hρ_ne0 hρ_netop
      exact (eq_div_iff hρ_rpos.ne').mpr hmul
    rw [hrn_val]
  · have hzero : ∫⁻ y in (↑S : Set K)ᶜ, μ.rnDeriv ρ y ∂ρ = 0 := by
      rw [Measure.setLIntegral_rnDeriv hμρ (↑S : Set K)ᶜ, hμ_supp]
    have hae : ∀ᵐ y ∂(ρ.restrict (↑S : Set K)ᶜ), μ.rnDeriv ρ y = 0 :=
      (lintegral_eq_zero_iff (Measure.measurable_rnDeriv μ ρ)).mp hzero
    have hcongr : (∫⁻ y in (↑S : Set K)ᶜ, ENNReal.ofReal (klFun (μ.rnDeriv ρ y).toReal) ∂ρ) =
        ∫⁻ _ in (↑S : Set K)ᶜ, (1 : ℝ≥0∞) ∂ρ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with y hy
      rw [hy, ENNReal.toReal_zero, klFun_zero, ENNReal.ofReal_one]
    rw [hcongr, setLIntegral_const, one_mul]

theorem solution :
    ∀ {K : Type} [TopologicalSpace K] [TopologicalSpace.MetrizableSpace K] [CompactSpace K]
      [MeasurableSpace K] [BorelSpace K] (μ ν : ProbabilityMeasure K)
      (S : Finset K) (_ : (μ : Measure K) (↑S : Set K)ᶜ = 0)
      (_ : ∀ x ∈ S, IsOpen ({x} : Set K) ∧ 0 < ν {x})
      (νs : ℕ → ProbabilityMeasure K) (_ : Tendsto νs atTop (𝓝 ν)),
        Tendsto (fun n => klDiv (μ : Measure K) (νs n : Measure K))
          atTop (𝓝 (klDiv (μ : Measure K) (ν : Measure K))) := by
  classical
  intro K _ _ _ _ _ μ ν S hμ_supp hS νs hνs
  have hpoint_real : ∀ x ∈ S,
      Tendsto (fun n => ((νs n : Measure K) {x}).toReal) atTop (𝓝 (((ν : Measure K) {x}).toReal)) := by
    intro x hx
    have hopen : IsOpen ({x} : Set K) := (hS x hx).1
    have hclosed : IsClosed ({x} : Set K) := isClosed_singleton
    let f : BoundedContinuousFunction K ℝ :=
      { toFun := ({x} : Set K).indicator (fun _ => (1 : ℝ))
        continuous_toFun := by
          rw [continuous_iff_isClosed]
          intro A hA
          by_cases h1 : (1 : ℝ) ∈ A <;> by_cases h0 : (0 : ℝ) ∈ A
          · have : ({x} : Set K).indicator (fun _ => (1 : ℝ)) ⁻¹' A = Set.univ := by
              ext y; by_cases hy : y = x <;> simp [hy, h1, h0]
            rw [this]; exact isClosed_univ
          · have : ({x} : Set K).indicator (fun _ => (1 : ℝ)) ⁻¹' A = {x} := by
              ext y; by_cases hy : y = x <;> simp [hy, h1, h0]
            rw [this]; exact hclosed
          · have : ({x} : Set K).indicator (fun _ => (1 : ℝ)) ⁻¹' A = ({x} : Set K)ᶜ := by
              ext y; by_cases hy : y = x <;> simp [hy, h1, h0]
            rw [this]; exact hopen.isClosed_compl
          · have : ({x} : Set K).indicator (fun _ => (1 : ℝ)) ⁻¹' A = ∅ := by
              ext y; by_cases hy : y = x <;> simp [hy, h1, h0]
            rw [this]; exact isClosed_empty
        map_bounded' := ⟨2, fun y z => by
          rw [Real.dist_eq]
          by_cases hy : y = x <;> by_cases hz : z = x <;> simp [hy, hz]⟩ }
    have hint := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hνs) f
    have heval : ∀ (ρ : ProbabilityMeasure K),
        (∫ y, f y ∂(ρ : Measure K)) = ((ρ : Measure K) {x}).toReal := by
      intro ρ
      change (∫ y, ({x} : Set K).indicator (fun _ => (1 : ℝ)) y ∂(ρ : Measure K)) = _
      rw [integral_indicator (measurableSet_singleton x), setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def]
    simpa [heval] using hint
  have hpoint_enn : ∀ x ∈ S,
      Tendsto (fun n => (νs n : Measure K) {x}) atTop (𝓝 ((ν : Measure K) {x})) := by
    intro x hx
    have h1 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hpoint_real x hx)
    refine h1.congr' (Eventually.of_forall fun n => ?_) |> fun h => by
      simpa [ENNReal.ofReal_toReal (measure_ne_top (ν : Measure K) _)] using h
    exact ENNReal.ofReal_toReal (measure_ne_top (νs n : Measure K) _)
  have hpos_ev : ∀ᶠ n in atTop, ∀ x ∈ S, 0 < (νs n : Measure K) {x} := by
    have hfin : ∀ x ∈ S, ∀ᶠ n in atTop, 0 < (νs n : Measure K) {x} := by
      intro x hx
      have hpos : (0 : ℝ≥0∞) < (ν : Measure K) {x} := by
        have h := (hS x hx).2
        simpa [ProbabilityMeasure.coeFn_def] using ENNReal.coe_lt_coe.mpr h
      exact (hpoint_enn x hx).eventually (lt_mem_nhds hpos)
    exact Filter.eventually_all_finset S |>.mpr hfin
  have hν_pos : ∀ x ∈ S, 0 < (ν : Measure K) {x} := fun x hx => by
    have h := (hS x hx).2
    simpa [ProbabilityMeasure.coeFn_def] using ENNReal.coe_lt_coe.mpr h
  have hcompl_eq : ∀ (ρ : Measure K) [IsProbabilityMeasure ρ],
      ρ (↑S : Set K)ᶜ = 1 - ∑ x ∈ S, ρ {x} := by
    intro ρ _
    have hsum_S : ρ (↑S : Set K) = ∑ x ∈ S, ρ {x} := by
      have hunion : (↑S : Set K) = ⋃ x ∈ S, ({x} : Set K) := by ext y; simp
      rw [hunion, measure_biUnion_finset (fun x _ y _ hxy => Set.disjoint_singleton.mpr hxy)
        (fun x _ => measurableSet_singleton x)]
    rw [measure_compl S.measurableSet (measure_ne_top ρ _), measure_univ, hsum_S]
  have hterm_tend : ∀ x ∈ S,
      Tendsto (fun n => ENNReal.ofReal (klFun (((μ : Measure K) {x}).toReal /
          ((νs n : Measure K) {x}).toReal)) * (νs n : Measure K) {x})
        atTop
        (𝓝 (ENNReal.ofReal (klFun (((μ : Measure K) {x}).toReal /
          ((ν : Measure K) {x}).toReal)) * (ν : Measure K) {x})) := by
    intro x hx
    have hνx_pos : 0 < ((ν : Measure K) {x}).toReal :=
      ENNReal.toReal_pos (hν_pos x hx).ne' (measure_ne_top _ _)
    have hdiv : Tendsto (fun n => ((μ : Measure K) {x}).toReal / ((νs n : Measure K) {x}).toReal)
        atTop (𝓝 (((μ : Measure K) {x}).toReal / ((ν : Measure K) {x}).toReal)) :=
      tendsto_const_nhds.div (hpoint_real x hx) hνx_pos.ne'
    have hkl : Tendsto (fun n => ENNReal.ofReal (klFun (((μ : Measure K) {x}).toReal /
          ((νs n : Measure K) {x}).toReal)))
        atTop (𝓝 (ENNReal.ofReal (klFun (((μ : Measure K) {x}).toReal /
          ((ν : Measure K) {x}).toReal)))) :=
      (ENNReal.continuous_ofReal.comp continuous_klFun).continuousAt.tendsto.comp hdiv
    exact ENNReal.Tendsto.mul hkl (Or.inr (measure_ne_top _ _)) (hpoint_enn x hx)
      (Or.inr ENNReal.ofReal_ne_top)
  have hsum_tend : Tendsto
      (fun n => ∑ x ∈ S, ENNReal.ofReal (klFun (((μ : Measure K) {x}).toReal /
          ((νs n : Measure K) {x}).toReal)) * (νs n : Measure K) {x})
      atTop
      (𝓝 (∑ x ∈ S, ENNReal.ofReal (klFun (((μ : Measure K) {x}).toReal /
          ((ν : Measure K) {x}).toReal)) * (ν : Measure K) {x})) :=
    tendsto_finsetSum S hterm_tend
  have hcompl_tend : Tendsto (fun n => (νs n : Measure K) (↑S : Set K)ᶜ)
      atTop (𝓝 ((ν : Measure K) (↑S : Set K)ᶜ)) := by
    have hS_tend : Tendsto (fun n => ∑ x ∈ S, (νs n : Measure K) {x})
        atTop (𝓝 (∑ x ∈ S, (ν : Measure K) {x})) :=
      tendsto_finsetSum S hpoint_enn
    have hsub := ENNReal.Tendsto.sub tendsto_const_nhds hS_tend (Or.inl ENNReal.one_ne_top)
    simpa [hcompl_eq] using hsub
  have htot := hsum_tend.add hcompl_tend
  rw [klDiv_finite_support (μ : Measure K) (ν : Measure K) S hμ_supp hν_pos]
  refine htot.congr' ?_
  filter_upwards [hpos_ev] with n hn
  exact (klDiv_finite_support (μ : Measure K) (νs n : Measure K) S hμ_supp hn).symm

end OMA.P_mo_332926

theorem OMA.solution : type_of% @OMA.S_mo_332926.main := OMA.P_mo_332926.solution
