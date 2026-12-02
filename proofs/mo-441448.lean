import OMAStatements.S_mo_441448
import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology Metric Set

theorem OMA.solution : type_of% @OMA.S_mo_441448.main := by
  intro Ω _ P _ X Y hX hY C hC
  set μ := P.map X with hμ
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hX.aemeasurable
  set κ := condDistrib Y X P with hκ
  set f : ℝ → ENNReal := fun x => κ x C with hfdef
  have hf : Measurable f := Kernel.measurable_coe _ hC
  have hint : ∫⁻ x, f x ∂μ ≠ ⊤ := by
    apply ne_of_lt
    calc ∫⁻ x, f x ∂μ ≤ ∫⁻ _x, 1 ∂μ := lintegral_mono (fun x => prob_le_one)
      _ < ⊤ := by simp
  have hnum : ∀ B, MeasurableSet B →
      P ({ω | Y ω ∈ C} ∩ {ω | X ω ∈ B}) = ∫⁻ x in B, f x ∂μ := by
    intro B hB
    rw [hμ, setLIntegral_map hB hf hX, setLIntegral_preimage_condDistrib hX hY.aemeasurable hC hB,
      inter_comm]
    rfl
  have hden : ∀ B, MeasurableSet B → P {ω | X ω ∈ B} = μ B := fun B hB =>
    (Measure.map_apply hX hB).symm
  have h1 := (Besicovitch.vitaliFamily μ).ae_tendsto_lintegral_div hf.aemeasurable hint
  have h2 := VitaliFamily.ae_tendsto_measure_inter_div_of_measurableSet
    (Besicovitch.vitaliFamily μ) MeasurableSet.univ
  filter_upwards [h1, h2] with x hx hx2
  replace hx := hx.comp (Besicovitch.tendsto_filterAt μ x)
  replace hx2 := hx2.comp (Besicovitch.tendsto_filterAt μ x)
  have hpos : ∀ r > 0, 0 < μ (closedBall x r) := by
    intro r hr
    by_contra h0
    rw [not_lt] at h0
    have h0' : μ (closedBall x r) = 0 := le_antisymm h0 bot_le
    have hev : ∀ᶠ s in 𝓝[>] (0:ℝ), ((fun a => μ (univ ∩ a) / μ a) ∘ fun s => closedBall x s) s = 0 := by
      filter_upwards [Ioo_mem_nhdsGT hr] with s hs
      have : μ (closedBall x s) = 0 :=
        le_antisymm (h0' ▸ measure_mono (closedBall_subset_closedBall hs.2.le)) bot_le
      simp [this]
    have := tendsto_nhds_unique hx2 (tendsto_const_nhds.congr' (EventuallyEq.symm hev))
    simp at this
  have hpos' : ∀ ε > 0, 0 < μ (ball x ε) := fun ε hε =>
    lt_of_lt_of_le (hpos (ε / 2) (by linarith))
      (measure_mono (closedBall_subset_ball (by linarith)))
  have key : Tendsto (fun ε => (∫⁻ y in ball x ε, f y ∂μ) / μ (ball x ε)) (𝓝[>] 0)
      (𝓝 (f x)) := by
    rw [(closed_nhds_basis (f x)).tendsto_right_iff]
    rintro U ⟨hU, hUc⟩
    have hev := hx hU
    obtain ⟨δ, hδ, hδU⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have hε0 : 0 < ε := hε.1
    let r : ℕ → ℝ := fun n => ε - ε / ((n : ℝ) + 2)
    have hrlt : ∀ n, r n < ε := fun n => by
      have : 0 < ε / ((n : ℝ) + 2) := by positivity
      simp only [r]; linarith
    have hrpos : ∀ n, 0 < r n := fun n => by
      have : ε / ((n : ℝ) + 2) < ε := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      simp only [r]; linarith
    have hmono : Monotone (fun n => closedBall x (r n)) := by
      intro m n hmn
      apply closedBall_subset_closedBall
      simp only [r]
      have : ((m : ℝ) + 2) ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
      have : ε / ((n : ℝ) + 2) ≤ ε / ((m : ℝ) + 2) :=
        div_le_div_of_nonneg_left hε0.le (by positivity) this
      linarith
    have hU' : ⋃ n, closedBall x (r n) = ball x ε := by
      ext y
      simp only [mem_iUnion, mem_closedBall, mem_ball]
      constructor
      · rintro ⟨n, hn⟩; exact lt_of_le_of_lt hn (hrlt n)
      · intro hy
        obtain ⟨n, hn⟩ := exists_nat_gt (ε / (ε - dist y x))
        refine ⟨n, ?_⟩
        have hd : 0 < ε - dist y x := by linarith
        rw [div_lt_iff₀ hd] at hn
        have : ε / ((n : ℝ) + 2) ≤ ε - dist y x := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
        simp only [r]; linarith
    have tnum : Tendsto (fun n => ∫⁻ y in closedBall x (r n), f y ∂μ) atTop
        (𝓝 (∫⁻ y in ball x ε, f y ∂μ)) := by
      have := tendsto_measure_iUnion_atTop (μ := μ.withDensity f) hmono
      rw [hU', withDensity_apply _ measurableSet_ball] at this
      refine this.congr (fun n => ?_)
      simp only [Function.comp]
      rw [withDensity_apply _ measurableSet_closedBall]
    have tden : Tendsto (fun n => μ (closedBall x (r n))) atTop (𝓝 (μ (ball x ε))) := by
      have := tendsto_measure_iUnion_atTop (μ := μ) hmono
      rw [hU'] at this
      exact this
    have tdiv := ENNReal.Tendsto.div tnum (Or.inr (hpos' ε hε0).ne') tden
      (Or.inl (measure_ne_top _ _))
    apply hUc.mem_of_tendsto tdiv
    exact Eventually.of_forall fun n => hδU ⟨hrpos n, (hrlt n).trans hε.2⟩
  have hfx : f x ≠ ⊤ := measure_ne_top _ _
  refine ((ENNReal.tendsto_toReal hfx).comp key).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp only [Function.comp, measureReal_def]
  rw [ENNReal.toReal_div, hnum _ measurableSet_ball, hden _ measurableSet_ball]
