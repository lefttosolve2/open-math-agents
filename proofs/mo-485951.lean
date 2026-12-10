import OMAStatements.S_mo_485951
import Mathlib

open MeasureTheory Set Filter Topology ProbabilityTheory

theorem mo485951_nonempty (F : StieltjesFunction ℝ) (hF : Tendsto F atTop (𝓝 1)) (u : ℝ)
    (hu : u < 1) : {x | u ≤ F x}.Nonempty := by
  obtain ⟨x, hx⟩ := (hF.eventually (eventually_ge_nhds hu)).exists
  exact ⟨x, hx⟩

theorem mo485951_bdd (F : StieltjesFunction ℝ) (hF : Tendsto F atBot (𝓝 0)) (u : ℝ)
    (hu : 0 < u) : BddBelow {x | u ≤ F x} := by
  obtain ⟨a, ha⟩ := Filter.eventually_atBot.mp (hF.eventually (eventually_lt_nhds hu))
  refine ⟨a, fun x hx => ?_⟩
  by_contra h
  rw [not_le] at h
  have := ha x h.le
  simp only [mem_setOf_eq] at hx
  linarith

theorem mo485951_galois (F : StieltjesFunction ℝ) (hF0 : Tendsto F atBot (𝓝 0))
    (hF1 : Tendsto F atTop (𝓝 1)) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (x : ℝ) :
    sInf {x | u ≤ F x} ≤ x ↔ u ≤ F x := by
  have hne := mo485951_nonempty F hF1 u hu1
  have hbdd := mo485951_bdd F hF0 u hu0
  constructor
  · intro h
    set q := sInf {x | u ≤ F x}
    have hq : u ≤ F q := by
      have ht : Tendsto F (𝓝[>] q) (𝓝 (F q)) :=
        ((F.right_continuous q).mono Ioi_subset_Ici_self).tendsto
      apply ge_of_tendsto ht
      filter_upwards [self_mem_nhdsWithin] with y hy
      obtain ⟨s, hs, hsy⟩ := exists_lt_of_csInf_lt hne hy
      exact le_trans hs (F.mono hsy.le)
    exact le_trans hq (F.mono h)
  · intro h
    exact csInf_le hbdd h

theorem OMA.solution : type_of% @OMA.S_mo_485951.main := by
  intro μ _ _
  set F := cdf μ
  have hF0 : Tendsto F atBot (𝓝 0) := tendsto_cdf_atBot μ
  have hF1 : Tendsto F atTop (𝓝 1) := tendsto_cdf_atTop μ
  let e : Ioo (0 : ℝ) 1 → ℝ := fun u => sInf {x | (u : ℝ) ≤ F x}
  have hgal : ∀ (u : Ioo (0 : ℝ) 1) x, e u ≤ x ↔ (u : ℝ) ≤ F x := fun u x =>
    mo485951_galois F hF0 hF1 u u.2.1 u.2.2 x
  have hpre : ∀ x, e ⁻¹' Iic x = Subtype.val ⁻¹' Iic (F x) := by
    intro x; ext u; simp only [mem_preimage, mem_Iic]; exact hgal u x
  have hmeas : Measurable e := by
    apply measurable_of_Iic
    intro x
    rw [hpre]
    exact measurable_subtype_coe measurableSet_Iic
  have hmono : StrictMono e := by
    intro u v huv
    have hle : e u ≤ e v := (hgal u (e v)).mpr (le_trans (le_of_lt huv) ((hgal v (e v)).mp le_rfl))
    refine lt_of_le_of_ne hle fun heq => ?_
    set q := e v
    have hv : (v : ℝ) ≤ F q := (hgal v q).mp le_rfl
    have hleft : Function.leftLim F q ≤ u := by
      apply le_of_tendsto (F.mono.tendsto_leftLim q)
      filter_upwards [self_mem_nhdsWithin] with y hy
      have : ¬ e u ≤ y := by rw [heq]; exact not_le.mpr hy
      rw [hgal] at this
      exact (not_le.mp this).le
    have h1 : F.measure {q} = ENNReal.ofReal (F q - Function.leftLim F q) := F.measure_singleton q
    rw [measure_cdf, measure_singleton] at h1
    have h2 : (0 : ℝ) < F q - Function.leftLim F q := by
      have : (u : ℝ) < v := huv
      linarith
    have := ENNReal.ofReal_pos.mpr h2
    rw [← h1] at this
    exact lt_irrefl _ this
  have hsb := (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1)).standardBorel
  refine ⟨e, hmeas.measurableEmbedding hmono.injective, ?_⟩
  symm
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply hmeas measurableSet_Iic, hpre,
    (MeasurableEmbedding.subtype_coe measurableSet_Ioo).comap_apply, Subtype.image_preimage_coe,
    ← ofReal_cdf]
  have h0 : 0 ≤ F x := cdf_nonneg μ x
  have h1 : F x ≤ 1 := cdf_le_one μ x
  apply le_antisymm
  · calc ENNReal.ofReal (F x) = volume (Ioo 0 (F x)) := by rw [Real.volume_Ioo, sub_zero]
      _ ≤ _ := by
        apply measure_mono
        intro y hy
        exact ⟨⟨hy.1, lt_of_lt_of_le hy.2 h1⟩, hy.2.le⟩
  · calc volume (Ioo (0 : ℝ) 1 ∩ Iic (F x)) ≤ volume (Ioc 0 (F x)) := by
          apply measure_mono
          intro y hy
          exact ⟨hy.1.1, hy.2⟩
      _ = ENNReal.ofReal (F x) := by rw [Real.volume_Ioc, sub_zero]
