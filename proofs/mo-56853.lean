import OMAStatements.S_mo_56853
open MeasureTheory
open OMA.S_mo_56853
namespace OMAAux_S_mo_56853

theorem main_aux :
    ∀ (n : ℕ) (μ ν : Measure (EuclideanSpace ℝ (Fin n))),
      IsProbabilityMeasure μ → IsProbabilityMeasure ν → μ.Regular → ν.Regular →
      ∀ γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
        IsProbabilityMeasure γ → γ.fst = μ → γ.snd = ν →
        (∀ p ∈ γ.support, dist p.1 p.2 ≤ 1) →
        μ ≪ volume →
        ∃ s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          Measurable s ∧ μ.map s = ν  := by
  intro n μ ν hμ hν _ _ γ _ _ _ _ ac
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨id, measurable_id, ?_⟩
    rw [MeasureTheory.Measure.map_id]
    ext s _
    rcases s.eq_empty_or_nonempty with h | h
    · simp [h]
    · rw [Subsingleton.eq_univ_of_nonempty h, MeasureTheory.measure_univ, MeasureTheory.measure_univ]
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have unc : ¬ Countable (EuclideanSpace ℝ (Fin n)) := by
    intro h
    have hsurj : Function.Surjective (fun x : EuclideanSpace ℝ (Fin n) => x ⟨0, hn⟩) := fun t =>
      ⟨EuclideanSpace.single ⟨0, hn⟩ t, by simp⟩
    have : Countable ℝ := hsurj.countable
    exact not_countable this
  let e : EuclideanSpace ℝ (Fin n) ≃ᵐ ℝ := PolishSpace.measurableEquivOfNotCountable unc not_countable
  set m := μ.map e with hm
  haveI : MeasureTheory.IsProbabilityMeasure m :=
    MeasureTheory.Measure.isProbabilityMeasure_map e.measurable.aemeasurable
  have atom : ∀ y : ℝ, m {y} = 0 := by
    intro y
    rw [hm, e.map_apply]
    have : e ⁻¹' {y} = {e.symm y} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro rfl
        exact (e.symm_apply_apply x).symm
      · rintro rfl
        exact e.apply_symm_apply y
    rw [this]
    exact ac (MeasureTheory.measure_singleton _)
  set F := ProbabilityTheory.cdf m with hF
  have Fm : Monotone F := ProbabilityTheory.monotone_cdf m
  have cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    have h := F.measure_singleton x
    rw [hF, ProbabilityTheory.measure_cdf, atom, ← hF] at h
    have h' : F x - Function.leftLim F x ≤ 0 := ENNReal.ofReal_eq_zero.mp h.symm
    have le := Fm.leftLim_le (le_refl x)
    have eq : Function.leftLim F x = F x := le_antisymm le (by linarith)
    rw [Fm.continuousAt_iff_leftLim_eq_rightLim, eq, StieltjesFunction.rightLim_eq]
  let G : ℝ → unitInterval := fun x => ⟨F x, ProbabilityTheory.cdf_nonneg m x, ProbabilityTheory.cdf_le_one m x⟩
  have Gm : Measurable G := Measurable.subtype_mk cont.measurable
  have push : m.map G = (MeasureTheory.volume : MeasureTheory.Measure unitInterval) := by
    haveI : MeasureTheory.IsProbabilityMeasure (m.map G) :=
      MeasureTheory.Measure.isProbabilityMeasure_map Gm.aemeasurable
    refine MeasureTheory.Measure.ext_of_Iic _ _ fun t => ?_
    rw [MeasureTheory.Measure.map_apply Gm measurableSet_Iic, unitInterval.volume_Iic]
    have set_eq : G ⁻¹' Set.Iic t = {x | F x ≤ (t : ℝ)} := rfl
    rw [set_eq]
    have t0 : (0 : ℝ) ≤ t := t.2.1
    have t1 : (t : ℝ) ≤ 1 := t.2.2
    rcases t1.eq_or_lt with h1 | h1
    · have : {x | F x ≤ (t : ℝ)} = Set.univ :=
        Set.eq_univ_of_forall fun x => by
          show F x ≤ (t : ℝ)
          rw [h1]
          exact ProbabilityTheory.cdf_le_one m x
      rw [this, MeasureTheory.measure_univ, h1, ENNReal.ofReal_one]
    have bdd : BddAbove {x | F x ≤ (t : ℝ)} := by
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
        ((ProbabilityTheory.tendsto_cdf_atTop m).eventually (eventually_gt_nhds h1))
      refine ⟨M, fun x hx => ?_⟩
      by_contra h
      exact absurd (hM x (not_le.mp h).le) (not_lt.mpr hx)
    rcases Set.eq_empty_or_nonempty {x | F x ≤ (t : ℝ)} with h | h
    · have : (t : ℝ) = 0 := by
        by_contra hne
        have tpos : (0 : ℝ) < t := lt_of_le_of_ne t0 (Ne.symm hne)
        obtain ⟨x, hx⟩ := ((ProbabilityTheory.tendsto_cdf_atBot m).eventually (eventually_lt_nhds tpos)).exists
        have : x ∈ {x | F x ≤ (t : ℝ)} := le_of_lt hx
        rw [h] at this
        exact this
      rw [h, MeasureTheory.measure_empty, this, ENNReal.ofReal_zero]
    have closed : IsClosed {x | F x ≤ (t : ℝ)} := isClosed_le cont continuous_const
    set s := sSup {x | F x ≤ (t : ℝ)} with hs
    have smem : F s ≤ (t : ℝ) := closed.csSup_mem h bdd
    have Fs : F s = (t : ℝ) := by
      refine le_antisymm smem ?_
      by_contra hlt
      have : ∀ᶠ x in nhdsWithin s (Set.Ioi s), F x < (t : ℝ) :=
        nhdsWithin_le_nhds (cont.continuousAt.eventually (eventually_lt_nhds (not_le.mp hlt)))
      obtain ⟨x, hx, hx'⟩ := (this.and self_mem_nhdsWithin).exists
      exact absurd (le_csSup bdd (le_of_lt hx)) (not_le.mpr hx')
    have : {x | F x ≤ (t : ℝ)} = Set.Iic s := by
      ext x
      exact ⟨fun hx => le_csSup bdd hx, fun hx => (Fm hx).trans smem⟩
    rw [this, ← ProbabilityTheory.ofReal_cdf m s, ← hF, Fs]
  obtain ⟨h, hh, hmap⟩ := MeasureTheory.Measure.exists_measurable_map_eq ν
  refine ⟨h ∘ G ∘ e, hh.comp (Gm.comp e.measurable), ?_⟩
  rw [← MeasureTheory.Measure.map_map hh (Gm.comp e.measurable), ← MeasureTheory.Measure.map_map Gm e.measurable,
    ← hm, push]
  exact hmap
end OMAAux_S_mo_56853

theorem OMA.solution : type_of% @OMA.S_mo_56853.main := by exact @OMAAux_S_mo_56853.main_aux
