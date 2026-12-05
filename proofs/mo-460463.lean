import OMAStatements.S_mo_460463

open OMA.S_mo_460463
open MeasureTheory Filter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460463.main) := by
  intro h
  obtain ⟨density, _, h⟩ := h
  have h2 : IsProbabilityMeasure ((volume : Measure ℂ).withDensity density) ∧
      ((volume : Measure ℂ).withDensity density) diskᶜ = 0 ∧
      ∀ U : Set ℂ, IsOpen U →
        Tendsto (fun n : ℕ ↦ proportion n (U ∩ disk)) atTop
          (nhds (((volume : Measure ℂ).withDensity density) (U ∩ disk)).toReal) := h
  obtain ⟨hprob, hcompl, hU⟩ := h2
  generalize hμ : (volume : Measure ℂ).withDensity density = μ at hprob hcompl hU
  haveI : IsProbabilityMeasure μ := hprob
  have hScount : (⋃ n : {n : ℕ // (intersections n).Finite}, intersections n.1).Countable :=
    Set.countable_iUnion (fun n => n.2.countable)
  have hS0 : μ (⋃ n : {n : ℕ // (intersections n).Finite}, intersections n.1) = 0 := by
    rw [← hμ]
    exact withDensity_absolutelyContinuous _ _ (hScount.measure_zero volume)
  have hlt : μ (⋃ n : {n : ℕ // (intersections n).Finite}, intersections n.1) < 1 := by
    rw [hS0]; exact zero_lt_one
  obtain ⟨U, hSU, hUo, hUlt⟩ := Set.exists_isOpen_lt_of_lt _ _ hlt
  have hmd : MeasurableSet disk := measurableSet_closedBall
  have hdisk : μ disk = 1 := (prob_compl_eq_zero_iff hmd).1 hcompl
  have hfg : ∀ n, proportion n (U ∩ disk) = proportion n (Set.univ ∩ disk) := by
    intro n
    unfold proportion
    by_cases hfin : (intersections n).Finite
    · have h1 : intersections n ∩ (U ∩ disk) = intersections n := by
        apply Set.inter_eq_left.2
        intro z hz
        exact ⟨hSU (Set.mem_iUnion.2 ⟨⟨n, hfin⟩, hz⟩), hz.1⟩
      have h3 : intersections n ∩ (Set.univ ∩ disk) = intersections n := by
        apply Set.inter_eq_left.2
        intro z hz
        exact ⟨Set.mem_univ _, hz.1⟩
      rw [h1, h3]
    · have h0 : (intersections n).ncard = 0 := Set.Infinite.ncard hfin
      rw [h0]
      simp
  have hT1 := hU U hUo
  have hT2 := hU Set.univ isOpen_univ
  have hfun : (fun n : ℕ => proportion n (U ∩ disk)) =
      fun n => proportion n (Set.univ ∩ disk) := funext hfg
  rw [hfun] at hT1
  have heq := tendsto_nhds_unique hT1 hT2
  rw [Set.univ_inter, hdisk, ENNReal.toReal_one, ENNReal.toReal_eq_one_iff] at heq
  have hle : μ (U ∩ disk) ≤ μ U := measure_mono Set.inter_subset_left
  rw [heq] at hle
  exact absurd hUlt (not_lt.2 hle)
