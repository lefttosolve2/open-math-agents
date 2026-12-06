import OMAStatements.S_mo_172409

open scoped BigOperators
open MeasureTheory ProbabilityTheory Set OMA.S_mo_172409

theorem OMA.solution : type_of% @OMA.S_mo_172409.main := by
  classical
  intro V Ω _ _ loc hloc μ _ draw p hmeas hindep hprob S
  set H := convexHull ℝ (loc '' (S : Set V))
  let T : V → Set Bool := fun i =>
    if loc i ∈ H.extremePoints ℝ then {true}
    else if loc i ∉ H then {false}
    else Set.univ
  have hH_compact : IsCompact H := (S.finite_toSet.image loc).isCompact_convexHull (𝕜 := ℝ)
  have hH_convex : Convex ℝ H := convex_convexHull ℝ _
  have hKM : H = convexHull ℝ (H.extremePoints ℝ) := by
    have hcl := closure_convexHull_extremePoints hH_compact hH_convex
    have hex_fin : (H.extremePoints ℝ).Finite :=
      (S.finite_toSet.image loc).subset (extremePoints_convexHull_subset)
    have hclosed : IsClosed (convexHull ℝ (H.extremePoints ℝ)) :=
      (hex_fin.isCompact_convexHull (𝕜 := ℝ)).isClosed
    rw [hclosed.closure_eq] at hcl
    exact hcl.symm
  have hset_eq : {ω | sampleHull loc draw ω = H} = ⋂ i : V, draw i ⁻¹' (T i) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro heq i
      dsimp [T]
      by_cases hex : loc i ∈ H.extremePoints ℝ
      · rw [if_pos hex]
        simp only [Set.mem_singleton_iff]
        have hsub : H.extremePoints ℝ ⊆ loc '' {j | draw j ω = true} := by
          rw [← heq]
          exact extremePoints_convexHull_subset
        obtain ⟨j, hj, hjloc⟩ := hsub hex
        have : j = i := hloc hjloc
        exact this ▸ hj
      · rw [if_neg hex]
        by_cases hnot : loc i ∉ H
        · rw [if_pos hnot]
          simp only [Set.mem_singleton_iff]
          by_contra hne
          have htrue : draw i ω = true := by cases h : draw i ω with | false => exact (hne h).elim | true => rfl
          have hmem : loc i ∈ sampleHull loc draw ω :=
            subset_convexHull ℝ _ ⟨i, htrue, rfl⟩
          rw [heq] at hmem
          exact hnot hmem
        · rw [if_neg hnot]
          trivial
    · intro hall
      apply Set.Subset.antisymm
      · refine convexHull_min ?_ hH_convex
        rintro _ ⟨i, hi, rfl⟩
        have hTi := hall i
        dsimp [T] at hTi
        by_cases hex : loc i ∈ H.extremePoints ℝ
        · exact extremePoints_subset hex
        · rw [if_neg hex] at hTi
          by_cases hnot : loc i ∉ H
          · rw [if_pos hnot] at hTi
            simp only [Set.mem_singleton_iff] at hTi
            rw [hi] at hTi; cases hTi
          · exact not_not.mp hnot
      · rw [hKM]
        refine convexHull_min ?_ (convex_convexHull ℝ _)
        intro x hx
        obtain ⟨i, _, rfl⟩ := extremePoints_convexHull_subset hx
        have hTi := hall i
        dsimp [T] at hTi
        rw [if_pos hx] at hTi
        simp only [Set.mem_singleton_iff] at hTi
        exact subset_convexHull ℝ _ ⟨i, hTi, rfl⟩
  dsimp only
  rw [hset_eq]
  have hindep_meas : μ (⋂ i : V, draw i ⁻¹' T i) = ∏ i : V, μ (draw i ⁻¹' T i) := by
    have h1 := hindep.measure_inter_preimage_eq_mul Finset.univ (sets := T)
      (fun i _ => MeasurableSet.of_discrete)
    simpa using h1
  rw [Measure.real, hindep_meas, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  dsimp [T]
  by_cases hex : loc i ∈ H.extremePoints ℝ
  · rw [if_pos hex, if_pos hex]
    exact hprob i
  · rw [if_neg hex, if_neg hex]
    by_cases hnot : loc i ∉ H
    · rw [if_pos hnot, if_pos hnot]
      have hdisj : Disjoint (draw i ⁻¹' ({false} : Set Bool)) (draw i ⁻¹' ({true} : Set Bool)) := by
        rw [Set.disjoint_left]; intro ω h1 h2; simp at h1 h2; rw [h1] at h2; cases h2
      have hunion : draw i ⁻¹' ({false} : Set Bool) ∪ draw i ⁻¹' ({true} : Set Bool) = Set.univ := by
        ext ω; cases h : draw i ω <;> simp [h]
      have hadd_e : μ (draw i ⁻¹' {false}) + μ (draw i ⁻¹' {true}) = 1 := by
        rw [← measure_union hdisj (hmeas i MeasurableSet.of_discrete), hunion, measure_univ]
      have hadd : (μ (draw i ⁻¹' {false})).toReal + (μ (draw i ⁻¹' {true})).toReal = 1 := by
        rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), hadd_e, ENNReal.toReal_one]
      have hp_eq : (μ (draw i ⁻¹' {true})).toReal = p := hprob i
      linarith
    · rw [if_neg hnot, if_neg hnot, Set.preimage_univ, measure_univ, ENNReal.toReal_one]
