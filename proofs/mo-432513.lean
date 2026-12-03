import OMAStatements.S_mo_432513

namespace OMA.P_mo_432513
open OMA.S_mo_432513 MeasureTheory ProbabilityTheory

theorem solution :
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (M : ℕ) (X : Fin (M + 1) → Ω → ℕ → ℝ),
      iIndepFun X μ → (∀ i, Measurable (X i)) →
      (∀ i, Measure.map (X i) μ = Measure.map (X 0) μ) →
      ∀ (times : Finset ℕ) (b : ℕ → ℝ),
        μ {ω | ∀ t ∈ times, b t < (Finset.univ.inf' Finset.univ_nonempty
          (fun i : Fin (M + 1) => X i ω t))} =
          μ {ω | ∀ t ∈ times, b t < X 0 ω t} ^ (M + 1) := by
  intro Ω _ μ _ M X hindep hmeas hlaw times b
  let S : Set (ℕ → ℝ) := ⋂ t ∈ times, {f : ℕ → ℝ | b t < f t}
  have hS_meas : MeasurableSet S := by
    refine MeasurableSet.biInter times.countable_toSet fun t _ => ?_
    exact measurableSet_lt measurable_const (measurable_pi_apply t)
  have hset_eq : {ω | ∀ t ∈ times, b t < (Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin (M + 1) => X i ω t))} = ⋂ i : Fin (M + 1), X i ⁻¹' S := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, S, Finset.lt_inf'_iff,
      Finset.mem_univ, forall_const]
    exact ⟨fun h i t ht => h t ht i, fun h t ht i => h i t ht⟩
  have h0_eq : {ω | ∀ t ∈ times, b t < X 0 ω t} = X 0 ⁻¹' S := by
    ext ω
    simp [S]
  rw [hset_eq, h0_eq]
  rw [hindep.meas_iInter (fun i => ⟨S, hS_meas, rfl⟩)]
  have hterm : ∀ i : Fin (M + 1), μ (X i ⁻¹' S) = μ (X 0 ⁻¹' S) := by
    intro i
    rw [← Measure.map_apply (hmeas i) hS_meas, hlaw i, Measure.map_apply (hmeas 0) hS_meas]
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end OMA.P_mo_432513

theorem OMA.solution : type_of% @OMA.S_mo_432513.main := OMA.P_mo_432513.solution
