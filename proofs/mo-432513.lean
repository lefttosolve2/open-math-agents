import OMAStatements.S_mo_432513

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_432513.main := by
  classical
  intro Ω _ μ _ M X hX hXm hsame times b
  let A : Set (ℕ → ℝ) := {x | ∀ t ∈ times, b t < x t}
  have hA : MeasurableSet A := by
    have h : A = ⋂ t ∈ times, (fun x : ℕ → ℝ => x t) ⁻¹' Set.Ioi (b t) := by
      ext x
      simp [A]
    rw [h]
    exact MeasurableSet.biInter times.countable_toSet fun t _ =>
      (measurable_pi_apply t) measurableSet_Ioi
  have h : {ω | ∀ t ∈ times, b t < (Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin (M + 1) => X i ω t))} =
      ⋂ i ∈ (Finset.univ : Finset (Fin (M + 1))), X i ⁻¹' A := by
    ext ω
    simp [A, Finset.lt_inf'_iff]
    exact ⟨fun h i t ht => h t ht i, fun h t ht i => h i t ht⟩
  rw [h, hX.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ => A) (fun _ _ => hA)]
  have hμ (i : Fin (M + 1)) : μ (X i ⁻¹' A) = μ (X 0 ⁻¹' A) := by
    rw [← Measure.map_apply (hXm i) hA, ← Measure.map_apply (hXm 0) hA, hsame i]
  change (∏ i : Fin (M + 1), μ (X i ⁻¹' A)) = μ (X 0 ⁻¹' A) ^ (M + 1)
  simp only [hμ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
