import OMAStatements.S_mo_432513

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_432513.main := by
  intro Ω _ μ _ M X hind hX hid times b
  set S : Set (ℕ → ℝ) := {x | ∀ t ∈ times, b t < x t} with hSdef
  have hS : MeasurableSet S := by
    have : S = ⋂ t ∈ times, {x : ℕ → ℝ | b t < x t} := by
      ext x; simp [hSdef]
    rw [this]
    exact Finset.measurableSet_biInter _
      (fun t _ => measurableSet_lt measurable_const (measurable_pi_apply t))
  have hset : {ω | ∀ t ∈ times, b t < (Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin (M + 1) => X i ω t))} = ⋂ i ∈ (Finset.univ : Finset (Fin (M + 1))), X i ⁻¹' S := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, Finset.mem_univ, true_implies,
      hSdef, Finset.lt_inf'_iff]
    constructor
    · intro h i t ht; exact h t ht i
    · intro h t ht i; exact h i t ht
  rw [hset, hind.measure_inter_preimage_eq_mul Finset.univ (fun i _ => hS)]
  have hc : ∀ i, μ (X i ⁻¹' S) = μ (X 0 ⁻¹' S) := by
    intro i
    rw [← Measure.map_apply (hX i) hS, hid i, Measure.map_apply (hX 0) hS]
  simp only [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl
