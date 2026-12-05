import OMAStatements.S_mo_272806

open MeasureTheory ProbabilityTheory unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_272806.main := by
  intro V _ H p
  let u : Set (Sym2 V) := Sym2.diagSetᶜ \ H.edgeSet
  let ν : Measure (Set (Sym2 V)) := setBernoulli u p
  let φ : Set (Sym2 V) → SimpleGraph V := fun S => H ⊔ SimpleGraph.fromEdgeSet S
  let ψ : SimpleGraph V → Set (Sym2 V) := fun G => G.edgeSet \ H.edgeSet
  have hφ_meas : Measurable φ := by
    rw [SimpleGraph.measurable_iff_adj]
    intro u' v'
    simp only [φ, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, ne_eq]
    fun_prop
  have hψ_meas : Measurable ψ := by
    rw [measurable_set_iff]
    intro e
    simp only [ψ, Set.mem_diff]
    have he : Measurable (fun G : SimpleGraph V => e ∈ G.edgeSet) :=
      (measurable_set_iff.mp SimpleGraph.measurable_edgeSet) e
    exact he.and measurable_const
  refine ⟨ν.map φ, Measure.isProbabilityMeasure_map hφ_meas.aemeasurable, ?_, ?_⟩
  · have hle_meas : MeasurableSet {G : SimpleGraph V | H ≤ G} := by
      rw [← measurable_mem]
      have hEq : (fun G : SimpleGraph V => G ∈ {G : SimpleGraph V | H ≤ G}) =
          fun G => ∀ u' v' : V, H.Adj u' v' → G.Adj u' v' := rfl
      rw [hEq]
      exact Measurable.forall fun u' => Measurable.forall fun v' =>
        Measurable.imp measurable_const (SimpleGraph.measurable_iff_adj.mp measurable_id u' v')
    rw [ae_map_iff hφ_meas.aemeasurable hle_meas]
    exact Filter.Eventually.of_forall fun _ => le_sup_left
  · change (ν.map φ).map ψ = ν
    rw [Measure.map_map hψ_meas hφ_meas]
    have hae : ψ ∘ φ =ᵐ[ν] id := by
      refine (setBernoulli_ae_subset (u := u) (p := p)).mono fun S hS => ?_
      ext e
      simp only [Function.comp_apply, id_eq, ψ, φ, Set.mem_diff, SimpleGraph.edgeSet_sup,
        SimpleGraph.edgeSet_fromEdgeSet, Set.mem_union]
      constructor
      · rintro ⟨hH | ⟨heS, _⟩, hnH⟩
        · exact absurd hH hnH
        · exact heS
      · intro heS
        have hmem := hS heS
        simp only [u, Set.mem_diff, Set.mem_compl_iff] at hmem
        exact ⟨Or.inr ⟨heS, hmem.1⟩, hmem.2⟩
    rw [Measure.map_congr hae, Measure.map_id]
