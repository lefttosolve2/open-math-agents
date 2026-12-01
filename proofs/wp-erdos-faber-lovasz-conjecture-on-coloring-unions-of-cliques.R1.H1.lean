import OMAReductions.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1

-- Credit: @dogaozden

open OMA.S_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques

theorem OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1.H1_holds : OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1.H1 := by
  intro V _ k C hcard _ hcov hdisj
  classical
  let idx : V → Fin k := fun v => (hcov v).choose
  have hmem : ∀ v, v ∈ C (idx v) := fun v => (hcov v).choose_spec
  have huniq : ∀ v i, v ∈ C i → idx v = i := by
    intro v i hv
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj _ _ hne) (hmem v) hv
  let e : ∀ i, C i ≃ Fin k := fun i => Finset.equivFinOfCardEq (hcard i)
  let col : V → Fin k := fun v => e (idx v) ⟨v, hmem v⟩
  have hcongr : ∀ (v : V) (a b : Fin k), a = b → ∀ (ha : v ∈ C a) (hb : v ∈ C b),
      e a ⟨v, ha⟩ = e b ⟨v, hb⟩ := by
    intro v a b hab
    subst hab
    intro ha hb
    rfl
  have key : ∀ v (j : Fin k) (hv : v ∈ C j), col v = e j ⟨v, hv⟩ :=
    fun v j hv => hcongr v (idx v) j (huniq v j hv) (hmem v) hv
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro x y hxy heq
  rw [unionGraph, SimpleGraph.fromRel_adj] at hxy
  obtain ⟨hne, hr⟩ := hxy
  obtain ⟨i, hx, hy⟩ : ∃ i, x ∈ C i ∧ y ∈ C i := by
    rcases hr with ⟨i, hx, hy⟩ | ⟨i, hy, hx⟩
    · exact ⟨i, hx, hy⟩
    · exact ⟨i, hx, hy⟩
  rw [key x i hx, key y i hy] at heq
  exact hne (congrArg Subtype.val ((e i).injective heq))
