import OMAReductions.R_Erdos979_erdos_979_R1_H2_R1

/-! Cofinal finite witnesses give arbitrary natural lower bounds on the limsup. -/

theorem OMA.solution : OMA.R_Erdos979_erdos_979_R1_H2_R1.H1 := by
  intro h
  apply ENat.eq_top_iff_forall_ge.mpr
  intro M
  apply Filter.le_limsup_of_frequently_le'
  apply Filter.frequently_atTop.mpr
  intro N
  obtain ⟨n, hn, T, hcard, hT⟩ := h M N
  refine ⟨n, hn, ?_⟩
  have hsub : (T : Set (Multiset ℕ)) ⊆ Erdos979.solutionSet n 3 := by
    intro P hP
    exact hT P hP
  calc
    (M : ℕ∞) ≤ (T.card : ℕ∞) := by exact_mod_cast hcard
    _ = (T : Set (Multiset ℕ)).encard := (Set.encard_coe_eq_coe_finsetCard T).symm
    _ ≤ (Erdos979.solutionSet n 3).encard := Set.encard_mono hsub
