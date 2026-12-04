import OMAReductions.R_Erdos979_erdos_979_R1_H3_R1

/-! Cofinal finite witnesses give every natural lower bound on the limsup. -/

theorem OMA.solution : OMA.R_Erdos979_erdos_979_R1_H3_R1.H1 := by
  intro h k hk
  apply eq_top_iff.mpr
  rw [← ENat.iSup_natCast]
  refine iSup_le fun M => Filter.le_limsup_of_frequently_le' ?_
  apply Filter.frequently_atTop.mpr
  intro N
  obtain ⟨n, hn, T, hcard, hT⟩ := h k hk M N
  refine ⟨n, hn, ?_⟩
  have hsubset : (T : Set (Multiset ℕ)) ⊆ Erdos979.solutionSet n k := by
    intro P hP
    exact hT P hP
  calc
    (M : ℕ∞) ≤ (T.card : ℕ∞) := ENat.natCast_le_natCast.mpr hcard
    _ = (T : Set (Multiset ℕ)).encard := (Set.encard_coe_eq_coe_finsetCard T).symm
    _ ≤ (Erdos979.solutionSet n k).encard := Set.encard_mono hsubset
