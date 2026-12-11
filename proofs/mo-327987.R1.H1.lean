import OMAReductions.R_mo_327987_R1

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mo_327987_R1.H1 := by
  intro G _ _ h
  obtain ⟨N, hnormal, habelian, hzgroup⟩ := h
  letI : N.Normal := hnormal
  letI : IsZGroup (G ⧸ N) := hzgroup
  letI : IsCyclic (commutator (G ⧸ N)) := IsZGroup.isCyclic_commutator (G ⧸ N)
  -- The quotient has trivial second derived subgroup.
  have hquot : derivedSeries (G ⧸ N) 2 = ⊥ := by
    rw [derivedSeries_succ (G ⧸ N) 1, derivedSeries_one]
    exact Subgroup.commutator_self_eq_bot_iff.mpr IsCyclic.isMulCommutative
  -- Therefore the second derived subgroup of G lies in N.
  have hker : derivedSeries G 2 ≤ (QuotientGroup.mk' N).ker := by
    apply (Subgroup.map_eq_bot_iff (derivedSeries G 2)).mp
    rw [map_derivedSeries_eq (QuotientGroup.mk'_surjective N) 2, hquot]
  rw [QuotientGroup.ker_mk'] at hker
  rw [derivedSeries_succ G 2, ← le_bot_iff]
  calc
    ⁅derivedSeries G 2, derivedSeries G 2⁆ ≤ ⁅N, N⁆ := Subgroup.commutator_mono hker hker
    _ = ⊥ := Subgroup.commutator_self_eq_bot_iff.mpr habelian
