import OMAStatements.S_mo_428478

-- Credit: @Oceanswave
/-! Direct proof of `mo-428478`: on a finite ground set `M.E = univ`, matroid duality yields
`t ⊆ M✶.E ∧ ¬ M✶.Spanning t ↔ ¬ M.Indep tᶜ`, so downward closure of both families equates
membership with lying below a maximal element (`Finite.exists_le_maximal`). -/

open Set OMA.S_mo_428478

theorem OMA.solution : type_of% @OMA.S_mo_428478.main := by
  intro V _ C hC M hM
  have hE : M✶.E = univ := hM
  have hsp (t : Set V) : (t ⊆ M✶.E ∧ ¬ M✶.Spanning t) ↔ ¬ M.Indep tᶜ := by
    have huc : univ \ t = tᶜ := by ext x; simp
    rw [hE, and_iff_right (subset_univ t),
        Matroid.spanning_iff_compl_coindep (by rw [hE]; exact subset_univ t),
        hE, huc, Matroid.dual_coindep_iff]
  constructor
  · intro h s
    have hpred : (· ∈ C) = (fun t : Set V => t ⊆ M✶.E ∧ ¬ M✶.Spanning t) := by
      funext t
      exact propext (by rw [hsp t, ← h tᶜ, AlexanderDual, mem_ofPred_eq, compl_compl, not_not])
    simp only [Facet, Hyperplane, hpred]
  · intro h s
    have hiff : sᶜ ∈ C ↔ sᶜ ⊆ M✶.E ∧ ¬ M✶.Spanning sᶜ := by
      refine ⟨fun hsc => ?_, fun hsc => ?_⟩
      · obtain ⟨m, hsm, hm⟩ := Finite.exists_le_maximal (p := (· ∈ C)) hsc
        have hm' : Hyperplane M✶ m := (h m).mp hm
        exact ⟨hsm.trans hm'.1.1, fun hs => hm'.1.2 (hs.superset hsm hm'.1.1)⟩
      · obtain ⟨m, hsm, hm⟩ :=
          Finite.exists_le_maximal (p := fun t => t ⊆ M✶.E ∧ ¬ M✶.Spanning t) hsc
        exact hC ((h m).mpr hm).1 hsm
    rw [AlexanderDual, mem_ofPred_eq, hiff, hsp, compl_compl, not_not]
