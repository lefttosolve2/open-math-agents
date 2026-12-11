import OMAReductions.R_mo_440926_R1

/- Credit: @bigdegenenergy -/

open OMA.S_mo_440926 (IsFσ IsFσδ)

private theorem fSigma_of_compl_gDelta {S : Set ℝ} (hS : IsGδ S) : IsFσ Sᶜ := by
  obtain ⟨U, hU, hEq⟩ := hS.eq_iInter_nat
  exact ⟨fun n => (U n)ᶜ, fun n => (hU n).isClosed_compl,
    by rw [hEq, Set.compl_iInter]⟩

private theorem fSigmaDelta_of_gDelta_sdiff {S T : Set ℝ}
    (hS : IsGδ S) (hT : IsGδ T) : IsFσδ (S \ T) := by
  obtain ⟨U, hU, hEq⟩ := hS.eq_iInter_nat
  change IsFσδ (S ∩ Tᶜ)
  refine ⟨fun n => U n ∩ Tᶜ, ?_, ?_⟩
  · intro n
    have h : IsGδ ((U n)ᶜ ∪ T) := (hU n).isClosed_compl.isGδ.union hT
    simpa only [Set.compl_union, compl_compl] using fSigma_of_compl_gDelta h
  · rw [hEq, Set.iInter_inter]

-- Keep each point in the first member of the sequence that contains it.
private theorem countable_partition_gDelta_union (G : ℕ → Set ℝ) (hG : ∀ n, IsGδ (G n)) :
    ∃ P : Set (Set ℝ), P.Countable ∧ (∀ S ∈ P, S.Nonempty ∧ IsFσδ S) ∧
      P.PairwiseDisjoint id ∧ ⋃₀ P = ⋃ n, G n := by
  have hD (n : ℕ) : IsFσδ (disjointed G n) := by
    have hprev : IsGδ (⋃ j < n, G j) :=
      IsGδ.biUnion (Set.finite_lt_nat n) (fun j _ => hG j)
    have h := fSigmaDelta_of_gDelta_sdiff (hG n) hprev
    change IsFσδ (G n ∩ (⋃ j < n, G j)ᶜ) at h
    simpa only [disjointed_eq_inf_compl, Set.inf_eq_inter, Set.iInf_eq_iInter, Set.compl_iUnion]
      using h
  let P : Set (Set ℝ) := {S ∈ Set.range (disjointed G) | S.Nonempty}
  refine ⟨P, (Set.countable_range (disjointed G)).mono (fun _ h => h.1), ?_, ?_, ?_⟩
  · rintro S ⟨⟨n, rfl⟩, hS⟩
    exact ⟨hS, hD n⟩
  · rintro S ⟨⟨i, rfl⟩, _⟩ T ⟨⟨j, rfl⟩, _⟩ hST
    exact disjoint_disjointed G (fun hij => hST (congrArg (disjointed G) hij))
  · rw [← iUnion_disjointed (f := G)]
    ext x
    constructor
    · intro hx
      rcases Set.mem_sUnion.mp hx with ⟨S, ⟨⟨n, rfl⟩, _⟩, hxS⟩
      exact Set.mem_iUnion.mpr ⟨n, hxS⟩
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨n, hxD⟩
      exact Set.mem_sUnion.mpr ⟨disjointed G n, ⟨⟨n, rfl⟩, ⟨x, hxD⟩⟩, hxD⟩

theorem OMA.solution : OMA.R_mo_440926_R1.H1 := by
  intro B hB
  rcases hB with ⟨G, hG, rfl⟩ | hB
  · exact countable_partition_gDelta_union G hG
  · let P : Set (Set ℝ) := {S | S = B ∧ S.Nonempty}
    refine ⟨P, (Set.countable_singleton B).mono (fun _ h => Set.mem_singleton_iff.mpr h.1),
      ?_, ?_, ?_⟩
    · rintro S ⟨rfl, hS⟩
      exact ⟨hS, hB⟩
    · rintro S ⟨rfl, _⟩ T ⟨rfl, _⟩ hST
      exact (hST rfl).elim
    · ext x
      constructor
      · intro hx
        rcases Set.mem_sUnion.mp hx with ⟨S, ⟨rfl, _⟩, hxS⟩
        exact hxS
      · intro hx
        exact Set.mem_sUnion.mpr ⟨B, ⟨rfl, ⟨x, hx⟩⟩, hx⟩
