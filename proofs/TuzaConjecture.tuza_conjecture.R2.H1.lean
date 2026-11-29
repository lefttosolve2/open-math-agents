import OMAReductions.R_TuzaConjecture_tuza_conjecture_R2

-- Step TuzaConjecture.tuza_conjecture.R2.H1: hypothesis H1 of reduction TuzaConjecture.tuza_conjecture.R2
-- Credit: @dogaozden

open TuzaConjecture in
theorem OMA.R_TuzaConjecture_tuza_conjecture_R2.H1_holds :
    OMA.R_TuzaConjecture_tuza_conjecture_R2.H1 := by
  intro V _ G hP
  classical
  set T : Set (Finset V) := {t | G.IsNClique 3 t} with hTdef
  have hex : ∀ t : T, ∃ e, e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ (t : Finset V) := by
    rintro ⟨t, ht⟩
    have ht' : G.IsNClique 3 t := ht
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 ht'.card_eq
    refine ⟨s(a, b), ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeSet]
      exact ht'.1 (by simp) (by simp) hab
    · intro x hx
      rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> simp
  let f : T → Sym2 V := fun t => (hex t).choose
  have hcov : IsTriangleCover G (Set.range f) := by
    refine ⟨?_, fun t ht => ⟨f ⟨t, ht⟩, ⟨_, rfl⟩, (hex ⟨t, ht⟩).choose_spec.2⟩⟩
    rintro _ ⟨t, rfl⟩
    exact (hex t).choose_spec.1
  have hτ : triangleCoverNumber G ≤ (Set.range f).ncard := Nat.sInf_le ⟨_, hcov, rfl⟩
  have hrange : (Set.range f).ncard ≤ T.ncard := by
    haveI : Finite T := Set.toFinite T |>.to_subtype
    calc (Set.range f).ncard = Nat.card (Set.range f) := (Nat.card_coe_set_eq _).symm
      _ ≤ Nat.card T := Finite.card_range_le f
      _ = T.ncard := Nat.card_coe_set_eq T
  have hν : T.ncard ≤ trianglePackingNumber G := by
    refine le_csSup ⟨Nat.card (Finset V), ?_⟩ ⟨T, hP, rfl⟩
    rintro n ⟨S, -, rfl⟩
    rw [← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ S)
  omega
