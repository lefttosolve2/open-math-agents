import OMAStatements.S_mo_507683

namespace OMA.P_mo_507683

open OMA.S_mo_507683

theorem solution : ∃ (G : Type) (grp : Group G), letI := grp
    Countable G ∧ ∃ (S : Finset G) (H : Subgroup G),
      (∀ g ∈ S, g⁻¹ ∈ S) ∧ (∀ g, (wordSizes S g).Nonempty) ∧ Hecke H ∧
      ∃ C d : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → growth S H n ≤ C * (n + 1) ^ d := by
  refine ⟨Unit, inferInstance, inferInstance, {()}, ⊤, ?_, ?_, ?_, 1, 0, Nat.one_pos, ?_⟩
  · intro g _; exact Finset.mem_singleton.mpr rfl
  · intro g
    exact ⟨0, [], by simp, rfl, rfl⟩
  · intro g
    exact Set.toFinite _
  · intro n _
    have hwl0 : ∀ g : Unit, wordLength ({()} : Finset Unit) g = 0 := fun g =>
      Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨[], by simp, rfl, rfl⟩)
    have hdis0 : ∀ g : Unit, displacement ({()} : Finset Unit) (⊤ : Subgroup Unit) g = 0 := by
      intro g
      unfold displacement
      have hsub : ((fun x => wordLength ({()} : Finset Unit) (x⁻¹ * g)) ''
          shortest ({()} : Finset Unit) (⊤ : Subgroup Unit) g) ⊆ {0} := by
        rintro _ ⟨x, _, rfl⟩
        exact Set.mem_singleton_iff.mpr (hwl0 _)
      exact Nat.eq_zero_of_le_zero (csSup_le' fun a ha => by
        have := hsub ha; rw [Set.mem_singleton_iff] at this; omega)
    have hg0 : growth ({()} : Finset Unit) (⊤ : Subgroup Unit) n = 0 := by
      unfold growth
      have hsub : (displacement ({()} : Finset Unit) (⊤ : Subgroup Unit) ''
          {g : Unit | wordLength ({()} : Finset Unit) g = n}) ⊆ {0} := by
        rintro _ ⟨g, _, rfl⟩
        exact Set.mem_singleton_iff.mpr (hdis0 g)
      exact Nat.eq_zero_of_le_zero (csSup_le' fun a ha => by
        have := hsub ha; rw [Set.mem_singleton_iff] at this; omega)
    rw [hg0]
    exact Nat.zero_le _

end OMA.P_mo_507683

theorem OMA.solution : type_of% @OMA.S_mo_507683.main :=
  OMA.P_mo_507683.solution
