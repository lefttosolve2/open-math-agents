import OMAStatements.S_mo_375576
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_375576.main := by
  have h1 : ∀ (A : Type) [CommRing A], (∃ u : Aˣ, IsUnit ((u : A) ^ 2 - 1)) →
      OMA.S_mo_375576.N A = ⊤ := by
    intro A _ ⟨u, v, hv⟩
    rw [eq_top_iff]
    intro x _
    apply AddSubgroup.subset_closure
    refine ⟨u, (↑v⁻¹ : A) * x, ?_⟩
    have : ((u : A) ^ 2 - 1) * (↑v⁻¹ : A) = 1 := by rw [← hv]; simp
    linear_combination (-x) * this
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro A _ _ ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd⟩
    apply h1
    have key : ∃ t : IsLocalRing.ResidueField A, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 := by
      classical
      by_contra hcon
      have H : ∀ t : IsLocalRing.ResidueField A, t ∈ ({0, 1, -1} : Finset _) := by
        intro t
        by_contra ht
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
        exact hcon ⟨t, ht.1, ht.2.1, ht.2.2⟩
      have hsub : ({a, b, c, d} : Finset (IsLocalRing.ResidueField A)) ⊆ {0, 1, -1} :=
        fun t _ => H t
      have h4 : ({a, b, c, d} : Finset (IsLocalRing.ResidueField A)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd]),
          Finset.card_pair hcd]
      have := Finset.card_le_card hsub
      have h3 := Finset.card_le_three (a := (0 : IsLocalRing.ResidueField A)) (b := 1) (c := -1)
      omega
    obtain ⟨t, ht0, ht1, ht2⟩ := key
    obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective t
    have hs : IsUnit s := by
      rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
      exact ht0
    refine ⟨hs.unit, ?_⟩
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
    simp only [IsUnit.unit_spec, map_sub, map_pow, map_one]
    intro h
    have : (IsLocalRing.residue A s - 1) * (IsLocalRing.residue A s + 1) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact ht1 (sub_eq_zero.mp h')
    · exact ht2 (eq_neg_of_add_eq_zero_left h')
  · rw [OMA.S_mo_375576.N, AddSubgroup.closure_eq_bot_iff]
    rintro x ⟨u, a, rfl⟩
    have : ((u : ZMod 3)) ^ 2 = 1 := by
      revert u; decide
    simp [this]
  · rw [OMA.S_mo_375576.N, AddSubgroup.closure_eq_bot_iff]
    rintro x ⟨u, a, rfl⟩
    have : ((u : ZMod 2)) ^ 2 = 1 := by
      revert u; decide
    simp [this]
