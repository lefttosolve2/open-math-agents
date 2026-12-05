import OMAStatements.S_arxiv_2302_04976
import Mathlib

-- Problem: arxiv-2302.04976
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_04976.main := by
  intro n R P hR hP hanti htot hRP
  classical
  obtain ⟨hRirr, hRtr⟩ := hR
  obtain ⟨hPirr, hPtr⟩ := hP
  have rank : ∀ (s : Fin n → Fin n → Prop), (∀ i, ¬ s i i) → (∀ i j k, s i j → s j k → s i k) → (∀ i j, i ≠ j → s i j ∨ s j i) → ∃ w : Equiv.Perm (Fin n), ∀ i j, s i j ↔ w i < w j := by
    intro s hirr htr htri
    have hlt : ∀ i, (Finset.univ.filter (fun k => s k i)).card < n := by
      intro i
      have h1 : (Finset.univ.filter (fun k => s k i)).card < (Finset.univ : Finset (Fin n)).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        exact ⟨i, Finset.mem_univ i, fun h => hirr i (Finset.mem_filter.mp h).2⟩
      simpa using h1
    have hmono : ∀ i j, s i j → (Finset.univ.filter (fun k => s k i)).card < (Finset.univ.filter (fun k => s k j)).card := by
      intro i j hij
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩, fun h => hirr i (Finset.mem_filter.mp h).2⟩
      · intro k hk
        rw [Finset.mem_filter] at hk ⊢
        exact ⟨hk.1, htr k i j hk.2 hij⟩
    have hinj : Function.Injective (fun i : Fin n => (⟨(Finset.univ.filter (fun k => s k i)).card, hlt i⟩ : Fin n)) := by
      intro i j hij
      by_contra hne
      have hc : (Finset.univ.filter (fun k => s k i)).card = (Finset.univ.filter (fun k => s k j)).card := congrArg Fin.val hij
      rcases htri i j hne with h | h
      · have h5 := hmono i j h
        omega
      · have h5 := hmono j i h
        omega
    refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj), fun i j => ?_⟩
    constructor
    · intro h
      exact Fin.lt_def.mpr (hmono i j h)
    · intro h
      by_contra hns
      have hne : i ≠ j := by
        rintro rfl
        exact lt_irrefl _ h
      rcases htri i j hne with h2 | h2
      · exact hns h2
      · have h3 := hmono j i h2
        have h4 : (Finset.univ.filter (fun k => s k i)).card < (Finset.univ.filter (fun k => s k j)).card := h
        omega
  have hpo : IsPartialOrder (Fin n) (fun i j : Fin n => i = j ∨ R i j) :=
    { refl := fun i => Or.inl rfl
      trans := by
        rintro i j k (rfl | h1) (rfl | h2)
        · exact Or.inl rfl
        · exact Or.inr h2
        · exact Or.inr h1
        · by_cases hik : i = k
          · exact Or.inl hik
          · exact Or.inr (hRtr hik h1 h2)
      antisymm := by
        rintro i j (rfl | h1) (h | h2)
        · rfl
        · rfl
        · exact h.symm
        · exact absurd h2 (hanti h1) }
  obtain ⟨L, hLlin, hRL⟩ := extend_partialOrder (fun i j : Fin n => i = j ∨ R i j)
  have hLtr : ∀ i j k, L i j → L j k → L i k := fun i j k h1 h2 => trans_of L h1 h2
  have hLanti : ∀ i j, L i j → L j i → i = j := fun i j h1 h2 => antisymm_of L h1 h2
  have hLtot : ∀ i j, L i j ∨ L j i := fun i j => total_of L i j
  obtain ⟨w, hw⟩ := rank (fun i j => P i j ∧ (P j i → L i j)) (fun i h => hPirr i h.1)
    (by
      rintro i j k ⟨hij, hij'⟩ ⟨hjk, hjk'⟩
      have hik : i ≠ k := by
        rintro rfl
        have h1 := hij' hjk
        have h2 := hjk' hij
        have h3 := hLanti _ _ h1 h2
        subst h3
        exact hPirr _ hij
      refine ⟨hPtr hik hij hjk, fun hki => ?_⟩
      have hkj_ne : k ≠ j := by
        rintro rfl
        exact hPirr _ hjk
      have hkj : P k j := hPtr hkj_ne hki hij
      have hji_ne : j ≠ i := by
        rintro rfl
        exact hPirr _ hij
      have hji : P j i := hPtr hji_ne hjk hki
      exact hLtr _ _ _ (hij' hji) (hjk' hkj))
    (by
      intro i j hne
      by_cases h1 : P i j
      · by_cases h2 : P j i
        · rcases hLtot i j with h3 | h3
          · exact Or.inl ⟨h1, fun _ => h3⟩
          · exact Or.inr ⟨h2, fun _ => h3⟩
        · exact Or.inl ⟨h1, fun h => absurd h h2⟩
      · rcases htot hne with h | h
        · exact absurd h h1
        · exact Or.inr ⟨h, fun h' => absurd h' h1⟩)
  refine ⟨w, fun i j hij => (hw i j).mp ⟨hRP hij, fun _ => hRL i j (Or.inr hij)⟩, fun i j hij => ((hw i j).mpr hij).1⟩
