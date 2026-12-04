import OMAStatements.S_mo_90430

theorem OMA.solution : type_of% @OMA.S_mo_90430.main := by
  classical
  intro n L hn hL hsum
  have hex (i : Fin n) : ∃ j, L i j = 1 := by
    have hs : ∑ j : Fin n, L i j ≠ 0 := by
      rw [hsum]
      decide
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    exact ⟨j, (hL i j).resolve_left hj⟩
  choose f hf using hex
  have uniq (i j : Fin n) (hij : L i j = 1) : j = f i := by
    by_contra hne
    have h : (∑ k ∈ ({j, f i} : Finset (Fin n)), L i k) ≤ ∑ k : Fin n, L i k :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton, hij, hf, hsum] at h
    omega
  let T := Finset.univ.filter (fun i => i ∈ Function.periodicPts f)
  have ht : (T : Set (Fin n)) = Function.periodicPts f := by
    ext i
    simp [T]
  have hne : T.Nonempty := by
    let a : Fin n := ⟨0, hn⟩
    have hr : ∃ i j : ℕ, i < j ∧ f^[i] a = f^[j] a := by
      by_contra! h
      have hi : Function.Injective (fun i : ℕ => f^[i] a) := by
        intro i j hij
        rcases lt_trichotomy i j with hlt | heq | hgt
        · exact False.elim (h i j hlt hij)
        · exact heq
        · exact False.elim (h j i hgt hij.symm)
      exact @not_finite ℕ inferInstance (Finite.of_injective _ hi)
    obtain ⟨i, j, hij, heq⟩ := hr
    refine ⟨f^[i] a, ?_⟩
    change f^[i] a ∈ (T : Set (Fin n))
    rw [ht]
    apply Function.mk_mem_periodicPts (show 0 < j - i by omega)
    change f^[j - i] (f^[i] a) = f^[i] a
    rw [← Function.iterate_add_apply, show j - i + i = j by omega, heq]
  have hb : Set.BijOn f (T : Set (Fin n)) (T : Set (Fin n)) := by
    rw [ht]
    exact Function.bijOn_periodicPts f
  refine ⟨T.card, Finset.card_pos.mpr hne, by simpa using Finset.card_le_univ T, T,
    ⟨rfl, ?_⟩, ?_⟩
  · refine ⟨Set.BijOn.equiv f hb, ?_⟩
    intro i j
    split
    · rename_i h
      rw [h]
      exact hf i
    · rename_i h
      rcases hL i j with h0 | h1
      · exact h0
      · exfalso
        apply h
        exact Subtype.ext (uniq i j h1)
  · rintro S ⟨hc, σ, hs⟩
    apply Finset.eq_of_subset_of_card_le _ hc.ge
    intro i hi
    change i ∈ (T : Set (Fin n))
    rw [ht]
    have hsem : Function.Semiconj (fun j : S => (j : Fin n)) σ f := by
      intro j
      exact uniq j (σ j) (by simpa using hs j (σ j))
    exact hsem.mapsTo_periodicPts (σ.injective.mem_periodicPts (⟨i, hi⟩ : S))
