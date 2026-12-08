import OMAStatements.S_mo_459015
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_459015.main := by
  intro X Y _ _ _ _ E _ n k hX hY hk
  classical
  constructor
  · rintro ⟨S0, hS0, f, hinj, hE⟩ S
    have h1 : (S ∩ S0).card ≤ (univ.filter fun y => ∃ x ∈ S, E x y).card :=
      card_le_card_of_injOn f (fun x hx => by
        have hx' := mem_inter.mp hx
        simpa using ⟨x, hx'.1, hE x hx'.2⟩) (hinj.mono fun x hx => (mem_inter.mp hx).2)
    have h2 : (S \ S0).card ≤ n - k := by
      have := card_le_card (sdiff_subset_sdiff (subset_univ S) (le_refl S0))
      rwa [card_univ_sdiff, hX, hS0] at this
    have h3 := card_inter_add_card_sdiff S S0
    omega
  · intro hH
    let t : X → Finset (Y ⊕ Fin (n - k)) := fun x =>
      (univ.filter fun y => E x y).disjSum univ
    have hall : ∀ s : Finset X, s.card ≤ (s.biUnion t).card := by
      intro s
      rcases s.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
      · simp
      have hsub : (univ.filter fun y => ∃ x ∈ s, E x y).disjSum
          (univ : Finset (Fin (n - k))) ⊆ s.biUnion t := by
        intro z hz
        rw [mem_biUnion]
        rcases mem_disjSum.mp hz with ⟨y, hy, rfl⟩ | ⟨j, -, rfl⟩
        · simp only [mem_filter, mem_univ, true_and] at hy
          obtain ⟨x, hx, hxy⟩ := hy
          exact ⟨x, hx, by simp [t, hxy]⟩
        · exact ⟨x0, hx0, by simp [t]⟩
      have := card_le_card hsub
      rw [card_disjSum, card_univ, Fintype.card_fin] at this
      exact (hH s).trans this
    obtain ⟨g, hg, hgt⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hall
    let S1 : Finset X := univ.filter fun x => (g x).isLeft
    have hS1 : k ≤ S1.card := by
      have hc : (univ.filter fun x => ¬ (g x).isLeft).card ≤ n - k := by
        have : (univ.filter fun x => ¬ (g x).isLeft).card
            ≤ ((univ : Finset (Fin (n - k))).map (Function.Embedding.inr (α := Y))).card := by
          apply card_le_card_of_injOn g
          · intro x hx
            simp only [coe_filter, mem_univ, true_and, Bool.not_eq_true,
              Sum.isLeft_eq_false] at hx
            obtain ⟨j, hj⟩ := Sum.isRight_iff.mp hx
            simp [hj]
          · exact hg.injOn
        simpa using this
      have := card_filter_add_card_filter_not (s := (univ : Finset X))
        (fun x => (g x).isLeft = true)
      rw [card_univ, hX] at this
      show k ≤ (univ.filter fun x => (g x).isLeft = true).card
      have hnk : n - k + k = n := Nat.sub_add_cancel hk
      omega
    obtain ⟨S, hSS1, hSk⟩ := exists_subset_card_eq hS1
    have e : X ≃ Y := Fintype.equivOfCardEq (hX.trans hY.symm)
    refine ⟨S, hSk, fun x => Sum.elim id (fun _ => e x) (g x), ?_, ?_⟩
    · intro x hx x' hx' hxx
      obtain ⟨y, hy⟩ := Sum.isLeft_iff.mp (mem_filter.mp (hSS1 hx)).2
      obtain ⟨y', hy'⟩ := Sum.isLeft_iff.mp (mem_filter.mp (hSS1 hx')).2
      simp only [hy, hy', Sum.elim_inl, id] at hxx
      apply hg
      rw [hy, hy', hxx]
    · intro x hx
      obtain ⟨y, hy⟩ := Sum.isLeft_iff.mp (mem_filter.mp (hSS1 hx)).2
      have := hgt x
      rw [hy] at this
      simp only [t, inl_mem_disjSum, mem_filter, mem_univ, true_and] at this
      simpa [hy] using this
