import OMAStatements.S_mo_265118

open scoped BigOperators

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

theorem OMA.solution : type_of% @OMA.S_mo_265118.main := by
  intro n C i
  constructor
  · rintro ⟨T, ⟨c0, hc0⟩, hprod⟩
    have hi : ∀ c ∈ T, c.val i = 1 := by
      intro c hc
      rcases zmod2_eq_zero_or_one (c.val i) with h0 | h1
      · have hpi := congrFun hprod i
        simp only [Pi.single_eq_same] at hpi
        rw [Finset.prod_eq_zero hc h0] at hpi
        exact absurd hpi zero_ne_one
      · exact h1
    refine ⟨⟨c0, hi c0 hc0⟩, fun j hj => ?_⟩
    by_contra hne
    have hall : ∀ c ∈ T, c.val j = 1 := fun c hc => by
      by_contra hcj
      exact hne ⟨c, by rw [hi c hc]; exact Ne.symm hcj⟩
    have hpj := congrFun hprod j
    simp only [Pi.single_eq_of_ne hj] at hpj
    rw [Finset.prod_eq_one hall] at hpj
    exact one_ne_zero hpj
  · rintro ⟨⟨c0, hc0⟩, hsep⟩
    classical
    have hex : ∀ j : Fin n, j ≠ i → ∃ c : C, c.val i = 1 ∧ c.val j = 0 := by
      intro j hj
      obtain ⟨c, hc⟩ := hsep j hj
      rcases zmod2_eq_zero_or_one (c.val i) with hci0 | hci1
      · rcases zmod2_eq_zero_or_one (c.val j) with hcj0 | hcj1
        · exact absurd (hci0.trans hcj0.symm) hc
        · rcases zmod2_eq_zero_or_one (c0.val j) with hc0j0 | hc0j1
          · exact ⟨c0, hc0, hc0j0⟩
          · refine ⟨c0 + c, ?_, ?_⟩
            · change c0.val i + c.val i = 1
              rw [hc0, hci0, add_zero]
            · change c0.val j + c.val j = 0
              rw [hc0j1, hcj1]
              decide
      · rcases zmod2_eq_zero_or_one (c.val j) with hcj0 | hcj1
        · exact ⟨c, hci1, hcj0⟩
        · exact absurd (hci1.trans hcj1.symm) hc
    let f : Fin n → C := fun j => if h : j = i then c0 else Classical.choose (hex j h)
    have hfi : ∀ k : Fin n, (f k).val i = 1 := by
      intro k
      by_cases hk : k = i
      · simp [f, hk, hc0]
      · simp only [f, dif_neg hk]
        exact (Classical.choose_spec (hex k hk)).1
    have hfj : ∀ j : Fin n, j ≠ i → (f j).val j = 0 := by
      intro j hj
      simp only [f, dif_neg hj]
      exact (Classical.choose_spec (hex j hj)).2
    refine ⟨Finset.univ.image f, ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩, ?_⟩
    funext j
    by_cases hji : j = i
    · subst hji
      simp only [Pi.single_eq_same]
      refine Finset.prod_eq_one fun c hc => ?_
      rcases Finset.mem_image.mp hc with ⟨k, -, rfl⟩
      exact hfi k
    · simp only [Pi.single_eq_of_ne hji]
      exact Finset.prod_eq_zero (Finset.mem_image_of_mem f (Finset.mem_univ j)) (hfj j hji)
