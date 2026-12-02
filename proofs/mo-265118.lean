import OMAStatements.S_mo_265118

theorem OMA.solution : type_of% @OMA.S_mo_265118.main := by
  intro n C i
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  constructor
  · rintro ⟨T, hTne, hTprod⟩
    have hi : ∏ c ∈ T, c.val i = 1 := by
      have := congrFun hTprod i
      simpa using this
    have hall1 : ∀ c ∈ T, c.val i = 1 := by
      intro c hc
      rcases hz2 (c.val i) with h0 | h1
      · have hprod0 : ∏ d ∈ T, d.val i = 0 := Finset.prod_eq_zero hc h0
        rw [hprod0] at hi
        exact absurd hi zero_ne_one
      · exact h1
    constructor
    · obtain ⟨c₀, hc₀⟩ := hTne
      exact ⟨c₀, hall1 c₀ hc₀⟩
    · intro j hji
      have hj : ∏ c ∈ T, c.val j = 0 := by
        have := congrFun hTprod j
        simpa [Pi.single_eq_of_ne hji] using this
      obtain ⟨c, hcT, hcj0⟩ := Finset.prod_eq_zero_iff.mp hj
      refine ⟨c, ?_⟩
      rw [hall1 c hcT, hcj0]
      exact one_ne_zero
  · rintro ⟨⟨c₀, hc₀⟩, hsep⟩
    have hex_d : ∀ j : Fin n, j ≠ i → ∃ d : C, d.val i = 1 ∧ d.val j = 0 := by
      intro j hji
      rcases hz2 (c₀.val j) with h0 | h01
      · exact ⟨c₀, hc₀, h0⟩
      · obtain ⟨c, hcne⟩ := hsep j hji
        rcases hz2 (c.val i) with hci0 | hci
        · rcases hz2 (c.val j) with hcj0 | hcj1
          · exact absurd (hci0.trans hcj0.symm) hcne
          · refine ⟨c₀ + c, ?_, ?_⟩
            · change c₀.val i + c.val i = 1
              rw [hc₀, hci0, add_zero]
            · change c₀.val j + c.val j = 0
              rw [h01, hcj1]
              decide
        · rcases hz2 (c.val j) with hcj0 | hcj1
          · exact ⟨c, hci, hcj0⟩
          · exact absurd (hci.trans hcj1.symm) hcne
    classical
    let d : {j : Fin n // j ≠ i} → C := fun j => (hex_d j.1 j.2).choose
    have hd_i : ∀ j : {j : Fin n // j ≠ i}, (d j).val i = 1 :=
      fun j => (hex_d j.1 j.2).choose_spec.1
    have hd_j : ∀ j : {j : Fin n // j ≠ i}, (d j).val j.1 = 0 :=
      fun j => (hex_d j.1 j.2).choose_spec.2
    let T : Finset C := insert c₀ (Finset.univ.image d)
    refine ⟨T, Finset.insert_nonempty _ _, ?_⟩
    ext j
    by_cases hji : j = i
    · subst hji
      simp only [Pi.single_eq_same]
      refine Finset.prod_eq_one fun c hc => ?_
      simp only [T, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hc
      rcases hc with rfl | ⟨k, rfl⟩
      · exact hc₀
      · exact hd_i k
    · simp only [Pi.single_eq_of_ne hji]
      refine Finset.prod_eq_zero (i := d ⟨j, hji⟩) ?_ (hd_j ⟨j, hji⟩)
      simp only [T, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr ⟨⟨j, hji⟩, rfl⟩
