import OMAStatements.S_mo_265118

/-!
# Proof of MO 265118: Coordinatewise products of binary linear codewords

Over `ZMod 2`, a nonempty coordinatewise product of codewords equals `Pi.single i 1` iff:
1. There is a codeword `c₀ ∈ C` with `c₀ i = 1`, and
2. For every `j ≠ i`, there is a codeword `c ∈ C` with `c i ≠ c j`.

Forward direction: every factor must be `1` at `i`, and for each `j ≠ i` some factor must be `0`
at `j`. Reverse direction: for each `j ≠ i`, combining `c₀` and a separating codeword produces
`d_j ∈ C` with `d_j i = 1` and `d_j j = 0`; taking the product over `{c₀} ∪ {d_j | j ≠ i}` gives
`Pi.single i 1`.
-/

open scoped BigOperators

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

theorem OMA.solution : type_of% @OMA.S_mo_265118.main := by
  intro n C i
  constructor
  · rintro ⟨T, hT, hprod⟩
    have hi : (∏ c ∈ T, c.val i) = 1 := by
      have h := congrFun hprod i
      simpa [Pi.single_eq_same] using h
    have hall1 : ∀ c ∈ T, c.val i = 1 := by
      intro c hc
      rcases zmod2_eq_zero_or_one (c.val i) with h0 | h1
      · rw [Finset.prod_eq_zero hc h0] at hi
        exact absurd hi zero_ne_one
      · exact h1
    refine ⟨?_, ?_⟩
    · rcases hT with ⟨c, hc⟩
      exact ⟨c, hall1 c hc⟩
    · intro j hj
      have hj0 : (∏ c ∈ T, c.val j) = 0 := by
        have h := congrFun hprod j
        simpa [Pi.single_eq_of_ne hj] using h
      obtain ⟨c, hcT, hcj⟩ := Finset.prod_eq_zero_iff.mp hj0
      refine ⟨c, ?_⟩
      rw [hall1 c hcT, hcj]
      exact one_ne_zero
  · rintro ⟨⟨c₀, hc₀⟩, hsep⟩
    have hkill : ∀ j : Fin n, j ≠ i → ∃ d : C, d.val i = 1 ∧ d.val j = 0 := by
      intro j hj
      rcases hsep j hj with ⟨c, hc⟩
      rcases zmod2_eq_zero_or_one (c.val i) with hci0 | hci1
      · rcases zmod2_eq_zero_or_one (c.val j) with hcj0 | hcj1
        · exact absurd (hci0.trans hcj0.symm) hc
        · rcases zmod2_eq_zero_or_one (c₀.val j) with hc0j0 | hc0j1
          · exact ⟨c₀, hc₀, hc0j0⟩
          · refine ⟨c₀ + c, ?_, ?_⟩
            · change c₀.val i + c.val i = 1
              rw [hc₀, hci0, add_zero]
            · change c₀.val j + c.val j = 0
              rw [hc0j1, hcj1]
              decide
      · rcases zmod2_eq_zero_or_one (c.val j) with hcj0 | hcj1
        · exact ⟨c, hci1, hcj0⟩
        · exact absurd (hci1.trans hcj1.symm) hc
    choose d hd using hkill
    classical
    let f : Fin n → C := fun j => if h : j ≠ i then d j h else c₀
    let T : Finset C := insert c₀ (Finset.univ.image f)
    refine ⟨T, Finset.insert_nonempty _ _, ?_⟩
    ext j
    by_cases hji : j = i
    · subst hji
      rw [Pi.single_eq_same]
      apply Finset.prod_eq_one
      intro c hc
      simp only [T, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hc
      rcases hc with rfl | ⟨k, rfl⟩
      · exact hc₀
      · dsimp only [f]
        split_ifs with hki
        · exact (hd k hki).1
        · exact hc₀
    · rw [Pi.single_eq_of_ne hji]
      apply Finset.prod_eq_zero (i := f j)
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ j))
      · simp only [f, dif_pos hji]
        exact (hd j hji).2
