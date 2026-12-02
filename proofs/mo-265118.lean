import OMAStatements.S_mo_265118
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_265118.main := by
  intro n C i
  classical
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  constructor
  · rintro ⟨T, hT, hprod⟩
    have hi : ∏ c ∈ T, c.val i = 1 := by
      have h := congrFun hprod i
      simpa using h
    have hall : ∀ c ∈ T, c.val i = 1 := by
      intro c hc
      rcases hz2 (c.val i) with h0 | h1
      · rw [Finset.prod_eq_zero hc h0] at hi
        exact absurd hi (by decide)
      · exact h1
    refine ⟨?_, ?_⟩
    · obtain ⟨c, hc⟩ := hT
      exact ⟨c, hall c hc⟩
    · intro j hj
      have hjp : ∏ c ∈ T, c.val j = 0 := by
        have h := congrFun hprod j
        simpa [Pi.single_eq_of_ne hj] using h
      obtain ⟨c, hc, hc0⟩ := Finset.prod_eq_zero_iff.1 hjp
      refine ⟨c, ?_⟩
      rw [hall c hc, hc0]
      exact one_ne_zero
  · rintro ⟨⟨c0, hc0⟩, hsep⟩
    have key : ∀ j, j ≠ i → ∃ d : C, d.val i = 1 ∧ d.val j = 0 := by
      intro j hj
      obtain ⟨c, hc⟩ := hsep j hj
      have hz : ∀ x y : ZMod 2, x ≠ y → (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) := by decide
      rcases hz _ _ hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨c, h1, h2⟩
      · rcases hz2 (c0.val j) with h3 | h3
        · exact ⟨c0, hc0, h3⟩
        · refine ⟨c + c0, ?_, ?_⟩
          · show c.val i + c0.val i = 1
            rw [h1, hc0, zero_add]
          · show c.val j + c0.val j = 0
            rw [h2, h3]
            decide
    choose d hd1 hd0 using key
    obtain ⟨D, hD1, hD0⟩ : ∃ D : Fin n → C, (∀ k, (D k).val i = 1) ∧
        ∀ j, j ≠ i → (D j).val j = 0 := by
      refine ⟨fun j => if h : j ≠ i then d j h else c0, ?_, ?_⟩
      · intro k
        by_cases hk : k ≠ i
        · simp only [dif_pos hk]
          exact hd1 k hk
        · simp only [dif_neg hk]
          exact hc0
      · intro j hj
        simp only [dif_pos hj]
        exact hd0 j hj
    refine ⟨Finset.univ.image D, ⟨D i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩, ?_⟩
    funext j
    show ∏ c ∈ Finset.univ.image D, c.val j = (Pi.single i 1 : Fin n → ZMod 2) j
    by_cases hji : j = i
    · rw [hji, Pi.single_eq_same]
      refine Finset.prod_eq_one fun c hc => ?_
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hc
      exact hD1 k
    · rw [Pi.single_eq_of_ne hji]
      exact Finset.prod_eq_zero (Finset.mem_image_of_mem _ (Finset.mem_univ j)) (hD0 j hji)
