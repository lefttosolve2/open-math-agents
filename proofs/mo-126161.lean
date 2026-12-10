import OMAStatements.S_mo_126161

theorem OMA.solution : type_of% @OMA.S_mo_126161.main := by
  intro m n
  refine ⟨(Finset.range m ×ˢ Finset.range n).image (fun p => (p.1 + 1, p.2 + 1)), ?_, ?_⟩
  · rw [Finset.card_image_of_injective]
    · rw [Finset.card_product, Finset.card_range, Finset.card_range]
    · intro ⟨a1, a2⟩ ⟨b1, b2⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)
  · intro z hz
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range] at hz
    obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := hz
    refine ⟨by omega, by omega, ?_⟩
    have hx : (2 * n + 1) * (a + 1) ≤ (2 * n + 1) * m :=
      Nat.mul_le_mul_left _ (by omega)
    have hy : (2 * m + 1) * (b + 1) ≤ (2 * m + 1) * n :=
      Nat.mul_le_mul_left _ (by omega)
    have hsum : (2 * n + 1) * (a + 1) + (2 * m + 1) * (b + 1) ≤
        (2 * n + 1) * m + (2 * m + 1) * n := Nat.add_le_add hx hy
    have hstrict : (2 * n + 1) * m + (2 * m + 1) * n < (2 * m + 1) * (2 * n + 1) := by
      nlinarith
    exact Nat.lt_of_le_of_lt hsum hstrict
