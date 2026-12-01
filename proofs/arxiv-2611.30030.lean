import OMAStatements.S_arxiv_2611_30030

/- The map j ↦ (i·l + j) % r is injective on range l when l ≤ r: equal values give j₁ ≡ j₂ (mod r) with both < r. So the image has l elements. -/

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_30030.main := by
  intro r l i hl hlr
  unfold OMA.S_arxiv_2611_30030.cyclicBlock
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro j1 hj1 j2 hj2 h
  simp only [Finset.coe_range, Set.mem_Iio] at hj1 hj2
  have hm : j1 ≡ j2 [MOD r] := Nat.ModEq.add_left_cancel' (i * l) h
  have := hm
  unfold Nat.ModEq at this
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
