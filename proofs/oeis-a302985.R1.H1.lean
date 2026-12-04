import OMAReductions.R_oeis_a302985_R1

-- The same finite box of exponents and square roots covers every integer from 4 to 200.
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a302985_R1.H1 := by
  have cover : ∀ m : Fin 197, ∃ x : Fin 2, ∃ y : Fin 4, ∃ u : Fin 13, ∃ v : Fin 10,
      2 ^ x.val + 3 * 2 ^ y.val + u.val ^ 2 + 2 * v.val ^ 2 = m.val + 4 := by
    decide +kernel
  intro n hn hpos
  obtain ⟨x, y, u, v, h⟩ := cover ⟨n - 4, by omega⟩
  exact ⟨x.val, y.val, u.val, v.val, h.trans (Nat.sub_add_cancel (by omega))⟩
