import OMAStatements.S_mo_413571
open OMA.S_mo_413571 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_413571.main := by
  intro n p j hp _ r
  have L s : ways n p j s ≤ n + 1 := (card_filter_le _ _).trans (by simp)
  have B s (_ : n ≤ s * p + p - 1 := by omega) (_ : s * p ≤ n + (p - j) := by omega) : ways n p j s = n + 1 := by
    rw [ways, filter_true_of_mem] <;> simp <;> omega
  have := (Nat.div_eq_iff hp (x := n)).1 rfl
  constructor
  · intro h
    have h := filter_card_eq ((le_antisymm (L r) (B (n / p) ▸ h _)).trans (card_range _).symm)
    have := h 0 (by simp)
    have := h n (by simp)
    exact ⟨r * p - n, by omega, (Nat.div_eq_iff hp).2 (by omega)⟩
  · rintro ⟨i, _, hd⟩ s
    have := (Nat.div_eq_iff hp).1 hd
    exact B r ▸ L s
