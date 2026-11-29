import OMAStatements.S_mo_47974

private theorem exactOrder (p : ℕ) (hp : 0 < p-1)
    (hpow : (2 : ZMod p)^(p-1) = 1)
    (hsmall : ∀ m : Fin (p-1), 0 < m.val → (2 : ZMod p)^m.val ≠ 1) :
    orderOf (2 : ZMod p) = p-1 :=
  (orderOf_eq_iff hp).2 ⟨hpow, fun m hm hpos => hsmall ⟨m,hm⟩ hpos⟩

theorem OMA.solution : type_of% @OMA.S_mo_47974.main := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, exactOrder _ (by decide) (by decide +kernel) (by decide +kernel)⟩