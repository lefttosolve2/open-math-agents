import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1

/-! Shifted prime-window dominance implies prime-counting subadditivity. -/

theorem OMA.solution :
    OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1.H1 := by
  intro h
  have hordered (x y : ℕ) (hx : 27 ≤ x) (hxy : x ≤ y) :
      Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y := by
    have hu : Nat.primesLE (y + x) =
        Nat.primesLE y ∪ (Finset.Ioc y (y + x)).filter Nat.Prime := by
      ext p
      simp only [Nat.mem_primesLE, Finset.mem_union, Finset.mem_filter,
        Finset.mem_Ioc]
      by_cases hp : p.Prime
      · simp only [hp, and_true]
        omega
      · simp [hp]
    have hc := Finset.card_union_le (Nat.primesLE y)
      ((Finset.Ioc y (y + x)).filter Nat.Prime)
    rw [← hu, Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting] at hc
    have hw := h x y hx hxy
    rw [← Nat.primesLE_eq_filter_Ioc_zero,
      Nat.primesLE_card_eq_primeCounting] at hw
    simpa [Nat.add_comm] using
      hc.trans (Nat.add_le_add_left hw (Nat.primeCounting y))
  intro x y hx hy
  change Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y
  rcases le_total x y with hxy | hyx
  · exact hordered x y hx hxy
  · simpa [Nat.add_comm] using hordered y x hy hyx
