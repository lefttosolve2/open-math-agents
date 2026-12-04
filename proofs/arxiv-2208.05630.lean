import OMAStatements.S_arxiv_2208_05630

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_05630.main := by
  intro n hn
  have : NeZero n := ⟨by omega⟩
  rw [OMA.S_arxiv_2208_05630.SymmetricSubcycle, Nat.card_sigma]
  refine Finset.sum_congr rfl fun step _ => ?_
  set H := AddSubgroup.zmultiples ((step.val + 1 : ℕ) : ZMod n)
  have hmul : H.index * Nat.card H = n := by
    simpa [Nat.card_zmod] using H.index_mul_card
  have hord : Nat.card H = n / Nat.gcd n (step.val + 1) := by
    rw [Nat.card_zmultiples, ZMod.addOrderOf_coe (step.val + 1) (by omega)]
  have hdvd : Nat.gcd n (step.val + 1) ∣ n := Nat.gcd_dvd_left n (step.val + 1)
  have hpos : 0 < n / Nat.gcd n (step.val + 1) :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (Nat.gcd_pos_of_pos_left _ (by omega))
  rw [← AddSubgroup.index_eq_card]
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [← hord, hmul, Nat.gcd_comm, hord, Nat.mul_div_cancel' hdvd]
