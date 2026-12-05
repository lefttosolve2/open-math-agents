import OMAStatements.S_mo_362769

/-!
For two opponents bidding 3 and 0, a bidder with value 1 can bid 2 and
still lose. The second bid increases from 1 to 2, so the rebate doubles.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362769.main) := by
  intro h
  let b : Fin 3 → ℝ := fun j => if j = 1 then 3 else 0
  have hb : ∀ j, 0 ≤ b j := by
    intro j
    simp only [b]
    split <;> norm_num
  have hle := h 0 1 (by norm_num) b hb 2 (by norm_num)
  have loses (c : ℝ) (hc : c < 3) :
      ¬ OMA.S_mo_362769.Wins (Function.update b 0 c) 0 := by
    intro hw
    have hbid := hw.2 1 (by decide)
    norm_num [b, Function.update] at hbid
    exact (not_le_of_gt hc) hbid
  rw [OMA.S_mo_362769.utility, if_neg (loses 2 (by norm_num)),
    OMA.S_mo_362769.utility, if_neg (loses 1 (by norm_num))] at hle
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  norm_num [OMA.S_mo_362769.secondBid, b, Function.update, h20, h21] at hle
