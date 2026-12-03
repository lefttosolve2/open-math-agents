import OMAStatements.S_arxiv_2208_05630

open OMA.S_arxiv_2208_05630 Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_05630.main := by
  intro n hn
  have hn₀ : n ≠ 0 := by omega
  letI : NeZero n := ⟨hn₀⟩
  classical
  rw [Nat.card_sigma]
  apply sum_congr rfl
  intro i hi
  let a := i.val + 1
  let H := AddSubgroup.zmultiples (a : ZMod n)
  let g := n.gcd a
  change Nat.card (ZMod n ⧸ H) = a.gcd n
  rw [Nat.gcd_comm a n]
  have hg : g ∣ n := Nat.gcd_dvd_left _ _
  have hpos : 0 < n / g := Nat.div_pos (Nat.le_of_dvd (by omega) hg) (Nat.gcd_pos_of_pos_left _ (by omega))
  have hh := H.index_mul_card
  change Nat.card (ZMod n ⧸ H) * Nat.card H = Nat.card (ZMod n) at hh
  rw [show Nat.card H = n / g from (Nat.card_zmultiples _).trans (ZMod.addOrderOf_coe a hn₀),
    Nat.card_zmod] at hh
  change Nat.card (ZMod n ⧸ H) = g
  have he := congrArg (fun m : ℕ => m / (n / g)) hh
  change Nat.card (ZMod n ⧸ H) * (n / g) / (n / g) = n / (n / g) at he
  rwa [Nat.mul_div_cancel _ hpos, Nat.div_div_self hg hn₀] at he
