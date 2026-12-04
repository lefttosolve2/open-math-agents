import OMAStatements.S_arxiv_2208_05630

namespace OMA.P_arxiv_2208_05630

open OMA.S_arxiv_2208_05630

theorem solution : type_of% @OMA.S_arxiv_2208_05630.main := by
  intro n hn
  let _ : NeZero n := ⟨by omega⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun step _ => ?_
  rw [← Nat.card_eq_fintype_card]
  let a : ℕ := step.val + 1
  let H : AddSubgroup (ZMod n) := AddSubgroup.zmultiples (a : ZMod n)
  have hlag : Nat.card (ZMod n ⧸ H) * Nat.card H = Nat.card (ZMod n) := by
    rw [← AddSubgroup.index_eq_card, mul_comm]
    exact AddSubgroup.card_mul_index H
  have hcardZ : Nat.card (ZMod n) = n := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have hcardH : Nat.card H = n / Nat.gcd n a := by
    rw [Nat.card_zmultiples, ZMod.addOrderOf_coe a (by omega)]
  rw [hcardZ, hcardH] at hlag
  have hdiv_pos : 0 < n / Nat.gcd n a :=
    Nat.div_pos (Nat.gcd_le_left a (by omega)) (Nat.gcd_pos_of_pos_left a (by omega))
  have hprod : Nat.gcd n a * (n / Nat.gcd n a) = n :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left n a)
  have heq : Nat.card (ZMod n ⧸ H) = Nat.gcd n a :=
    Nat.eq_of_mul_eq_mul_right hdiv_pos (hlag.trans hprod.symm)
  rw [heq, Nat.gcd_comm]

end OMA.P_arxiv_2208_05630

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_05630.main :=
  OMA.P_arxiv_2208_05630.solution
