import OMAStatements.S_arxiv_2208_05630

open OMA.S_arxiv_2208_05630

namespace OMA.P_arxiv_2208_05630
end OMA.P_arxiv_2208_05630

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_05630.main := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have : NeZero n := ⟨hn0⟩
  rw [Nat.card_sigma]
  refine Finset.sum_congr rfl fun step _ => ?_
  have h := AddSubgroup.card_mul_index (AddSubgroup.zmultiples (((step.val + 1 : ℕ)) : ZMod n))
  rw [Nat.card_zmultiples, ZMod.addOrderOf_coe _ hn0, Nat.card_eq_fintype_card, ZMod.card] at h
  have hg : n.gcd (step.val + 1) ∣ n := Nat.gcd_dvd_left _ _
  have hpos : 0 < n / n.gcd (step.val + 1) :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hg) (Nat.gcd_pos_of_pos_left _ (by omega))
  have h2 : n / n.gcd (step.val + 1) * n.gcd (step.val + 1) = n := Nat.div_mul_cancel hg
  have h3 := Nat.eq_of_mul_eq_mul_left hpos (h.trans h2.symm)
  rw [Nat.gcd_comm]
  exact h3
