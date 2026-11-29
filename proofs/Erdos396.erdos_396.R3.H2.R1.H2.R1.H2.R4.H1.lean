import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4

open Finset

/-- One digit of the carry count: for `m > 0`, `⌊2n/m⌋ - 2⌊n/m⌋` is `1` exactly when `m ≤ 2 (n mod m)`, else `0`. -/
lemma OMA.two_div_sub_eq (n m : ℕ) (hm : 0 < m) :
    2 * n / m - 2 * (n / m) = if m ≤ 2 * (n % m) then 1 else 0 := by
  have hsplit : 2 * n = 2 * (n % m) + m * (2 * (n / m)) := by
    have := Nat.mod_add_div n m
    linarith
  have hdiv : 2 * n / m = 2 * (n % m) / m + 2 * (n / m) := by
    rw [hsplit, Nat.add_mul_div_left _ _ hm]
  have hlt : 2 * (n % m) < 2 * m := by
    have := Nat.mod_lt n hm; omega
  rw [hdiv, Nat.add_sub_cancel]
  split_ifs with h
  · apply le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm).2 (by omega))
    · exact (Nat.le_div_iff_mul_le hm).2 (by omega)
  · exact Nat.div_eq_of_lt (by omega)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4.H1 := by
  intro n p hp
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [OMA.two_div_sub_eq n (p ^ j) (pow_pos hp.pos j)]
