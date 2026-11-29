import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4
import Mathlib

/-!
# Kummer carry count equals the Legendre floor-difference sum

For each exponent `j ≥ 1`, writing `n = p ^ j * q + r` with `r = n % p ^ j < p ^ j` gives
`(2 * n) / p ^ j - 2 * (n / p ^ j) = (2 * r) / p ^ j`, which is `1` exactly when
`p ^ j ≤ 2 * r` and `0` otherwise. Summing this indicator identity over `j ∈ Ico 1 (2 * n + 1)`
turns the Kummer carry count into the Legendre floor-difference sum.
-/

private lemma term_eq (n p j : ℕ) (hp : p.Prime) :
    (2 * n) / p ^ j - 2 * (n / p ^ j) =
      if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0 := by
  have hd0 : 0 < p ^ j := pow_pos hp.pos j
  set d := p ^ j with hdd
  set q := n / d with hqq
  set r := n % d with hrr
  have hnr : n = d * q + r := by
    rw [hqq, hrr]
    exact (Nat.div_add_mod n d).symm
  have hrd : r < d := by
    rw [hrr]
    exact Nat.mod_lt _ hd0
  have h2n : 2 * n = d * (2 * q) + 2 * r := by
    rw [hnr]
    ring
  have hdiv : (2 * n) / d = 2 * q + (2 * r) / d := by
    rw [h2n]
    exact Nat.mul_add_div hd0 (2 * q) (2 * r)
  have hind : (2 * r) / d = if d ≤ 2 * r then 1 else 0 := by
    by_cases h : d ≤ 2 * r
    · rw [if_pos h]
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    · rw [if_neg h]
      exact Nat.div_eq_of_lt (by omega)
  have hgoal : (2 * n) / d - 2 * (n / d) = if d ≤ 2 * r then 1 else 0 := by
    rw [hdiv, hqq, hind]
    exact Nat.add_sub_cancel_left _ _
  simpa [← hdd, ← hrr] using hgoal

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4.H1 := by
  intro n p hp
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [Finset.mem_Ico] at hj
  exact (term_eq n p j hp).symm
