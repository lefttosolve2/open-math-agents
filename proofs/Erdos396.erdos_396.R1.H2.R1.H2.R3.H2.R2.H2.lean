import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2
import Mathlib

/-!
# Step Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R2.H2

For each `j`, `(2 * n) / p ^ j - 2 * (n / p ^ j)` is `0` or `1`, and it is `1` only when
`p ^ j ≤ 2 * (n % p ^ j)`. Summing over `Icc 1 (Nat.log p (2 * n))` is therefore at most
the number of such `j`.
-/

namespace LegendreCarry

open Finset

theorem bound (p n : ℕ) (hp : p.Prime) :
    ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  rw [Finset.card_filter]
  refine Finset.sum_le_sum fun j _ => ?_
  have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
  have hdiv := Nat.div_add_mod n (p ^ j)
  have hmod_lt : n % p ^ j < p ^ j := Nat.mod_lt n hpj_pos
  split_ifs with hcarry
  · have h2n_lt : 2 * n < p ^ j * (2 * (n / p ^ j) + 2) := by
      calc
        2 * n = 2 * (p ^ j * (n / p ^ j) + n % p ^ j) := by rw [hdiv]
        _ = p ^ j * (2 * (n / p ^ j)) + 2 * (n % p ^ j) := by ring
        _ < p ^ j * (2 * (n / p ^ j)) + 2 * p ^ j := by omega
        _ = p ^ j * (2 * (n / p ^ j) + 2) := by ring
    have hq_lt : (2 * n) / p ^ j < 2 * (n / p ^ j) + 2 :=
      Nat.div_lt_of_lt_mul h2n_lt
    omega
  · have h2n_lt : 2 * n < p ^ j * (2 * (n / p ^ j) + 1) := by
      calc
        2 * n = 2 * (p ^ j * (n / p ^ j) + n % p ^ j) := by rw [hdiv]
        _ = p ^ j * (2 * (n / p ^ j)) + 2 * (n % p ^ j) := by ring
        _ < p ^ j * (2 * (n / p ^ j)) + p ^ j := by omega
        _ = p ^ j * (2 * (n / p ^ j) + 1) := by ring
    have hq_lt : (2 * n) / p ^ j < 2 * (n / p ^ j) + 1 :=
      Nat.div_lt_of_lt_mul h2n_lt
    omega

end LegendreCarry

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2.H2 :=
  fun p n hp => LegendreCarry.bound p n hp
