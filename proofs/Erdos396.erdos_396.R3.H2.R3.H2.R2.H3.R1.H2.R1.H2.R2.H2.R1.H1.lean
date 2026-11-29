import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R1_H2_R2_H2_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R1.H2.R1.H2.R2.H2.R1.H1

Credit: @DPS0340
-/

namespace W20P_Erdos396_R3H2R3H2R2H3R1H2R1H2R2H2R1H1

open scoped BigOperators

private lemma carry_indicator (p n j : ℕ) (hp : 0 < p) :
    (2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0 := by
  have hpos : 0 < p ^ j := pow_pos hp j
  set d := p ^ j
  have hdiv : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
  have h2n : 2 * n = d * (2 * (n / d)) + 2 * (n % d) := by
    conv_lhs => rw [hdiv]
    ring
  have hq : (2 * n) / d = 2 * (n / d) + (2 * (n % d)) / d := by
    rw [h2n, Nat.mul_add_div hpos]
  have hlt : n % d < d := Nat.mod_lt n hpos
  rw [hq]
  split_ifs with h
  · have : (2 * (n % d)) / d = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    omega
  · have : (2 * (n % d)) / d = 0 := Nat.div_eq_of_lt (by omega)
    omega

theorem sol : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro p X hp
  have hsum : ∑ j ∈ Finset.Ico 1 (2 * X + 1), ((2 * X) / p ^ j - 2 * (X / p ^ j)) =
      ((Finset.Ico 1 (2 * X + 1)).filter fun j => p ^ j ≤ 2 * (X % p ^ j)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => carry_indicator p X j hp.pos
  rw [hsum]
  conv_lhs =>
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' (b := 2 * X + 1) hp (by have := Nat.log_le_self p (X + X); omega)]
  refine Finset.card_le_card fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_Ico] at hj ⊢
  omega

end W20P_Erdos396_R3H2R3H2R2H3R1H2R1H2R2H2R1H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R1_H2_R2_H2_R1.H1 :=
  W20P_Erdos396_R3H2R3H2R2H3R1H2R1H2R2H2R1H1.sol
