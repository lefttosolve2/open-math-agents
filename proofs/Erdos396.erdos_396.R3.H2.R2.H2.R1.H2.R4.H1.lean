import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R4.H1

Summing the pointwise carry-indicator identity over `Finset.Icc 1 (Nat.log p (2 * n))`.
-/

namespace OMA.Proof_R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4_H1

private lemma carry_indicator (p n j : ℕ) (hp : 0 < p) :
    (2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0 := by
  have hm : 0 < p ^ j := pow_pos hp j
  set m := p ^ j
  have hdiv : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
  have hlt : n % m < m := Nat.mod_lt n hm
  have h2n : 2 * n = m * (2 * (n / m)) + 2 * (n % m) := by linarith
  split_ifs with h
  · have h2n' : 2 * n = m * (2 * (n / m) + 1) + (2 * (n % m) - m) := by
      have h1 : m * (2 * (n / m) + 1) = m * (2 * (n / m)) + m := by ring
      omega
    have hrem : 2 * (n % m) - m < m := by omega
    have hq : (2 * n) / m = 2 * (n / m) + 1 := by
      rw [h2n', Nat.mul_add_div hm, Nat.div_eq_of_lt hrem, add_zero]
    omega
  · have hrem : 2 * (n % m) < m := by omega
    have hq : (2 * n) / m = 2 * (n / m) := by
      rw [h2n, Nat.mul_add_div hm, Nat.div_eq_of_lt hrem, add_zero]
    omega

private lemma main_proof : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4.H1 := by
  intro n p hp
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun j _ => (carry_indicator p n j hp.pos).symm

end OMA.Proof_R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4.H1 :=
  OMA.Proof_R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4_H1.main_proof
