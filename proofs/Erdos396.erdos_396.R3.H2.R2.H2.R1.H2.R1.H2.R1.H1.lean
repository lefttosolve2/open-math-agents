import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p _ _
  refine Finset.card_le_card fun j hj => ?_
  rw [Finset.mem_filter] at hj ⊢
  refine ⟨hj.1, ?_⟩
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj.1).1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj1
  rw [Nat.add_sub_cancel_left] at hj
  have hmod : p ^ k * ((n / p ^ k) % p) ≤ n % p ^ (1 + k) := by
    have hdiv : (n % p ^ (1 + k)) % p ^ k + p ^ k * ((n % p ^ (1 + k)) / p ^ k) = n % p ^ (1 + k) :=
      Nat.mod_add_div (n % p ^ (1 + k)) (p ^ k)
    have hquot : (n % p ^ (1 + k)) / p ^ k = (n / p ^ k) % p := by
      conv_lhs => rw [Nat.add_comm 1 k, pow_succ]
      exact Nat.mod_mul_right_div_self n (p ^ k) p
    rw [← hquot]
    exact (Nat.le_add_left _ _).trans_eq hdiv
  calc p ^ (1 + k) = p ^ k * p := by rw [Nat.add_comm 1 k, pow_succ]
    _ ≤ p ^ k * (2 * ((n / p ^ k) % p)) := Nat.mul_le_mul_left _ hj.2
    _ = 2 * (p ^ k * ((n / p ^ k) % p)) := by ring
    _ ≤ 2 * (n % p ^ (1 + k)) := Nat.mul_le_mul_left 2 hmod
