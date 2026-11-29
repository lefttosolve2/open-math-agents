import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R2
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R2.H2.R2.H2`

Given a prime divisor `p ∣ N` with `r = N / p` prime and quadratic window inequalities
`(2c - 1) * N ≤ 2c * p ^ 2` and `(2c + 1) * p ^ 2 ≤ 2c * N`, substituting `N = p * r` and
canceling `p > 0` yields `(2c - 1) * r ≤ 2c * p` and `(2c + 1) * p ≤ 2c * r`, which implies
all four balanced-semiprime sector inequalities.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R2.H2 := by
  intro c N p hc hp hr hdvd hlo hhi
  set r := N / p
  have hpr_eq : p * r = N := Nat.mul_div_cancel' hdvd
  have hp_pos : 0 < p := hp.pos
  have hlin1 : (2 * c - 1) * r ≤ 2 * c * p := by
    apply Nat.le_of_mul_le_mul_left _ hp_pos
    calc p * ((2 * c - 1) * r) = (2 * c - 1) * (p * r) := by ring
      _ = (2 * c - 1) * N := by rw [hpr_eq]
      _ ≤ 2 * c * p ^ 2 := hlo
      _ = p * (2 * c * p) := by ring
  have hlin2 : (2 * c + 1) * p ≤ 2 * c * r := by
    apply Nat.le_of_mul_le_mul_left _ hp_pos
    calc p * ((2 * c + 1) * p) = (2 * c + 1) * p ^ 2 := by ring
      _ ≤ 2 * c * N := hhi
      _ = 2 * c * (p * r) := by rw [hpr_eq]
      _ = p * (2 * c * r) := by ring
  have hpr : p < r := by nlinarith
  have hsub : c * (r - p) + c * p = c * r := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hpr)]
  have h2c : (2 * c - 1) + 1 = 2 * c := by omega
  have hr_eq : (2 * c - 1) * r + r = 2 * c * r := by
    calc (2 * c - 1) * r + r = ((2 * c - 1) + 1) * r := by ring
      _ = 2 * c * r := by rw [h2c]
  have h1 : p ≤ 2 * (c * (r - p)) := by nlinarith
  have h2 : 2 * (c * (r - p)) ≤ r := by nlinarith
  have h3 : c * (r - p) < p := by
    by_cases hc1 : c = 1
    · subst hc1
      have hne : r ≠ 2 * p := by
        intro heq
        have hpd : p ∣ r := ⟨2, by rw [heq, mul_comm]⟩
        have hpeq := (Nat.prime_dvd_prime_iff_eq hp hr).mp hpd
        omega
      omega
    · have hsub2 : (2 * c - 1) * (r - p) + (2 * c - 1) * p = (2 * c - 1) * r := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hpr)]
      have hp_eq : (2 * c - 1) * p + p = 2 * c * p := by
        calc (2 * c - 1) * p + p = ((2 * c - 1) + 1) * p := by ring
          _ = 2 * c * p := by rw [h2c]
      have hle : (2 * c - 1) * (r - p) ≤ p := by nlinarith
      have hstrict : c * (r - p) < (2 * c - 1) * (r - p) :=
        Nat.mul_lt_mul_of_pos_right (by omega : c < 2 * c - 1) (by omega)
      omega
  exact ⟨hpr_eq, hpr, h3, h1, h2⟩

