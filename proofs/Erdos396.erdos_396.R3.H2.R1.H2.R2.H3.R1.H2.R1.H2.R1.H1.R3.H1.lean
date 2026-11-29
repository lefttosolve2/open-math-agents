import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R3.H1 := by
  intro n p r hp hdig
  refine ⟨r + 1, by omega, ?_⟩
  have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
  have hpr1 : p ^ (r + 1) = p ^ r * p := pow_succ p r
  have h1 : n = p ^ (r + 1) * ((n / p ^ r) / p) + (p ^ r * ((n / p ^ r) % p) + n % p ^ r) := by
    calc n = p ^ r * (n / p ^ r) + n % p ^ r := (Nat.div_add_mod n (p ^ r)).symm
      _ = p ^ r * (p * ((n / p ^ r) / p) + (n / p ^ r) % p) + n % p ^ r := by
          rw [Nat.div_add_mod (n / p ^ r) p]
      _ = _ := by rw [hpr1]; ring
  have hlt : p ^ r * ((n / p ^ r) % p) + n % p ^ r < p ^ (r + 1) := by
    have ha := Nat.mod_lt n hpr_pos
    have hb : (n / p ^ r) % p + 1 ≤ p := Nat.mod_lt (n / p ^ r) hp.pos
    have hmul := Nat.mul_le_mul_left (p ^ r) hb
    rw [Nat.mul_add, mul_one] at hmul
    rw [hpr1]; omega
  have hmod_eq : n % p ^ (r + 1) = p ^ r * ((n / p ^ r) % p) + n % p ^ r := by
    conv_lhs => rw [h1]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  calc p ^ (r + 1) = p ^ r * p := hpr1
    _ ≤ p ^ r * (2 * ((n / p ^ r) % p)) := Nat.mul_le_mul_left (p ^ r) hdig
    _ = 2 * (p ^ r * ((n / p ^ r) % p)) := by ring
    _ ≤ 2 * (p ^ r * ((n / p ^ r) % p) + n % p ^ r) := Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)
    _ = 2 * (n % p ^ (r + 1)) := by rw [hmod_eq]
