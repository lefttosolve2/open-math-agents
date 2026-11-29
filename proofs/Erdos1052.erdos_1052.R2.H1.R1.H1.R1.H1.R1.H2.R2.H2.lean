import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H2_R2
import Mathlib

/-! `p ≡ 3 (mod 4)` and `e` odd give `p ^ e ≡ 3 (mod 4)`, so `4 ∣ 1 + p ^ e`. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H2_R2.H2 := by
  intro p e _ _ h4 he
  obtain ⟨k, rfl⟩ := he
  have hm : (1 + p ^ (2 * k + 1)) % 4 = 0 := by
    have h2 : p ^ 2 % 4 = 1 := by rw [Nat.pow_mod, h4]
    rw [Nat.add_mod, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, h2, h4]
    norm_num
  have hd : 2 ^ 2 ∣ 1 + p ^ (2 * k + 1) := Nat.dvd_of_mod_eq_zero (by simpa using hm)
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).1 hd
