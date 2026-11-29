import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1_H2_R2.H1 := by
  intro p e hp hp2 h
  have hnot (hmod : p % 4 = 0 ∨ p % 4 = 2) : False := by
    have h2 : 2 ∣ p := by
      rcases hmod with h0 | h2
      · exact dvd_trans (by decide : 2 ∣ 4) (Nat.dvd_of_mod_eq_zero h0)
      · have hdiv := (Nat.mod_add_div p 4).symm
        rw [h2] at hdiv
        refine ⟨2 * (p / 4) + 1, ?_⟩
        calc
          p = 2 + 4 * (p / 4) := hdiv
          _ = 2 + (2 * 2) * (p / 4) := by rw [show (4 : ℕ) = 2 * 2 by decide]
          _ = 2 + 2 * (2 * (p / 4)) := by rw [Nat.mul_assoc]
          _ = 2 * (2 * (p / 4) + 1) := by
              rw [Nat.add_comm, ← Nat.mul_one 2, ← Nat.mul_add]
    exact (Nat.odd_iff_not_even.mp (hp.odd_of_ne_two hp2)) (Nat.even_iff_two_dvd.mpr h2)
  have hsq : (p : ZMod 4) ^ 2 = 1 := by
    rw [← ZMod.natCast_mod]
    generalize hmodp : p % 4 = r
    have hr : r < 4 := by simpa [hmodp] using Nat.mod_lt p (by decide : 0 < 4)
    interval_cases r
    · exact False.elim (hnot (Or.inl hmodp))
    · rw [hmodp]; decide
    · exact False.elim (hnot (Or.inr hmodp))
    · rw [hmodp]; decide
  have hmod : (1 + p ^ e) % 4 = 2 := by
    have hcast : ((1 + p ^ e : ℕ) : ZMod 4) = 2 := by
      rcases h with he | hp1
      · obtain ⟨k, hk⟩ := he
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, hk, Nat.two_mul, pow_mul, hsq, one_pow]
        decide
      · have hpcast : (p : ZMod 4) = 1 := by
          rw [ZMod.natCast_eq_natCast_iff', hp1, Nat.mod_eq_of_lt (by decide : 1 < 4)]
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, hpcast, one_pow]
        decide
    rw [ZMod.natCast_eq_natCast_iff'] at hcast
    simpa [Nat.mod_eq_of_lt (by decide : 2 < 4)] using hcast
  have hn : 1 + p ^ e = 2 * (1 + 2 * ((1 + p ^ e) / 4)) := by
    have hdiv := (Nat.mod_add_div (1 + p ^ e) 4).symm
    rw [hmod] at hdiv
    calc
      1 + p ^ e = 4 * ((1 + p ^ e) / 4) + 2 := by rw [Nat.add_comm]; exact hdiv
      _ = 2 * (2 * ((1 + p ^ e) / 4)) + 2 := by
          rw [show (4 : ℕ) = 2 * 2 by decide, Nat.mul_assoc]
      _ = 2 * (2 * ((1 + p ^ e) / 4) + 1) := by rw [← Nat.mul_one 2, ← Nat.mul_add]
      _ = 2 * (1 + 2 * ((1 + p ^ e) / 4)) := by rw [Nat.add_comm]
  have hodd : ¬ 2 ∣ 1 + 2 * ((1 + p ^ e) / 4) := by
    intro hdvd
    have hzero : (1 + 2 * ((1 + p ^ e) / 4)) % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hone : (1 + 2 * ((1 + p ^ e) / 4)) % 2 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.zero_add,
        Nat.mod_mod, Nat.mod_eq_of_lt (by decide : 1 < 2)]
    omega
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.factorization_def _ Nat.prime_two, hn, padicValNat.mul (by decide) (by omega),
    padicValNat_self, padicValNat.eq_zero_of_not_dvd hodd]
  simp
