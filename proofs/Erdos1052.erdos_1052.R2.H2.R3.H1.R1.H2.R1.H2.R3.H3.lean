import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R3
import Mathlib

namespace OMAE1052TwoMod4

theorem fac2_pow2 : ∀ a : ℕ, 1 ≤ a → (1 + 2 ^ a).factorization 2 = 0 ∧ Odd (2 ^ a + 1) := by
  intro a ha
  obtain ⟨k, hk⟩ := dvd_pow_self 2 (by omega : a ≠ 0)
  exact ⟨Nat.factorization_eq_zero_of_not_dvd (by omega), Nat.odd_iff.mpr (by omega)⟩

theorem fac2_ge2 : ∀ p e : ℕ, p.Prime → p ≠ 2 → p % 4 = 3 → Odd e → 2 ≤ (1 + p ^ e).factorization 2 := by
  intro p e _ _ hp4 ho
  have h1 := ho.nat_add_dvd_pow_add_pow p 1
  rw [one_pow, add_comm (p ^ e) 1] at h1
  have h4p : (2 : ℕ) ^ 2 ∣ p + 1 := ⟨(p + 1) / 4, by omega⟩
  have h4 : (2 : ℕ) ^ 2 ∣ 1 + p ^ e := h4p.trans h1
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h4

theorem fac2_eq1 : ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1 := by
  intro p e hp hp2 hcase
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hmod4 : p ^ e % 4 = 1 := by
    rcases hcase with ⟨k, rfl⟩ | hp4
    · rw [← two_mul, pow_mul]
      have hsq : p ^ 2 % 4 = 1 := by
        have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases this with h | h <;> rw [pow_two, Nat.mul_mod, h]
      have hpow : ∀ m : ℕ, (p ^ 2) ^ m % 4 = 1 := fun m => by
        induction m with
        | zero => norm_num
        | succ m ih => rw [pow_succ, Nat.mul_mod, ih, hsq]
      exact hpow k
    · induction e with
      | zero => norm_num
      | succ e ih => rw [pow_succ, Nat.mul_mod, ih, hp4]
  have hge1 : 1 ≤ (1 + p ^ e).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp ⟨(1 + p ^ e) / 2, by omega⟩
  have hlt2 : ¬ 2 ≤ (1 + p ^ e).factorization 2 := fun h => by
    obtain ⟨m, hm⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr h
    omega
  omega

theorem min_pr_bound : ∀ a p r : ℕ, 1 ≤ a → p.Prime → r.Prime → p ≠ r →
    p * r ∣ 2 ^ a + 1 → 3 ≤ min p r ∧ (min p r) ^ 2 < 2 ^ a + 1 := by
  intro a p r ha hp hr hne hdvd
  obtain ⟨k, hk⟩ := dvd_pow_self 2 (by omega : a ≠ 0)
  have hp2 : p ≠ 2 := fun h => by
    subst h; obtain ⟨m, hm⟩ := (dvd_mul_right 2 r).trans hdvd; omega
  have hr2 : r ≠ 2 := fun h => by
    subst h; obtain ⟨m, hm⟩ := (dvd_mul_left 2 p).trans hdvd; omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hle : p * r ≤ 2 ^ a + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd
  refine ⟨le_min hp3 hr3, ?_⟩
  rcases le_total p r with hpr | hrp
  · rw [min_eq_left hpr, pow_two]
    have : p * p < p * r := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne hpr hne) hp.pos
    omega
  · rw [min_eq_right hrp, pow_two]
    have : r * r < p * r := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hrp hne.symm) hr.pos
    omega

end OMAE1052TwoMod4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R3.H3 :=
  OMAE1052TwoMod4.min_pr_bound
