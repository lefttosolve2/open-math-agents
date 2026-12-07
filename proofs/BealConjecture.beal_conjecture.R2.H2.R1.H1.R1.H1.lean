import OMAReductions.R_BealConjecture_beal_conjecture_R2_H2_R1_H1_R1
import Mathlib.Tactic

/-!
# Proof of R2.H2.R1.H1.R1.H1: Sharp 2-Adic Mod-8 and Mod-16 Obstructions for `2^k + b^p = c^r`

Proves `OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H1_R1.H1` completely from scratch with
zero `sorry`.
-/

namespace OMA.Proof_R2_H2_R1_H1_R1_H1

lemma odd_fourth_mod16 {n : ℕ} (hn : n % 2 = 1) : n ^ 4 % 16 = 1 := by
  obtain ⟨k, rfl⟩ := Nat.odd_iff.mpr hn
  have h1 : (2 * k + 1) ^ 4 = 16 * (k ^ 4 + 2 * k ^ 3 + k ^ 2) + 8 * (k * (k + 1)) + 1 := by ring
  have hev : 2 ∣ k * (k + 1) := by
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨r * (r + r + 1), by ring⟩
    · exact ⟨(2 * r + 1) * (r + 1), by ring⟩
  obtain ⟨m, hm⟩ := hev; rw [h1, hm]; omega

lemma odd_pow_odd_mod8 {a x : ℕ} (ha : a % 2 = 1) (hx : Odd x) : a ^ x % 8 = a % 8 := by
  obtain ⟨m, rfl⟩ := hx
  have hsq : a ^ 2 % 8 = 1 := by
    obtain ⟨k, rfl⟩ := Nat.odd_iff.mpr ha
    have h1 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    have hev : 2 ∣ k * (k + 1) := by
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨r * (r + r + 1), by ring⟩
      · exact ⟨(2 * r + 1) * (r + 1), by ring⟩
    obtain ⟨t, ht⟩ := hev; rw [h1, ht]; omega
  have hpow : ∀ n : ℕ, (a ^ 2) ^ n % 8 = 1 := by
    intro n; induction n with
    | zero => simp
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih, hsq]
  rw [pow_succ, pow_mul, Nat.mul_mod, hpow m, one_mul]
  exact Nat.mod_mod a 8

end OMA.Proof_R2_H2_R1_H1_R1_H1

open OMA.Proof_R2_H2_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H1_R1.H1 := by
  intro b c p r k hb hc _hbc hpr hp hr hk hkr heq
  have h8k : 8 ∣ 2 ^ k := (show 8 = 2 ^ 3 by norm_num) ▸ pow_dvd_pow 2 (by omega)
  have h2k8 : 2 ^ k % 8 = 0 := Nat.mod_eq_zero_of_dvd h8k
  have hmod8_eq : b ^ p % 8 = c ^ r % 8 := by
    have h := congrArg (· % 8) heq
    rw [Nat.add_mod, h2k8, zero_add, Nat.mod_mod] at h
    exact h
  have hmod16_eq : 4 ≤ k → b ^ p % 16 = c ^ r % 16 := by
    intro hk4
    have h16k : 16 ∣ 2 ^ k := (show 16 = 2 ^ 4 by norm_num) ▸ pow_dvd_pow 2 hk4
    have h2k16 : 2 ^ k % 16 = 0 := Nat.mod_eq_zero_of_dvd h16k
    have h := congrArg (· % 16) heq
    rw [Nat.add_mod, h2k16, zero_add, Nat.mod_mod] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · intro hp4; subst hp4
    rcases hr with rfl | ⟨hrp, hr2⟩
    · exact absurd hpr (by decide)
    · have hr_odd : Odd r := hrp.odd_of_ne_two (by omega)
      have hb16 : b ^ 4 % 16 = 1 := odd_fourth_mod16 hb
      have hb8 : b ^ 4 % 8 = 1 := by omega
      have hc8 : c ^ r % 8 = c % 8 := odd_pow_odd_mod8 hc hr_odd
      refine ⟨hrp, hr2, by omega, fun hk4 => ?_⟩
      have := hmod16_eq hk4; omega
  · intro hr4; subst hr4
    rcases hp with rfl | ⟨hpp, hp2⟩
    · exact absurd hpr (by decide)
    · have hp_odd : Odd p := hpp.odd_of_ne_two (by omega)
      have hk2 : k % 2 = 1 := by rcases hkr with h | h <;> omega
      have hc16 : c ^ 4 % 16 = 1 := odd_fourth_mod16 hc
      have hc8 : c ^ 4 % 8 = 1 := by omega
      have hb8 : b ^ p % 8 = b % 8 := odd_pow_odd_mod8 hb hp_odd
      refine ⟨hpp, hp2, hk2, by omega, fun hk4 => ?_⟩
      have := hmod16_eq hk4; omega
  · intro hpo hro
    have hb8 : b ^ p % 8 = b % 8 := odd_pow_odd_mod8 hb hpo
    have hc8 : c ^ r % 8 = c % 8 := odd_pow_odd_mod8 hc hro
    omega
