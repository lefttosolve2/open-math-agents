import OMAReductions.R_oeis_a372707_R1_H2_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.FieldTheory.Finite.Basic

namespace A372707EvenFamily

open OMA.R_oeis_a372707_R1_H2_R1

private theorem residue (p : ℕ) (h : p % 1430 = 773) :
    2 ^ (11 * p) ≡ 2 * p + 2048 [MOD 11] := by
  have h10 : p % 10 = 3 := by
    rw [← Nat.mod_mod_of_dvd p (by decide : 10 ∣ 1430), h]
  have h11 : p % 11 = 3 := by
    rw [← Nat.mod_mod_of_dvd p (by decide : 11 ∣ 1430), h]
  have hbase : 2 ^ p ≡ 8 [MOD 11] := by
    have hp : p = 3 + 10 * (p / 10) := by omega
    calc
      2 ^ p = 2 ^ 3 * (2 ^ 10) ^ (p / 10) := by conv_lhs => rw [hp, pow_add, pow_mul]
      _ ≡ 8 [MOD 11] := by
        simpa using (((by decide : 2 ^ 10 ≡ 1 [MOD 11]).pow (p / 10)).mul_left 8)
  have hp11 : p ≡ 3 [MOD 11] := h11
  calc
    2 ^ (11 * p) = (2 ^ 11) ^ p := pow_mul 2 11 p
    _ ≡ 2 ^ p [MOD 11] := (by decide : 2 ^ 11 ≡ 2 [MOD 11]).pow p
    _ ≡ 8 [MOD 11] := hbase
    _ ≡ 2 * 3 + 2048 [MOD 11] := by decide
    _ ≡ 2 * p + 2048 [MOD 11] := ((hp11.symm.mul_left 2).add_right 2048)

private theorem for_prime (p : ℕ) (hp : p.Prime) (hlarge : 228 < p)
    (h : p % 1430 = 773) :
    (∃ x : ℕ, 1 ≤ x ∧ 2 ^ x % x = 2 * p + 2048) ∧
    (∀ k : ℕ, 2 * p + 2048 ≠ 2 ^ k) ∧
    (¬ ∃ q : ℕ, q.Prime ∧ q % 20 = 3 ∧ 23 ≤ q ∧ 2 * p + 2048 = 2 * q + 32) := by
  have hcop := (Nat.coprime_primes (by decide : Nat.Prime 11) hp).2 (by omega)
  refine ⟨⟨11 * p, by omega, OMA.R_oeis_a372707_R1.core 11 p _ hp hcop
    (residue p h) ?_ (by omega)⟩, ?_, ?_⟩
  · change 2048 % p = (2 * p + 2048) % p
    simp [Nat.add_mod, Nat.mul_mod]
  · intro k hpow
    have hp2 : p % 2 = 1 := by
      rw [← Nat.mod_mod_of_dvd p (by decide : 2 ∣ 1430), h]
    have hk : 2 ≤ k := by
      by_contra! hsmall
      interval_cases k <;> norm_num at hpow <;> omega
    have hd : 4 ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk
    have hz := Nat.mod_eq_zero_of_dvd hd
    omega
  · rintro ⟨q, hq, _, _, hqeq⟩
    have hp13 : p % 13 = 6 := by
      rw [← Nat.mod_mod_of_dvd p (by decide : 13 ∣ 1430), h]
    have hdiv : 13 ∣ q := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    rcases (Nat.dvd_prime hq).1 hdiv with hbad | hbad <;> omega

end A372707EvenFamily

theorem OMA.solution : OMA.R_oeis_a372707_R1_H2_R1.H1 := by
  constructor
  · rintro m ⟨p, hp, hlarge, h, rfl⟩
    exact A372707EvenFamily.for_prime p hp hlarge h
  · intro N
    obtain ⟨p, hlarge, hp, hm⟩ := Nat.forall_exists_prime_gt_and_modEq (max N 228)
      (q := 1430) (a := 773) (by decide) (by decide)
    exact ⟨2 * p + 2048, by omega, p, hp, by omega, hm, rfl⟩
