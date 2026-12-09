import OMAReductions.R_TwinPrimes_twin_primes_R3

-- Proof of TwinPrimes.twin_primes.R3.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `TwinPrimes.twin_primes.R3.H1`

Proves:
1. Every twin prime pair `(p, p + 2)` with `5 ≤ p` satisfies `p % 6 = 5` (since `p % 2 = 1`
   and neither `p` nor `p + 2` is divisible by `3`).
2. Exact equivalence `{p : ℕ | Prime p ∧ Prime (p + 2)}.Infinite ↔ ∀ N, ∃ k ≥ N, Nat.Prime (6 * k - 1) ∧ Nat.Prime (6 * k + 1)`.
-/

namespace OMA.P_TwinPrimes_twin_primes_R3_H1

lemma twin_prime_mod_six {p : ℕ} (hp5 : 5 ≤ p) (hp : Nat.Prime p) (hp2 : Nat.Prime (p + 2)) :
    p % 6 = 5 := by
  have h2 : p % 2 ≠ 0 := by
    intro h
    have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases (Nat.dvd_prime hp).mp hd with h1 | h2eq <;> omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases (Nat.dvd_prime hp).mp hd with h1 | h3eq <;> omega
  have h3p2 : (p + 2) % 3 ≠ 0 := by
    intro h
    have hd : 3 ∣ (p + 2) := Nat.dvd_of_mod_eq_zero h
    rcases (Nat.dvd_prime hp2).mp hd with h1 | h3eq <;> omega
  have hlt6 : p % 6 < 6 := Nat.mod_lt p (by omega)
  have hdiv6 : p = 6 * (p / 6) + p % 6 := (Nat.div_add_mod p 6).symm
  interval_cases hr : p % 6 <;> omega

lemma infinite_iff_six_k :
    {p : ℕ | Prime p ∧ Prime (p + 2)}.Infinite ↔
      ∀ N : ℕ, ∃ k ≥ N, Nat.Prime (6 * k - 1) ∧ Nat.Prime (6 * k + 1) := by
  rw [Set.infinite_iff_exists_gt]
  constructor
  · intro hinf N
    obtain ⟨p, ⟨hp, hp2⟩, hpgt⟩ := hinf (max (6 * N) 5)
    have hnp : Nat.Prime p := Nat.prime_iff.mpr hp
    have hnp2 : Nat.Prime (p + 2) := Nat.prime_iff.mpr hp2
    have hmod : p % 6 = 5 := twin_prime_mod_six (by omega) hnp hnp2
    refine ⟨(p + 1) / 6, by omega, ?_, ?_⟩
    · have heq : 6 * ((p + 1) / 6) - 1 = p := by omega
      rwa [heq]
    · have heq : 6 * ((p + 1) / 6) + 1 = p + 2 := by omega
      rwa [heq]
  · intro hsix a
    obtain ⟨k, hk, h1, h2⟩ := hsix (a + 1)
    refine ⟨6 * k - 1, ⟨Nat.prime_iff.mp h1, ?_⟩, by omega⟩
    have heq : 6 * k - 1 + 2 = 6 * k + 1 := by omega
    rw [heq]
    exact Nat.prime_iff.mp h2

end OMA.P_TwinPrimes_twin_primes_R3_H1

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R3.H1 :=
  ⟨fun _ h5 hp hp2 => OMA.P_TwinPrimes_twin_primes_R3_H1.twin_prime_mod_six h5 hp hp2,
   OMA.P_TwinPrimes_twin_primes_R3_H1.infinite_iff_six_k⟩
