import OMAStatements.S_oeis_a295185
import Mathlib

/-!
Proof of the A295185 inequality a(n) >= A288189(n).

A composite m with sopfr(m) = prime(n) also has prime(n) dividing sopfr(m), so the set defining
a(n) is contained in the set defining A288189(n). The first set is nonempty for n >= 3: with
prime(n) = 2k + 3 (an odd prime >= 5, so k >= 1) the composite 2^k * 3 has sopfr 2k + 3.
Hence the infimum of the larger set is at most that of the smaller one.
-/

namespace OMA.A295185Proof

open OMA.S_oeis_a295185

lemma sopfr_witness (k : ℕ) : sopfr (2 ^ k * 3) = 2 * k + 3 := by
  unfold sopfr
  rw [(Nat.perm_primeFactorsList_mul (by positivity) (by norm_num)).sum_eq, List.sum_append,
    Nat.Prime.primeFactorsList_pow Nat.prime_two, Nat.primeFactorsList_prime Nat.prime_three]
  simp [List.sum_replicate]
  ring

lemma prime_ge (n : ℕ) (hn : 3 ≤ n) : 5 ≤ prime n ∧ (prime n).Prime := by
  unfold prime
  refine ⟨?_, Nat.prime_nth_prime _⟩
  rw [← Nat.nth_prime_two_eq_five]
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)

end OMA.A295185Proof

open OMA.S_oeis_a295185 OMA.A295185Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a295185.main := by
  intro n hn
  obtain ⟨h5, hp⟩ := prime_ge n hn
  obtain ⟨k, hk⟩ : ∃ k, prime n = 2 * k + 3 := by
    rcases hp.eq_two_or_odd' with h | ⟨j, hj⟩
    · omega
    · exact ⟨j - 1, by omega⟩
  have hne : ({m : ℕ | 1 < m ∧ ¬ m.Prime ∧ sopfr m = prime n} : Set ℕ).Nonempty := by
    refine ⟨2 ^ k * 3, ?_, ?_, ?_⟩
    · have : 0 < 2 ^ k := by positivity
      omega
    · have hk1 : 1 ≤ k := by omega
      intro hpr
      have h2 : 2 ∣ 2 ^ k * 3 := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) 3
      rcases hpr.eq_one_or_self_of_dvd 2 h2 with h | h
      · omega
      · have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
        omega
    · rw [sopfr_witness, hk]
  apply csInf_le_csInf (OrderBot.bddBelow _) hne
  rintro m ⟨h1, h2, h3⟩
  exact ⟨h1, h2, h3 ▸ dvd_refl _⟩
