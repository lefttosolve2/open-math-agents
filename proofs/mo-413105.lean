import OMAStatements.S_mo_413105
import Mathlib

/-!
A number whose only prime factor is p is a power of p. Part 1: n = 2^a, n + 1 = 3^b. Powers
of 3 are 1, 3, 9, 27 mod 80, and for a at least 4, 2^a is 16, 32, 64, 48 mod 80, so
2^a + 1 is never a power of 3; hence a is at most 3, and only n = 2, 8 work.
Part 2: n = 3^a, n + 1 = 2^b. Powers of 3 are 1, 3 mod 8, so 8 does not divide n + 1,
hence b is at most 2 and n = 3. Part 3: parity, by omega.
-/

theorem OMA.solution : type_of% @OMA.S_mo_413105.main := by
  have hpow {n p : ℕ} (hn : n ≠ 0) (h : n.primeFactors = {p}) : ∃ k, n = p ^ k :=
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn fun hd hdn =>
      Finset.mem_singleton.1 (h ▸ Nat.mem_primeFactors.2 ⟨hd, hdn, hn⟩)⟩
  have h3 : ∀ b : ℕ, 3 ^ b % 80 = 1 ∨ 3 ^ b % 80 = 3 ∨ 3 ^ b % 80 = 9 ∨ 3 ^ b % 80 = 27 := by
    intro b
    induction b with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      omega
  have h2 : ∀ s : ℕ, 2 ^ (s + 4) % 80 = 16 ∨ 2 ^ (s + 4) % 80 = 32 ∨
      2 ^ (s + 4) % 80 = 64 ∨ 2 ^ (s + 4) % 80 = 48 := by
    intro s
    induction s with
    | zero => norm_num
    | succ k ih =>
      rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ]
      omega
  refine ⟨?_, ?_, ?_⟩
  · ext n
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hn, ha, hb⟩
      obtain ⟨a, ea⟩ := hpow (by omega) ha
      obtain ⟨b, eb⟩ := hpow (by omega) hb
      have r3 := h3 b
      rw [← eb] at r3
      by_cases h : a < 4
      · interval_cases a <;> norm_num at ea <;> omega
      · have r2 := h2 (a - 4)
        rw [show a - 4 + 4 = a by omega, ← ea] at r2
        omega
    · rintro (rfl | rfl)
      · exact ⟨by decide, Nat.prime_two.primeFactors, Nat.prime_three.primeFactors⟩
      · exact ⟨by decide,
          (Nat.primeFactors_prime_pow (by decide) Nat.prime_two : (2^3 : ℕ).primeFactors = _),
          (Nat.primeFactors_prime_pow (by decide) Nat.prime_three : (3^2 : ℕ).primeFactors = _)⟩
  · ext n
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hn, ha, hb⟩
      obtain ⟨a, ea⟩ := hpow (by omega) ha
      obtain ⟨b, eb⟩ := hpow (by omega) hb
      have r3 := h3 a
      rw [← ea] at r3
      by_cases h : b < 3
      · interval_cases b <;> norm_num at eb <;> omega
      · have r : 8 ∣ n + 1 := by
          rw [eb]
          exact pow_dvd_pow 2 (by omega : 3 ≤ b)
        omega
    · rintro rfl
      exact ⟨by decide, Nat.prime_three.primeFactors,
        (Nat.primeFactors_prime_pow (by decide) Nat.prime_two : (2^2 : ℕ).primeFactors = _)⟩
  · intro n hn
    simp only [Nat.mem_primeFactors, Nat.prime_two, true_and]
    omega
