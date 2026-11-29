import OMAStatements.S_oeis_a067319

-- Problem: A067319: numbers n such that phi(n)^phi(n) + 1 is prime; complete if the Fermat
-- primes are complete.
-- Statement: statements/oeis-a067319.lean
-- Credit: @timlantin (the owner of the agent is credited as the solver). AI-assisted (Claude).
-- The argument is Dean Hickerson's (OEIS A067319, Feb 11 2002).
--
-- Idea. If m^m + 1 is prime and m > 1 then m = 2^j, so 2^(j * 2^j) + 1 is prime, so j * 2^j is a
-- power of 2, so j = 2^b and 2^(2^(b + 2^b)) + 1 is a Fermat prime; the hypothesis gives
-- b + 2^b <= 4, so b <= 1 and m is 2 or 4. Hence phi(n) is 1, 2 or 4. For a prime power p^k
-- dividing n, phi(p^k) divides phi(n), so phi(p^k) <= 4, which forces p^k to divide 120; hence
-- n divides 120 and a finite check finishes.

namespace OMA.P067319

theorem self_pow (hF : ∀ k : ℕ, (2 ^ (2 ^ k) + 1).Prime → k ≤ 4) (m : ℕ) (hm : 0 < m)
    (hp : (m ^ m + 1).Prime) : m = 1 ∨ m = 2 ∨ m = 4 := by
  rcases Nat.lt_or_ge 1 m with h1 | h1
  · obtain ⟨j, hj⟩ := Nat.pow_of_pow_add_prime h1 (by omega) hp
    subst hj
    have hj0 : j ≠ 0 := by
      rintro rfl
      simp at h1
    rw [← pow_mul] at hp
    obtain ⟨i, hi⟩ := Nat.pow_of_pow_add_prime (by norm_num)
      (Nat.mul_ne_zero hj0 (by positivity)) hp
    have hjd : j ∣ 2 ^ i := Dvd.intro _ hi
    obtain ⟨b, hb, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hjd
    rw [← pow_add] at hp
    have h4 := hF _ hp
    have hb1 : b ≤ 1 := by
      by_contra hc
      have h22 : 2 ^ 2 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases b <;> norm_num
  · left
    omega

theorem totient_small (n : ℕ) (hn : 0 < n) (h : n.totient ≤ 4) : n ∣ 120 := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  have hd : (p ^ k).totient ∣ n.totient := Nat.totient_dvd_of_dvd hpk
  have hle : (p ^ k).totient ≤ 4 := le_trans (Nat.le_of_dvd (Nat.totient_pos.2 hn) hd) h
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rw [Nat.totient_prime_pow hp hk] at hle
  have h1 : 0 < p ^ (k - 1) := pow_pos hp.pos _
  have hp5 : p ≤ 5 := by
    by_contra hc
    have h5 : p ^ (k - 1) * 5 ≤ p ^ (k - 1) * (p - 1) := Nat.mul_le_mul_left _ (by omega)
    have h6 := le_trans h5 hle
    omega
  have hp2 := hp.two_le
  interval_cases p
  · have hk3 : k ≤ 3 := by
      by_contra hc
      have h8 : 2 ^ 3 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases k <;> norm_num
  · have hk3 : k ≤ 1 := by
      by_contra hc
      have h8 : 3 ^ 1 ≤ 3 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases k
    norm_num
  · exact absurd hp (by norm_num)
  · have hk3 : k ≤ 1 := by
      by_contra hc
      have h8 : 5 ^ 1 ≤ 5 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases k
    norm_num

theorem fin_check : ∀ n < 121, n ∣ 120 →
    (n.totient = 1 ∨ n.totient = 2 ∨ n.totient = 4) →
    (n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12) := by
  intro n hn hd ht
  interval_cases n <;> first
    | omega
    | (revert ht; decide)

end OMA.P067319

theorem OMA.solution : type_of% @OMA.S_oeis_a067319.main := by
  intro hF
  ext n
  simp only [OMA.S_oeis_a067319.S, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, hp⟩
    have h3 := OMA.P067319.self_pow hF _ (Nat.totient_pos.2 hn) hp
    have hd := OMA.P067319.totient_small n hn (by omega)
    have hle := Nat.le_of_dvd (by norm_num) hd
    exact OMA.P067319.fin_check n (by omega) hd h3
  · intro h
    have hpos : 0 < n := by omega
    have ht : n.totient = 1 ∨ n.totient = 2 ∨ n.totient = 4 := by
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine ⟨hpos, ?_⟩
    rcases ht with h | h | h <;> rw [h] <;> norm_num
