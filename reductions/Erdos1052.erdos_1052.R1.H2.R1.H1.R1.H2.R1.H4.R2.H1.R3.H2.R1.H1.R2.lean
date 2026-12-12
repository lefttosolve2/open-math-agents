import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1

/-!
Write the exponent of 257 as 1024 times an odd multiplier. At each listed
divisor of the multiplier, a modular certificate gives a prime divisor of the
257 seed. Following prime divisors of successors produces two distinct primes
whose successors are divisible by 3, contradicting the unitary balance.
The remaining steps separate the base seed, a multiplier supported on one
prime, and a multiplier supported on at least two primes.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem square_residue (p k : ℕ) :
    (fun r : ℕ => r ^ 2 % p)^[k] (257 % p) = 257 ^ (2 ^ k) % p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← Nat.pow_mod, ← pow_mul, ← pow_succ]

private theorem mul_residue (b p k : ℕ) :
    (fun r : ℕ => b * r % p)^[k] (1 % p) = b ^ k % p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', Nat.mul_mod b (b ^ k % p) p,
      Nat.mod_mod, ← Nat.mul_mod]

private theorem seed_divisor {s p : ℕ}
    (h : (fun r : ℕ => ((fun x : ℕ => x ^ 2 % p)^[10] (257 % p)) * r % p)^[s]
        (1 % p) + 1 = p) :
    p ∣ 1 + 257 ^ (1024 * s) := by
  rw [square_residue] at h
  change (fun r : ℕ => (257 ^ 1024 % p) * r % p)^[s] (1 % p) + 1 = p at h
  rw [mul_residue, ← Nat.pow_mod, ← pow_mul] at h
  have hdiv := Nat.div_add_mod (257 ^ (1024 * s)) p
  refine ⟨257 ^ (1024 * s) / p + 1, ?_⟩
  rw [Nat.mul_add, Nat.mul_one]
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem excluded_multipliers {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (he : n.factorization 257 = 1024 * m) (hm : Odd m) :
    ∀ s ∈ ({3, 13, 19, 49, 73, 77, 79, 131, 163, 179, 191, 257} : Finset ℕ), ¬ s ∣ m := by
  have hp257 : (257 : ℕ).Prime := by norm_num
  obtain ⟨h257n, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨hP, balance⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hp257, h257n, hn.2.ne'⟩) (by decide) hsimple
  obtain ⟨successor, _, unique, _, _, _, seed, _⟩ :=
    facts hP (prime_dvd_prime_pow hp257) balance
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ))
  have start (s p : ℕ) (hsm : s ∣ m) (hsodd : s % 2 = 1) (hp : p.Prime)
      (hp2 : p ≠ 2) (hp257 : p ≠ 257) (hdiv : p ∣ 1 + 257 ^ (1024 * s)) : p ∈ P := by
    obtain ⟨k, hk⟩ := hsm
    have hkm := Nat.odd_iff.mp hm
    rw [hk, Nat.mul_mod, hsodd, one_mul, Nat.mod_mod] at hkm
    have hkodd := Nat.odd_iff.mpr hkm
    have hseed : 1 + 257 ^ (1024 * s) ∣ 1 + 257 ^ n.factorization 257 := by
      rw [he, hk, ← mul_assoc, pow_mul 257 (1024 * s) k]
      simpa only [one_pow, add_comm] using
        hkodd.nat_add_dvd_pow_add_pow (257 ^ (1024 * s)) 1
    exact seed p hp hp2 (by simpa only [Finset.mem_singleton] using hp257) (hdiv.trans hseed)
  have follow (p q : ℕ) (hp : p ∈ P) (hq : q.Prime) (hq2 : q ≠ 2) (hq257 : q ≠ 257)
      (hd : q ∣ p + 1) : q ∈ P :=
    successor q hq hq2 (by simpa only [Finset.mem_singleton] using hq257) p hp hd
  have collide (p q : ℕ) (hp : p ∈ P) (hq : q ∈ P)
      (hp3 : 3 ∣ p + 1) (hq3 : 3 ∣ q + 1) (hne : p ≠ q) : False :=
    hne (unique 3 (by decide) (by decide) (by decide) p hp q hq hp3 hq3)
  have children (r p q : ℕ) (hr : r ∈ P)
      (hp : p.Prime) (hp2 : p ≠ 2) (hp257 : p ≠ 257) (hpd : p ∣ r + 1)
      (hq : q.Prime) (hq2 : q ≠ 2) (hq257 : q ≠ 257) (hqd : q ∣ r + 1)
      (hp3 : 3 ∣ p + 1) (hq3 : 3 ∣ q + 1) (hne : p ≠ q) : False :=
    collide p q (follow r p hr hp hp2 hp257 hpd) (follow r q hr hq hq2 hq257 hqd) hp3 hq3 hne
  intro s hsieve hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hsieve
  rcases hsieve with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := start 3 218615809 hd (by decide) (by decide +kernel) (by decide) (by decide)
      (seed_divisor (by decide +kernel))
    exact children 218615809 5 1553 h (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h := start 13 79873 hd (by decide) (by decide +kernel) (by decide) (by decide)
      (seed_divisor (by decide +kernel))
    have h39937 := follow 79873 39937 h (by decide) (by decide) (by decide) (by decide)
    have h19 := follow 39937 19 h39937 (by decide) (by decide) (by decide) (by decide)
    have h5 := follow 19 5 h19 (by decide) (by decide) (by decide) (by decide)
    have h1051 := follow 39937 1051 h39937 (by decide) (by decide) (by decide) (by decide)
    have h263 := follow 1051 263 h1051 (by decide) (by decide) (by decide) (by decide)
    exact collide 5 263 h5 h263 (by decide) (by decide) (by decide)
  · have h := start 19 2101249 hd (by decide) (by decide +kernel) (by decide) (by decide)
      (seed_divisor (by decide +kernel))
    exact children 2101249 5 41 h (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h := start 49 2107393 hd (by decide) (by decide +kernel) (by decide) (by decide)
      (seed_divisor (by decide +kernel))
    have h' := follow 2107393 1053697 h (by decide +kernel) (by decide) (by decide) (by decide)
    exact children 1053697 251 2099 h' (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h := start 73 1345537 hd (by decide) (by decide +kernel) (by decide) (by decide)
      (seed_divisor (by decide +kernel))
    exact children 1345537 41 269 h (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h := start 77 473089 hd (by decide) (by decide +kernel) (by decide) (by decide)
      (seed_divisor (by decide +kernel))
    exact children 473089 5 47309 h (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h := start 79 143185921 hd (by decide) (by decide +kernel) (by decide) (by decide)
      (seed_divisor (by decide +kernel))
    exact children 143185921 11 653 h (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h := start 131 17707009 hd (by decide) (by decide +kernel) (by decide) (by decide)
      (seed_divisor (by decide +kernel))
    exact children 17707009 5 23 h (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h := start 163 130191361 hd (by decide) (by decide +kernel) (by decide) (by decide)
      (seed_divisor (by decide +kernel))
    exact children 130191361 23 404321 h (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h := start 179 131239937 hd (by decide) (by decide +kernel) (by decide) (by decide)
      (seed_divisor (by decide +kernel))
    have h827 := follow 131239937 827 h (by decide) (by decide) (by decide) (by decide)
    exact collide 131239937 827 h h827 (by decide) (by decide) (by decide)
  · have h := start 191 66889729 hd (by decide) (by decide +kernel) (by decide) (by decide)
      (seed_divisor (by decide +kernel))
    exact children 66889729 5 17 h (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h := start 257 135794689 hd (by decide) (by decide +kernel) (by decide) (by decide)
      (seed_divisor (by decide +kernel))
    exact children 135794689 5 13579469 h (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → n.factorization 257 = 1024 → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ E : ℕ, ∃ A : ℕ, ∀ n m : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → n.factorization 257 = 1024 * m →
    1 < m → Odd m → m ≤ E → m.primeFactors.card ≤ 1 →
    (∀ s ∈ ({3, 13, 19, 49, 73, 77, 79, 131, 163, 179, 191, 257} : Finset ℕ), ¬ s ∣ m) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∀ E : ℕ, ∃ A : ℕ, ∀ n m : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → n.factorization 257 = 1024 * m →
    Odd m → m ≤ E → 2 ≤ m.primeFactors.card →
    (∀ s ∈ ({3, 13, 19, 49, 73, 77, 79, 131, 163, 179, 191, 257} : Finset ℕ), ¬ s ∣ m) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1.H1 := by
  rintro ⟨A, hA⟩ single multiple E
  obtain ⟨B, hB⟩ := single E
  obtain ⟨C, hC⟩ := multiple E
  refine ⟨max A (max B C), ?_⟩
  intro n hn hs ha _ hcap hmod
  let m := 2 * (n.factorization 257 / 2048) + 1
  have he : n.factorization 257 = 1024 * m := by dsimp [m]; omega
  have hm : Odd m := ⟨_, rfl⟩
  have hmcap : m ≤ E := by omega
  by_cases base : m = 1
  · exact (hA n hn hs ha (by simpa only [base, Nat.mul_one] using he)).trans (le_max_left _ _)
  have sieve := excluded_multipliers hn hs he hm
  by_cases support : m.primeFactors.card ≤ 1
  · exact (hB n m hn hs ha he (by dsimp [m] at base ⊢; omega) hm hmcap support sieve).trans
      ((le_max_left B C).trans (le_max_right A (max B C)))
  · exact (hC n m hn hs ha he hm hmcap (by omega) sieve).trans
      ((le_max_right B C).trans (le_max_right A (max B C)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1_H1_R2
