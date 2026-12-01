import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1

/-!
# Reduction of step H1 of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R2.H1.R1.H1.R1` (S = {5, 11} or {5, 43}, a = padicValNat 2 n odd)

Here a = 1 (mod 6) is odd and every odd prime factor p ≠ 3 of n outside S is 1 mod 3.  If a prime
q divides a, then a = q * m with m odd, so 2^q + 1 divides 2^a + 1, which divides
∏_p (1 + p^(v_p n)) = 2n (unitary perfect); hence every odd prime c of 2^q + 1 divides n.  For each
of the 28 primes q = 1 (mod 3), q < 1000, listed in H1/H2, an explicit prime c ≥ 2100 (so
c ∉ S, c ≠ 3), c = 2 mod 3, divides 2^q + 1, so it would be a prime factor of n that is 2 mod 3, a
contradiction.  So none of these q divides a.  H1: S = {5, 11}.  H2: S = {5, 43}.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R2.H1.R1.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R2.H1.R1.H1.R1.H1
-- Credit: @usjpin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1

private theorem dvd_n {n c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hc : c.Prime) (hc2 : c ≠ 2)
    (h : c ∣ 2 ^ padicValNat 2 n + 1) : c ∣ n := by
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hd : (1 + 2 ^ n.factorization 2) ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ h2
  rw [← Nat.factorization_def n Nat.prime_two, add_comm] at h
  have := h.trans hd
  exact ((Nat.Prime.dvd_mul hc).mp this).resolve_left
    (fun h' => hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h'))

private theorem excl {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hcl : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ S → p % 3 = 1) (hSs : ∀ s ∈ S, s < 2100)
    (ha : padicValNat 2 n % 2 = 1) {q c : ℕ} (hc : c.Prime) (hlt : 2100 ≤ c) (h3c : c % 3 = 2)
    (hseed : c ∣ 2 ^ q + 1) : ¬ q ∣ padicValNat 2 n := by
  rintro ⟨m, hm⟩
  have hmo : Odd m := by
    rcases Nat.even_or_odd m with ⟨j, hj⟩ | h
    · exfalso
      have e : q * (j + j) = 2 * (q * j) := by ring
      rw [hm, hj, e, Nat.mul_mod_right] at ha
      exact absurd ha (by norm_num)
    · exact h
  have hdiv := hmo.nat_add_dvd_pow_add_pow (2 ^ q) 1
  simp only [one_pow, ← pow_mul] at hdiv
  have hcd : c ∣ 2 ^ padicValNat 2 n + 1 := by rw [hm]; exact hseed.trans hdiv
  have hcn := dvd_n hn hc (by omega) hcd
  have hcm : c ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hc, hcn, hn.2.ne'⟩
  have := hcl c hcm (by omega) (by omega) (fun h => by have := hSs c h; omega)
  omega

set_option maxHeartbeats 3000000 in
private theorem seeded {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hcl : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ S → p % 3 = 1) (hSs : ∀ s ∈ S, s < 2100)
    (ha : padicValNat 2 n % 2 = 1) :
    ∀ q ∈ ({97, 193, 211, 229, 241, 331, 337, 349, 397, 421, 499, 541, 571, 577, 607, 631, 661, 727, 769, 787, 829, 853, 877, 883, 919, 937, 991, 997} : Finset ℕ), ¬ q ∣ padicValNat 2 n := by
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact excl hn hcl hSs ha (q := 97) (c := 31817) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact excl hn hcl hSs ha (q := 193) (c := 6563) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact excl hn hcl hSs ha (q := 211) (c := 4643) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact excl hn hcl hSs ha (q := 229) (c := 18754643) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact excl hn hcl hSs ha (q := 241) (c := 2411) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact excl hn hcl hSs ha (q := 331) (c := 5297) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact excl hn hcl hSs ha (q := 337) (c := 21569) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact excl hn hcl hSs ha (q := 349) (c := 131282633) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact excl hn hcl hSs ha (q := 397) (c := 13499) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact excl hn hcl hSs ha (q := 421) (c := 4211) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact excl hn hcl hSs ha (q := 499) (c := 163673) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact excl hn hcl hSs ha (q := 541) (c := 86561) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact excl hn hcl hSs ha (q := 571) (c := 9137) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact excl hn hcl hSs ha (q := 577) (c := 75011) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact excl hn hcl hSs ha (q := 607) (c := 115331) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact excl hn hcl hSs ha (q := 631) (c := 8309009) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact excl hn hcl hSs ha (q := 661) (c := 4611137) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact excl hn hcl hSs ha (q := 727) (c := 11633) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact excl hn hcl hSs ha (q := 769) (c := 77836643) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact excl hn hcl hSs ha (q := 787) (c := 942827) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact excl hn hcl hSs ha (q := 829) (c := 131147801) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact excl hn hcl hSs ha (q := 853) (c := 2465171) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact excl hn hcl hSs ha (q := 877) (c := 29819) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact excl hn hcl hSs ha (q := 883) (c := 294923) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact excl hn hcl hSs ha (q := 919) (c := 14968673) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact excl hn hcl hSs ha (q := 937) (c := 1431737) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact excl hn hcl hSs ha (q := 991) (c := 3060209) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact excl hn hcl hSs ha (q := 997) (c := 614153) (by norm_num) (by decide) (by decide) (by decide +kernel)

/-- Open part 1: the leaf with the 28 seeded exclusions q ∤ a, and S = {5, 11}. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    S.card = 2 → 5 ∈ S → n.factorization 5 % 4 = 2 →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 1 →
    (∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n → p % 3 = 1) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ S → p % 3 = 1) →
    (∀ z ∈ S, z % 3 = 2 → Even (n.factorization z)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ p : ℕ, p.Prime → p ≤ 100 → ¬ p ^ 2 ∣ padicValNat 2 n) →
    (∃ p : ℕ, p.Prime ∧ p ∣ padicValNat 2 n ∧ 100 < p) →
    ¬ 139 ∣ padicValNat 2 n →
    (∀ b ∈ ({7, 13, 19, 31, 37, 43, 67, 79, 109} : Finset ℕ), ∀ c ∈ ({7, 13, 19, 31, 37, 43, 67, 79, 109} : Finset ℕ),
      b ∣ padicValNat 2 n → c ∣ padicValNat 2 n → b = c) →
    7 ∣ padicValNat 2 n →
    (∀ q ∈ ({97, 193, 211, 229, 241, 331, 337, 349, 397, 421, 499, 541, 571, 577, 607, 631, 661, 727, 769, 787, 829, 853, 877, 883, 919, 937, 991, 997} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    S = {5,11} → Even (n.factorization 11) → padicValNat 2 n ≤ A

/-- Open part 2: the leaf with the 28 seeded exclusions q ∤ a, and S = {5, 43}. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    S.card = 2 → 5 ∈ S → n.factorization 5 % 4 = 2 →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 1 →
    (∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n → p % 3 = 1) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ S → p % 3 = 1) →
    (∀ z ∈ S, z % 3 = 2 → Even (n.factorization z)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ p : ℕ, p.Prime → p ≤ 100 → ¬ p ^ 2 ∣ padicValNat 2 n) →
    (∃ p : ℕ, p.Prime ∧ p ∣ padicValNat 2 n ∧ 100 < p) →
    ¬ 139 ∣ padicValNat 2 n →
    (∀ b ∈ ({7, 13, 19, 31, 37, 43, 67, 79, 109} : Finset ℕ), ∀ c ∈ ({7, 13, 19, 31, 37, 43, 67, 79, 109} : Finset ℕ),
      b ∣ padicValNat 2 n → c ∣ padicValNat 2 n → b = c) →
    7 ∣ padicValNat 2 n →
    (∀ q ∈ ({97, 193, 211, 229, 241, 331, 337, 349, 397, 421, 499, 541, 571, 577, 607, 631, 661, 727, 769, 787, 829, 853, 877, 883, 919, 937, 991, 997} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    S = {5,43} → Even (n.factorization 43) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn S hS hcard h5S h5e h3e ha6 hpa hcl hev hcov hp100 hbig h139 hbc h7 hcase
  have hSs : ∀ s ∈ S, s < 2100 := by
    rcases hcase with ⟨h, -⟩ | ⟨h, -⟩ <;> (rw [h]; decide)
  have hX := seeded hn hcl hSs (by omega)
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact le_trans (hA n hn S hS hcard h5S h5e h3e ha6 hpa hcl hev hcov hp100 hbig h139 hbc h7 hX h1 h2) (le_max_left A B)
  · exact le_trans (hB n hn S hS hcard h5S h5e h3e ha6 hpa hcl hev hcov hp100 hbig h139 hbc h7 hX h1 h2) (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1
