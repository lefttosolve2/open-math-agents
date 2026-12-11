import OMAStatements.S_oeis_a023503

-- Reduction oeis-a023503.R1 of A023503: Greatest prime divisor of prime(n) - 1.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
For prime occurrence, use a multiplier with no prime factor above the desired
largest prime factor (H1; the primes 2 and 3 are handled directly by 3 and 7).
For the limit inferior, classify the primes with 2-smooth predecessors as
Fermat primes (2^a + 1 prime forces a to be a power of 2), so H2, the classical
finiteness of Fermat primes, gives the finite part. Then the infinite family of
Pierpont primes 2^a * 3^b + 1 (H3) supplies infinitely many primes with largest
prime factor 3 after removing the finite Fermat family and the prime 2.
-/

namespace OMA.R_oeis_a023503_R1

open OMA.S_oeis_a023503

/-- A prime of the form q*m+1 with a q-smooth multiplier, for each prime q ≥ 5. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 5 ≤ q → ∃ m : ℕ, (q * m + 1).Prime ∧
    ∀ r : ℕ, r.Prime → r ∣ m → r ≤ q

/-- There are finitely many indices of prime Fermat numbers. -/
def H2 : Prop := {k : ℕ | Nat.Prime (2 ^ (2 ^ k) + 1)}.Finite

/-- There are infinitely many Pierpont primes, including all Fermat primes. -/
def H3 : Prop := {p : ℕ | p.Prime ∧ ∃ a b : ℕ, p = 2 ^ a * 3 ^ b + 1}.Infinite

lemma gpf_of_cofactor {q m : ℕ} (hq : q.Prime)
    (hm : ∀ r : ℕ, r.Prime → r ∣ m → r ≤ q) : IsGpf q (q * m) := by
  refine ⟨hq, dvd_mul_right _ _, ?_⟩
  intro r hr hd
  rcases hr.dvd_mul.mp hd with hdq | hdm
  · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hr hq).mp hdq)
  · exact hm r hr hdm

lemma fermat_exponent {a : ℕ} (ha : 0 < a) (hp : Nat.Prime (2 ^ a + 1)) :
    ∃ k : ℕ, a = 2 ^ k := by
  refine ⟨a.primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd ha.ne' ?_⟩
  intro r hr hdr
  by_contra hne
  obtain ⟨b, hab⟩ := hdr
  have hb : 0 < b := by
    by_contra hn
    simp [show b = 0 by omega] at hab
    omega
  have hlt : b < a := by
    have := Nat.mul_le_mul_right b hr.two_le
    omega
  have hd : 2 ^ b + 1 ∣ 2 ^ a + 1 := by
    rw [hab, mul_comm r b, pow_mul]
    simpa only [one_pow] using
      (hr.odd_of_ne_two hne).nat_add_dvd_pow_add_pow (x := 2 ^ b) (y := 1)
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · have hpos : 0 < (2 : ℕ) ^ b := by positivity
    omega
  · have hpow := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
    omega

lemma fermat_of_gpf_two {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hg : IsGpf 2 (p - 1)) : ∃ k : ℕ, p = 2 ^ (2 ^ k) + 1 := by
  let a := (p - 1).primeFactorsList.length
  have hpa : p - 1 = 2 ^ a :=
    Nat.eq_prime_pow_of_unique_prime_dvd (by omega) fun hr hd =>
      le_antisymm (hg.2.2 _ hr hd) hr.two_le
  have ha : 0 < a := by
    by_contra h
    rw [show a = 0 by omega, pow_zero] at hpa
    omega
  have heq : p = 2 ^ a + 1 := by omega
  obtain ⟨k, hk⟩ := fermat_exponent ha (heq ▸ hp)
  exact ⟨k, by rw [heq, hk]⟩

lemma gpf_two_of_pow {a : ℕ} (ha : a ≠ 0) : IsGpf 2 (2 ^ a) := by
  refine ⟨Nat.prime_two, dvd_pow_self _ ha, ?_⟩
  intro r hr hd
  exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hd))

lemma gpf_three_of_pierpont {a b : ℕ} (hb : b ≠ 0) :
    IsGpf 3 (2 ^ a * 3 ^ b) := by
  refine ⟨Nat.prime_three, dvd_mul_of_dvd_right (dvd_pow_self _ hb) _, ?_⟩
  intro r hr hd
  rcases hr.dvd_mul.mp hd with h2 | h3
  · rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h2)]
    decide
  · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow h3))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a023503.main := by
  intro hcofactor hfermat hpierpont
  unfold H2 at hfermat
  unfold H3 at hpierpont
  have hfinite : {p : ℕ | p.Prime ∧ 3 ≤ p ∧ IsGpf 2 (p - 1)}.Finite := by
    refine (hfermat.image (fun k : ℕ => 2 ^ (2 ^ k) + 1)).subset ?_
    rintro p ⟨hp, hp3, hg⟩
    obtain ⟨k, rfl⟩ := fermat_of_gpf_two hp hp3 hg
    exact ⟨k, hp, rfl⟩
  refine ⟨?_, hfinite, ?_⟩
  · intro q hq
    by_cases hq5 : 5 ≤ q
    · obtain ⟨m, hp, hm⟩ := hcofactor q hq hq5
      exact ⟨q * m + 1, hp, by simpa using gpf_of_cofactor hq hm⟩
    have hsmall : q = 2 ∨ q = 3 ∨ q = 4 := by
      have hq2 := hq.two_le
      omega
    rcases hsmall with rfl | rfl | rfl
    · exact ⟨3, by decide, gpf_two_of_pow (a := 1) (by decide)⟩
    · refine ⟨7, by decide, ?_⟩
      exact gpf_of_cofactor (m := 2) hq fun r hr hd => by
        rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd]
        decide
    · exact ((by decide : ¬ Nat.Prime 4) hq).elim
  · apply (hpierpont.diff (hfinite.union (Set.finite_singleton 2))).mono
    rintro p ⟨⟨hp, a, b, rfl⟩, hout⟩
    by_cases hb : b = 0
    · subst b
      simp only [pow_zero, mul_one] at hp hout ⊢
      exfalso
      apply hout
      by_cases ha : a = 0
      · right
        simp [ha]
      · have hpow : 2 ≤ (2 : ℕ) ^ a := by
          simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ a by omega)
        exact Or.inl ⟨hp, by omega, by simpa using gpf_two_of_pow ha⟩
    · exact ⟨hp, by simpa using gpf_three_of_pierpont (a := a) hb⟩

end OMA.R_oeis_a023503_R1
