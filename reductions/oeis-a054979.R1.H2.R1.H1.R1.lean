import OMAReductions.R_oeis_a054979_R1_H2_R1

/-!
# Exponents and the obstruction modulo three for even e-perfect numbers

For a prime congruent to two modulo three, an exponent of the form twice an odd
number contributes a local sum divisible by three. Its divisors pair as `d`
and `2*d` with `d` odd, so the two summands in each pair cancel modulo three.
In an e-perfect number that local sum divides twice the number, forcing three
to divide the number. A counterexample thus has no such prime exponent, and
its exponent at two is either odd or divisible by four.
-/

namespace OMA.R_oeis_a054979_R1_H2_R1_H1_R1

open OMA.S_oeis_a054979

/-- The odd exponent at two, after removing the local obstructions modulo three. -/
def H1 : Prop :=
  ∀ k : ℕ, IsEPerfect k → Even k → Odd (k.factorization 2) →
    (∀ p ∈ k.primeFactors, p % 3 = 2 → k.factorization p % 4 ≠ 2) → 3 ∣ k

/-- The exponent at two divisible by four, with the same restrictions on the other primes. -/
def H2 : Prop :=
  ∀ k : ℕ, IsEPerfect k → Even k → 4 ∣ k.factorization 2 →
    (∀ p ∈ k.primeFactors, p % 3 = 2 → k.factorization p % 4 ≠ 2) → 3 ∣ k

lemma localSum_dvd_three {p e : ℕ} (hp : p % 3 = 2) (he : e % 4 = 2) :
    3 ∣ ∑ d ∈ e.divisors, p ^ d := by
  let u := e / 2
  have heq : e = 2 * u := by dsimp [u]; omega
  have hu : u % 2 = 1 := by dsimp [u]; omega
  have hodd {d : ℕ} (hd : d ∣ u) : Odd d := by
    refine ⟨d / 2, ?_⟩
    by_contra h
    have htwo : 2 ∣ d := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have huh := Nat.dvd_iff_mod_eq_zero.mp (htwo.trans hd)
    omega
  have hsplit : e.divisors = u.divisors ∪ u.divisors.image (fun d => 2 * d) := by
    ext d
    simp only [Finset.mem_union, Finset.mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨hd, _⟩
      rw [heq] at hd
      by_cases hd2 : 2 ∣ d
      · obtain ⟨v, rfl⟩ := hd2
        exact Or.inr ⟨v, ⟨Nat.dvd_of_mul_dvd_mul_left two_pos hd, by omega⟩, rfl⟩
      · have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr hd2).symm
        exact Or.inl ⟨hc.dvd_of_dvd_mul_left hd, by omega⟩
    · rintro (⟨hd, _⟩ | ⟨v, ⟨hv, _⟩, rfl⟩)
      · exact ⟨heq ▸ hd.trans (Nat.dvd_mul_left u 2), by omega⟩
      · exact ⟨heq ▸ mul_dvd_mul_left 2 hv, by omega⟩
  have hdisjoint : Disjoint u.divisors (u.divisors.image (fun d => 2 * d)) := by
    rw [Finset.disjoint_left]
    intro d hd hm
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨j, hj⟩ := hodd (Nat.mem_divisors.mp hd).1
    omega
  have hinj : Set.InjOn (fun d : ℕ => 2 * d) ↑u.divisors := by
    intro d _ t _ h
    change 2 * d = 2 * t at h
    omega
  rw [hsplit, Finset.sum_union hdisjoint, Finset.sum_image hinj, ← Finset.sum_add_distrib]
  apply Finset.dvd_sum
  intro d hd
  have hp' : (p : ZMod 3) = -1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod 3)) hp
    calc
      (p : ZMod 3) = 2 := by simpa [ZMod.natCast_mod] using h
      _ = -1 := by decide
  have hd' := hodd (Nat.mem_divisors.mp hd).1
  have h2d : Even (2 * d) := ⟨d, by omega⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [hp', hd'.neg_pow, h2d.neg_pow]
  simp

lemma three_dvd_of_localExponent {k p : ℕ} (hk : IsEPerfect k) (hmem : p ∈ k.primeFactors)
    (hp : p % 3 = 2) (he : k.factorization p % 4 = 2) : 3 ∣ k := by
  have hlocal := localSum_dvd_three hp he
  have hprod : (∑ d ∈ (k.factorization p).divisors, p ^ d) ∣ sigmaE k :=
    Finset.dvd_prod_of_mem (fun q => ∑ d ∈ (k.factorization q).divisors, q ^ d) hmem
  have htwo : 3 ∣ 2 * k := hk.2 ▸ hlocal.trans hprod
  exact (Nat.prime_three.dvd_mul.mp htwo).resolve_left (by decide)

theorem main : H1 → H2 → OMA.R_oeis_a054979_R1_H2_R1.H1 := by
  intro oddCase fourCase k hk hEven
  by_contra h3
  have hallowed : ∀ p ∈ k.primeFactors, p % 3 = 2 → k.factorization p % 4 ≠ 2 := by
    intro p hmem hp he
    exact h3 (three_dvd_of_localExponent hk hmem hp he)
  have hmem : 2 ∈ k.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp hEven, hk.1.ne'⟩
  have hnot := hallowed 2 hmem (by decide)
  by_cases hf : 4 ∣ k.factorization 2
  · exact h3 (fourCase k hk hEven hf hallowed)
  · have hf' : k.factorization 2 % 4 ≠ 0 := fun h => hf (Nat.dvd_iff_mod_eq_zero.mpr h)
    have ho : Odd (k.factorization 2) := ⟨k.factorization 2 / 2, by omega⟩
    exact h3 (oddCase k hk hEven ho hallowed)

end OMA.R_oeis_a054979_R1_H2_R1_H1_R1
