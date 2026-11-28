import OMAStatements.S_mo_104994

section

open OMA.S_mo_104994

private lemma radical_isPrime_of_detectsSquare {R : Type} [CommRing R] {I : Ideal R}
    (hI : I ≠ ⊤) (hdet : DetectsSquare I) : I.radical.IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    apply hI
    rw [Ideal.eq_top_iff_one]
    have h1 : (1 : R) ∈ I.radical := htop ▸ Submodule.mem_top
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp h1
    simpa using hn
  · intro a b hab
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hab
    have hsq : a ^ (2 * n) * b ^ (2 * n) ∈ I ^ 2 := by
      have heq : a ^ (2 * n) * b ^ (2 * n) = (a * b) ^ n * (a * b) ^ n := by ring
      rw [heq, sq]
      exact Ideal.mul_mem_mul hn hn
    rcases hdet (a ^ (2 * n)) (b ^ (2 * n)) hsq with ha | hb
    · exact Or.inl (Ideal.mem_radical_iff.mpr ⟨2 * n, ha⟩)
    · exact Or.inr (Ideal.mem_radical_iff.mpr ⟨2 * n, hb⟩)

private lemma detectsSquare_of_prime_pow {R : Type} [CommRing R] [IsDedekindDomain R]
    {I P : Ideal R} {n : ℕ} (hI0 : I ≠ ⊥) (hP : P.IsPrime) (hn : 0 < n) (hIP : I = P ^ n) :
    DetectsSquare I := by
  subst hIP
  have hP0 : P ≠ ⊥ := by
    rintro rfl
    apply hI0
    rw [← Ideal.zero_eq_bot, zero_pow hn.ne']
  have hP_prime : Prime P := Ideal.prime_of_isPrime hP0 hP
  have hP_irr : Irreducible P := hP_prime.irreducible
  intro a b hab
  by_cases ha : a = 0
  · subst ha
    exact Or.inl (Ideal.zero_mem _)
  by_cases hb : b = 0
  · subst hb
    exact Or.inr (Ideal.zero_mem _)
  have ha0 : Ideal.span {a} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using ha
  have hb0 : Ideal.span {b} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using hb
  have hab_dvd : P ^ (2 * n) ∣ Ideal.span {a} * Ideal.span {b} := by
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.dvd_span_singleton]
    rwa [← pow_mul, mul_comm n 2] at hab
  have hP2n0 : P ^ (2 * n) ≠ ⊥ := pow_ne_zero _ hP0
  have hab0 : Ideal.span {a} * Ideal.span {b} ≠ ⊥ := mul_ne_zero ha0 hb0
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hP2n0 hab0,
    UniqueFactorizationMonoid.normalizedFactors_of_irreducible_pow hP_irr,
    normalize_eq P,
    UniqueFactorizationMonoid.normalizedFactors_mul ha0 hb0,
    Multiset.le_iff_count] at hab_dvd
  have hcount : 2 * n ≤
      Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a})) +
      Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {b})) := by
    have h := hab_dvd P
    simpa [Multiset.count_replicate, Multiset.count_add] using h
  have hsplit :
      n ≤ Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a})) ∨
      n ≤ Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {b})) := by
    omega
  have hPn0 : P ^ n ≠ ⊥ := pow_ne_zero _ hP0
  rcases hsplit with hca | hcb
  · left
    rw [← Ideal.dvd_span_singleton,
      UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hPn0 ha0,
      UniqueFactorizationMonoid.normalizedFactors_of_irreducible_pow hP_irr,
      normalize_eq P, Multiset.le_iff_count]
    intro x
    by_cases hx : P = x
    · subst hx
      simpa [Multiset.count_replicate] using hca
    · simp [Multiset.count_replicate, hx]
  · right
    rw [← Ideal.dvd_span_singleton,
      UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hPn0 hb0,
      UniqueFactorizationMonoid.normalizedFactors_of_irreducible_pow hP_irr,
      normalize_eq P, Multiset.le_iff_count]
    intro x
    by_cases hx : P = x
    · subst hx
      simpa [Multiset.count_replicate] using hcb
    · simp [Multiset.count_replicate, hx]

private lemma prime_pow_of_detectsSquare {R : Type} [CommRing R] [IsDedekindDomain R]
    {I : Ideal R} (hI0 : I ≠ ⊥) (hI1 : I ≠ ⊤) (hdet : DetectsSquare I) :
    ∃ (P : Ideal R) (n : ℕ), P.IsPrime ∧ 0 < n ∧ I = P ^ n := by
  have hP_prime : I.radical.IsPrime := radical_isPrime_of_detectsSquare hI1 hdet
  have hP0 : I.radical ≠ ⊥ := fun h => hI0 (le_bot_iff.mp (h ▸ Ideal.le_radical))
  have hP_max : I.radical.IsMaximal := hP_prime.isMaximal hP0
  let n : ℕ := (UniqueFactorizationMonoid.normalizedFactors I).card
  refine ⟨I.radical, n, hP_prime, ?_, ?_⟩
  · by_contra hn
    have hcard0 : UniqueFactorizationMonoid.normalizedFactors I = 0 := by
      rw [← Multiset.card_eq_zero]
      change n = 0
      omega
    have hprod := Ideal.prod_normalizedFactors_eq_self hI0
    rw [hcard0, Multiset.prod_zero, Ideal.one_eq_top] at hprod
    exact hI1 hprod.symm
  · have h_all : ∀ Q ∈ UniqueFactorizationMonoid.normalizedFactors I, Q = I.radical := by
      intro Q hQ
      obtain ⟨hQ_prime, hIQ⟩ := (Ideal.mem_normalizedFactors_iff hI0).mp hQ
      have hPQ : I.radical ≤ Q := by
        simpa [hQ_prime.radical] using Ideal.radical_mono hIQ
      exact (hP_max.eq_of_le hQ_prime.ne_top hPQ).symm
    have hrep : UniqueFactorizationMonoid.normalizedFactors I =
        Multiset.replicate n I.radical :=
      Multiset.eq_replicate.mpr ⟨rfl, h_all⟩
    calc I = (UniqueFactorizationMonoid.normalizedFactors I).prod :=
          (Ideal.prod_normalizedFactors_eq_self hI0).symm
      _ = (Multiset.replicate n I.radical).prod := by rw [hrep]
      _ = I.radical ^ n := Multiset.prod_replicate _ _

end

theorem OMA.solution : type_of% @OMA.S_mo_104994.main := by
  refine ⟨?_, ?_⟩
  · intro R _ I hI hdet
    exact radical_isPrime_of_detectsSquare hI hdet
  · intro R _ _ I hI0 hI1
    constructor
    · intro hdet
      exact prime_pow_of_detectsSquare hI0 hI1 hdet
    · rintro ⟨P, n, hP, hn, hIP⟩
      exact detectsSquare_of_prime_pow hI0 hP hn hIP
