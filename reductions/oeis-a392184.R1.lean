import OMAStatements.S_oeis_a392184

/-!
When the product of the three factor counts is prime, exactly one count equals
that prime and the other two terms are prime powers. A twin-prime midpoint
already gives a witness with this product. For the reverse comparison of least
witnesses, it remains to find a twin-prime midpoint at or below the center of
an exceptional triple.
-/

namespace OMA.R_oeis_a392184_R1

open OMA.S_oeis_a392184

private theorem prime_count_one {q : ℕ} (hq : q.Prime) : omega q = 1 := by
  simp [omega, hq.primeFactors]

private theorem power_of_count_one {q : ℕ} (hq : omega q = 1) : IsPrimePow q :=
  isPrimePow_iff_card_primeFactors_eq_one.mpr hq

private theorem prime_mul_cases {p x y : ℕ} (hp : p.Prime) (h : x * y = p) :
    (x = 1 ∧ y = p) ∨ (x = p ∧ y = 1) := by
  rcases (Nat.dvd_prime hp).mp (show x ∣ p from ⟨y, h.symm⟩) with hx | hx
  · rw [hx, Nat.one_mul] at h
    exact Or.inl ⟨hx, h⟩
  · rw [hx] at h
    have e : p * y = p * 1 := by simpa only [Nat.mul_one] using h
    exact Or.inr ⟨hx, Nat.eq_of_mul_eq_mul_left hp.pos e⟩

private theorem four_dvd_even_prime_power {n : ℕ} (hn : 2 < n)
    (h : IsPrimePow n) (heven : 2 ∣ n) : 4 ∣ n := by
  obtain ⟨q, e, hq, he, rfl⟩ := (isPrimePow_nat_iff n).mp h
  have htwo : 2 ∣ q := Nat.prime_two.dvd_of_dvd_pow heven
  have hq2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp htwo).symm
  subst q
  have he2 : 2 ≤ e := by
    by_contra hs
    have h1 : e = 1 := by omega
    rw [h1, pow_one] at hn
    omega
  exact pow_dvd_pow 2 he2

private theorem middle_even {p k : ℕ} (hp : 2 < p) (hk : 0 < k)
    (hl : IsPrimePow k) (hm : omega (k + 1) = p) (hr : IsPrimePow (k + 2)) :
    Even (k + 1) := by
  have hk3 : 2 < k := by
    by_contra hs
    have hk' : k = 1 ∨ k = 2 := by omega
    rcases hk' with h | h
    · have hc : omega (1 + 1) = 1 := prime_count_one Nat.prime_two
      rw [h, hc] at hm
      omega
    · have hc : omega (2 + 1) = 1 := prime_count_one Nat.prime_three
      rw [h, hc] at hm
      omega
  rw [Nat.even_iff]
  by_contra h
  have dl : 2 ∣ k := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have dr : 2 ∣ k + 2 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have ml := Nat.dvd_iff_mod_eq_zero.mp (four_dvd_even_prime_power hk3 hl dl)
  have mr := Nat.dvd_iff_mod_eq_zero.mp (four_dvd_even_prime_power (by omega) hr dr)
  omega

/-- A triple with the prescribed count in an outer position has a twin-prime
midpoint with that factor count at or below its center. -/
def H1 : Prop := ∀ p k : ℕ, p.Prime → 2 < p → 0 < k →
  ((omega k = p ∧ IsPrimePow (k + 1) ∧ IsPrimePow (k + 2)) ∨
    (IsPrimePow k ∧ IsPrimePow (k + 1) ∧ omega (k + 2) = p)) →
  ∃ t : ℕ, t ≤ k + 1 ∧ omega t = p ∧ (t - 1).Prime ∧ (t + 1).Prime

/-- A triple with the prescribed count in its even middle term and a composite
prime-power neighbor has a twin-prime midpoint at or below its center. -/
def H2 : Prop := ∀ p k : ℕ, p.Prime → 2 < p → 0 < k → Even (k + 1) →
  IsPrimePow k → omega (k + 1) = p → IsPrimePow (k + 2) →
  (¬ k.Prime ∨ ¬ (k + 2).Prime) →
  ∃ t : ℕ, t ≤ k + 1 ∧ omega t = p ∧ (t - 1).Prime ∧ (t + 1).Prime

theorem earlier_midpoint (outer : H1) (composite : H2)
    {p k : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hk : 0 < k)
    (h : omega k * omega (k + 1) * omega (k + 2) = p) :
    ∃ t : ℕ, t ≤ k + 1 ∧ omega t = p ∧ (t - 1).Prime ∧ (t + 1).Prime := by
  rcases prime_mul_cases hp h with ⟨hleft, hright⟩ | ⟨hleft, hright⟩
  · have hl : omega k = 1 := Nat.eq_one_of_mul_eq_one_right hleft
    have hm : omega (k + 1) = 1 := Nat.eq_one_of_mul_eq_one_left hleft
    exact outer p k hp hp2 hk (Or.inr ⟨power_of_count_one hl, power_of_count_one hm, hright⟩)
  · rcases prime_mul_cases hp hleft with ⟨hl, hm⟩ | ⟨hl, hm⟩
    · by_cases both : k.Prime ∧ (k + 2).Prime
      · exact ⟨k + 1, le_rfl, hm, by simpa only [Nat.add_sub_cancel] using both.1, both.2⟩
      · have hL := power_of_count_one hl
        have hR := power_of_count_one hright
        exact composite p k hp hp2 hk (middle_even hp2 hk hL hm hR) hL hm hR
          (not_and_or.mp both)
    · exact outer p k hp hp2 hk (Or.inl ⟨hl, power_of_count_one hm, power_of_count_one hright⟩)

private theorem witness_of_midpoint {p t : ℕ} (hm : omega t = p)
    (hl : (t - 1).Prime) (hr : (t + 1).Prime) :
    0 < t - 1 ∧ omega (t - 1) * omega (t - 1 + 1) * omega (t - 1 + 2) = p := by
  have ht := hl.pos
  have e₁ : t - 1 + 1 = t := by omega
  have e₂ : t - 1 + 2 = t + 1 := by omega
  exact ⟨ht, by rw [e₁, e₂, prime_count_one hl, prime_count_one hr, hm, one_mul, mul_one]⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a392184.main := by
  classical
  intro outer composite p hp hp2
  let mids : Set ℕ := {t | omega t = p ∧ (t - 1).Prime ∧ (t + 1).Prime}
  change a p = ((sInf mids : ℕ) : ℤ) - 1
  unfold a
  split
  · rename_i existsWitness
    obtain ⟨hk, hprod⟩ := Nat.find_spec existsWitness
    obtain ⟨t, htle, hm, hl, hr⟩ := earlier_midpoint outer composite hp hp2 hk hprod
    have htm : t ∈ mids := ⟨hm, hl, hr⟩
    have upper := (Nat.sInf_le htm).trans htle
    obtain ⟨hm', hl', hr'⟩ := Nat.sInf_mem (show mids.Nonempty from ⟨t, htm⟩)
    have lower := Nat.find_min' existsWitness (witness_of_midpoint hm' hl' hr')
    have eq : sInf mids = Nat.find existsWitness + 1 := by omega
    simp [eq]
  · rename_i noWitness
    have empty : mids = ∅ := Set.eq_empty_of_forall_notMem fun t ht =>
      noWitness ⟨t - 1, witness_of_midpoint ht.1 ht.2.1 ht.2.2⟩
    simp [empty, Nat.sInf_empty]

end OMA.R_oeis_a392184_R1
