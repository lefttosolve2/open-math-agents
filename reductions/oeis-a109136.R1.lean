import OMAStatements.S_oeis_a109136

-- Reduction oeis-a109136.R1 of A109136: Even numbers that are not congruent to 1 mod 3 nor are squares nor are the sum of a prime and a square of a prime.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a109136_R1

private theorem prime_mod_ne_zero {p d : ℕ} (hp : p.Prime) (hd : 2 ≤ d) (hne : d ≠ p) :
    p % d ≠ 0 := by
  intro h
  exact hne ((Nat.dvd_prime_two_le hp hd).mp (Nat.dvd_of_mod_eq_zero h))

private theorem square_mod_two (q : ℕ) : q ^ 2 % 2 = q % 2 := by
  have h : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rw [Nat.pow_mod]
  rcases h with h | h <;> norm_num [h]

private theorem square_mod_three (q : ℕ) : q ^ 2 % 3 = if q % 3 = 0 then 0 else 1 := by
  have h : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rw [Nat.pow_mod]
  rcases h with h | h | h <;> norm_num [h]

private theorem prime_square_mod_twentyFour {q : ℕ} (hq : q.Prime) (h7 : 7 ≤ q) :
    q ^ 2 % 24 = 1 := by
  have h3 := prime_mod_ne_zero hq (d := 3) (by decide) (by omega)
  have hs3 : q ^ 2 % 3 = 1 := by simp [square_mod_three, h3]
  have ho : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have h : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by omega
  have hs8 : q ^ 2 % 8 = 1 := by
    rw [Nat.pow_mod]
    rcases h with h | h | h | h <;> norm_num [h]
  omega

private theorem prime_ge_seven {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3)
    (h5 : p ≠ 5) : 7 ≤ p := by
  have hlo := hp.two_le
  by_contra! hhi
  interval_cases p <;> contradiction

private theorem large_representation {n p q : ℕ} (hn : n = p + q ^ 2) (hp : p.Prime)
    (hq : q.Prime) (hlo : 30 ≤ n) (he : n % 2 = 0) (hn3 : n % 3 ≠ 1)
    (h9 : ¬ (n - 9).Prime) (h25 : ¬ (n - 25).Prime)
    (h5 : ¬ ((n - 5).sqrt.Prime ∧ (n - 5).sqrt ^ 2 = n - 5)) :
    7 ≤ q ∧ q ^ 2 + 7 ≤ n ∧ q.Prime ∧ q ^ 2 % 24 = 1 ∧
      q ^ 2 % 5 ≠ n % 5 ∧ (n - q ^ 2).Prime := by
  have hpodd := hp.eq_two_or_odd
  have hqodd := hq.eq_two_or_odd
  have heq2 : n % 2 = (p % 2 + q % 2) % 2 := by
    calc
      n % 2 = (p % 2 + q ^ 2 % 2) % 2 := by rw [hn, Nat.add_mod]
      _ = _ := by rw [square_mod_two]
  have hq2 : q ≠ 2 := by
    intro h
    have hp2 : p = 2 := by omega
    norm_num [h, hp2] at hn
    omega
  have hp2 : p ≠ 2 := by omega
  have hq3 : q ≠ 3 := by
    intro h
    apply h9
    norm_num [h] at hn
    have hs : n - 9 = p := by omega
    rwa [hs]
  have hq5 : q ≠ 5 := by
    intro h
    apply h25
    norm_num [h] at hn
    have hs : n - 25 = p := by omega
    rwa [hs]
  have hq7 := prime_ge_seven hq hq2 hq3 hq5
  have hqmod3 := prime_mod_ne_zero hq (d := 3) (by decide) (by omega)
  have hsq3 : q ^ 2 % 3 = 1 := by simp [square_mod_three, hqmod3]
  have hp3 : p ≠ 3 := by
    intro h
    have hr : n % 3 = (p % 3 + q ^ 2 % 3) % 3 := by rw [hn, Nat.add_mod]
    omega
  have hp5 : p ≠ 5 := by
    intro h
    have hs : n - 5 = q ^ 2 := by omega
    apply h5
    simpa [hs] using hq
  have hp7 := prime_ge_seven hp hp2 hp3 hp5
  have hpmod5 := prime_mod_ne_zero hp (d := 5) (by decide) (by omega)
  have hsum5 : n % 5 = (p % 5 + q ^ 2 % 5) % 5 := by rw [hn, Nat.add_mod]
  have hsub : n - q ^ 2 = p := by omega
  exact ⟨hq7, by omega, hq, prime_square_mod_twentyFour hq hq7, by omega, hsub ▸ hp⟩

private theorem no_square {n : ℕ} (h : n % 3 = 2) : ¬ IsSquare n := by
  rintro ⟨q, hq⟩
  have heq : n = q ^ 2 := by simpa [pow_two] using hq
  rw [heq, square_mod_three] at h
  split at h <;> omega

private theorem no_five_representation {n : ℕ} (hlo : 30 ≤ n) (h : n % 3 = 2) :
    ¬ ((n - 5).sqrt.Prime ∧ (n - 5).sqrt ^ 2 = n - 5) := by
  rintro ⟨hq, hsq⟩
  have hr : (n - 5).sqrt ^ 2 % 3 = 0 := by rw [hsq]; omega
  rw [square_mod_three] at hr
  by_cases hq0 : (n - 5).sqrt % 3 = 0
  · have he : 3 = (n - 5).sqrt :=
      (Nat.dvd_prime_two_le hq (by decide)).mp (Nat.dvd_of_mod_eq_zero hq0)
    norm_num [← he] at hsq
    omega
  · simp [hq0] at hr

private theorem representation_of_remainder {n q : ℕ} (hle : q ^ 2 ≤ n)
    (hp : (n - q ^ 2).Prime) (hq : q.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q ^ 2 :=
  ⟨n - q ^ 2, q, hp, hq, by omega⟩

def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
    n % 6 = 0 → ¬ IsSquare n → ¬ (n - 25).Prime →
      ¬ ((n - 5).sqrt.Prime ∧ (n - 5).sqrt ^ 2 = n - 5) →
      ∃ q : ℕ, 7 ≤ q ∧ q ^ 2 + 7 ≤ n ∧ q.Prime ∧ q ^ 2 % 24 = 1 ∧
        q ^ 2 % 5 ≠ n % 5 ∧ (n - q ^ 2).Prime

def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
    n % 6 = 2 → ¬ (n - 9).Prime → ¬ (n - 25).Prime →
      ∃ q : ℕ, 7 ≤ q ∧ q ^ 2 + 7 ≤ n ∧ q.Prime ∧ q ^ 2 % 24 = 1 ∧
        q ^ 2 % 5 ≠ n % 5 ∧ (n - q ^ 2).Prime

theorem split_iff : (type_of% @OMA.S_oeis_a109136.main) ↔ H1 ∧ H2 := by
  constructor
  · intro h
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
    have get_representation (n : ℕ) (hn : N ≤ n) (he : n % 2 = 0)
        (hn3 : n % 3 ≠ 1) (hs : ¬ IsSquare n) :
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q ^ 2 := by
      have heven : Even n := ⟨n / 2, by omega⟩
      exact ((hN n hn heven).resolve_left hn3).resolve_left hs
    constructor
    · apply Filter.eventually_atTop.mpr
      refine ⟨max N 30, ?_⟩
      intro n hn hn6 hs h25 h5
      have h9 : ¬ (n - 9).Prime := by
        intro hp
        exact prime_mod_ne_zero hp (d := 3) (by decide) (by omega) (by omega)
      obtain ⟨p, q, hp, hq, heq⟩ := get_representation n (by omega) (by omega) (by omega) hs
      exact ⟨q, large_representation heq hp hq (by omega) (by omega) (by omega) h9 h25 h5⟩
    · apply Filter.eventually_atTop.mpr
      refine ⟨max N 30, ?_⟩
      intro n hn hn6 h9 h25
      have hn3 : n % 3 = 2 := by omega
      obtain ⟨p, q, hp, hq, heq⟩ :=
        get_representation n (by omega) (by omega) (by omega) (no_square hn3)
      exact ⟨q, large_representation heq hp hq (by omega) (by omega) (by omega) h9 h25
        (no_five_representation (by omega) hn3)⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp h1
    obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp h2
    apply Filter.eventually_atTop.mpr
    refine ⟨max (max N1 N2) 30, ?_⟩
    intro n hn hnEven
    obtain ⟨k, hk⟩ := hnEven
    by_cases hn3 : n % 3 = 1
    · exact Or.inl hn3
    by_cases hs : IsSquare n
    · exact Or.inr (Or.inl hs)
    right; right
    by_cases h25 : (n - 25).Prime
    · exact representation_of_remainder (q := 5) (by norm_num; omega) h25 (by decide)
    by_cases hn6 : n % 6 = 0
    · by_cases h5 : (n - 5).sqrt.Prime ∧ (n - 5).sqrt ^ 2 = n - 5
      · exact ⟨5, (n - 5).sqrt, by decide, h5.1, by omega⟩
      obtain ⟨q, _, hle, hq, _, _, hp⟩ := hN1 n (by omega) hn6 hs h25 h5
      exact representation_of_remainder (by omega) hp hq
    · have hn6' : n % 6 = 2 := by omega
      by_cases h9 : (n - 9).Prime
      · exact representation_of_remainder (q := 3) (by norm_num; omega) h9 (by decide)
      obtain ⟨q, _, hle, hq, _, _, hp⟩ := hN2 n (by omega) hn6' h9 h25
      exact representation_of_remainder (by omega) hp hq

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a109136.main := by
  intro h1 h2
  exact split_iff.mpr ⟨h1, h2⟩

end OMA.R_oeis_a109136_R1
