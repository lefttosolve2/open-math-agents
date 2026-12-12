import OMAStatements.S_oeis_a251964

-- Reduction oeis-a251964.R1 of A251964: For a prime p, denote by s(p,k) the odd part of the digital sum of p^k. Let k1 be the smallest k such that s(p,k) is divisible by 
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a251964_R1

/-- For primes congruent to `1` or `-1` modulo `9`, use exponents divisible by `40`. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 5 < p → (p % 9 = 1 ∨ p % 9 = 8) →
  ∃ m : ℕ, 0 < m ∧ (Nat.digits 10 (p ^ (40 * m) / 100)).sum % 45 = 9

/-- For the other prime residues modulo `9`, use exponents divisible by `120`. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 5 < p → p % 9 ≠ 1 → p % 9 ≠ 8 →
  ∃ m : ℕ, 0 < m ∧ (Nat.digits 10 (p ^ (120 * m) / 100)).sum % 45 = 9

open OMA.S_oeis_a251964 (oddPart s)

private theorem five_dvd_oddPart (u : ℕ) : 5 ∣ oddPart u ↔ 5 ∣ u := by
  have h5 : Nat.Prime 5 := by decide
  have h2 : ¬ (5 : ℕ) ∣ 2 ^ u.factorization 2 := fun h =>
    (by decide : ¬ (5 : ℕ) ∣ 2) (h5.dvd_of_dvd_pow h)
  have hu : 2 ^ u.factorization 2 * oddPart u = u := Nat.mul_div_cancel' (Nat.ordProj_dvd u 2)
  constructor
  · intro h
    rw [← hu]
    exact dvd_mul_of_dvd_right h _
  · intro h
    rw [← hu] at h
    exact (h5.dvd_mul.mp h).resolve_left h2

private theorem digit_sum_suffix {n : ℕ} (h : n % 100 = 1) :
    (Nat.digits 10 n).sum = (Nat.digits 10 (n / 100)).sum + 1 := by
  by_cases hn : n = 1
  · subst n
    decide
  have hn0 : n ≠ 0 := by omega
  have hdiv : n / 10 ≠ 0 := by omega
  have hlast : n % 10 = 1 := by omega
  have hpenult : (n / 10) % 10 = 0 := by omega
  have hquot : n / 10 / 10 = n / 100 := by omega
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn0,
    Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hdiv, hlast, hpenult, hquot]
  simp [Nat.add_comm]

/-- If the two trailing digits are `01` and the number is `1` modulo `9`,
the original divisibility test is exactly a residue test on the remaining digits. -/
private theorem suffix_test {n : ℕ} (h100 : n % 100 = 1) (h9 : n % 9 = 1) :
    5 ∣ oddPart (Nat.digits 10 n).sum ↔ (Nat.digits 10 (n / 100)).sum % 45 = 9 := by
  have hquot : n / 100 % 9 = 0 := by omega
  have hdigit := Nat.modEq_nine_digits_sum (n / 100)
  change n / 100 % 9 = (Nat.digits 10 (n / 100)).sum % 9 at hdigit
  rw [five_dvd_oddPart, digit_sum_suffix h100]
  omega

private theorem coprime_to_moduli {p : ℕ} (hp : p.Prime) (h : 5 < p) :
    p.Coprime 100 ∧ p.Coprime 9 := by
  have h2 : ¬ p ∣ 2 := fun hd => (by omega : p ≠ 2)
    ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have h3 : ¬ p ∣ 3 := fun hd => (by omega : p ≠ 3)
    ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd)
  have h5 : ¬ p ∣ 5 := fun hd => (by omega : p ≠ 5)
    ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hd)
  refine ⟨hp.coprime_iff_not_dvd.mpr ?_, hp.coprime_iff_not_dvd.mpr ?_⟩
  · intro hd
    change p ∣ 2 ^ 2 * 5 ^ 2 at hd
    rcases hp.dvd_mul.mp hd with hd | hd
    · exact h2 (hp.dvd_of_dvd_pow hd)
    · exact h5 (hp.dvd_of_dvd_pow hd)
  · intro hd
    change p ∣ 3 ^ 2 at hd
    exact h3 (hp.dvd_of_dvd_pow hd)

private theorem pow_multiple {p b r : ℕ} (h : p ^ r ≡ 1 [MOD b]) (m : ℕ) :
    p ^ (r * m) ≡ 1 [MOD b] := by
  simpa only [pow_mul, one_pow] using h.pow m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a251964.main := by
  intro h₁ h₂ p hp
  by_cases hsmall : p ≤ 5
  · interval_cases p
    · exact (Nat.not_prime_zero hp).elim
    · exact (Nat.not_prime_one hp).elim
    · exact ⟨5, by decide, (five_dvd_oddPart _).mpr (by decide +kernel)⟩
    · exact ⟨20, by decide, (five_dvd_oddPart _).mpr (by decide +kernel)⟩
    · exact ((by decide : ¬ Nat.Prime 4) hp).elim
    · exact ⟨1, by decide, (five_dvd_oddPart _).mpr (by decide +kernel)⟩
  have hp5 : 5 < p := by omega
  obtain ⟨hc100, hc9⟩ := coprime_to_moduli hp hp5
  have hp40 : p ^ 40 ≡ 1 [MOD 100] := by
    simpa only [show Nat.totient 100 = 40 by decide] using Nat.ModEq.pow_totient hc100
  by_cases he : p % 9 = 1 ∨ p % 9 = 8
  · obtain ⟨m, hm, hs⟩ := h₁ p hp hp5 he
    have hr : p ≡ p % 9 [MOD 9] := by simp [Nat.ModEq]
    have hp9 : p ^ 40 ≡ 1 [MOD 9] := (hr.pow 40).trans (by
      rcases he with he | he <;> rw [he] <;> decide)
    exact ⟨40 * m, by omega, (suffix_test (pow_multiple hp40 m) (pow_multiple hp9 m)).mpr hs⟩
  · have hp1 : p % 9 ≠ 1 := fun h => he (Or.inl h)
    have hp8 : p % 9 ≠ 8 := fun h => he (Or.inr h)
    obtain ⟨m, hm, hs⟩ := h₂ p hp hp5 hp1 hp8
    have hp6 : p ^ 6 ≡ 1 [MOD 9] := by
      simpa only [show Nat.totient 9 = 6 by decide] using Nat.ModEq.pow_totient hc9
    have h100 : p ^ (120 * m) ≡ 1 [MOD 100] := by
      rw [show 120 * m = 40 * (3 * m) by omega]
      exact pow_multiple hp40 (3 * m)
    have h9 : p ^ (120 * m) ≡ 1 [MOD 9] := by
      rw [show 120 * m = 6 * (20 * m) by omega]
      exact pow_multiple hp6 (20 * m)
    exact ⟨120 * m, by omega, (suffix_test h100 h9).mpr hs⟩

end OMA.R_oeis_a251964_R1
