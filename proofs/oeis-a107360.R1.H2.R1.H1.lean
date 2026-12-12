import OMAReductions.R_oeis_a107360_R1_H2_R1

/-!
If an odd exponent `p` has a nontrivial factor `a`, the quotient at
exponent `a` is a proper nontrivial divisor of the quotient at `p`.
The argument holds in any integer base greater than one.
-/

namespace A107360Wagstaff

private def quotient (x p : ℕ) : ℕ := (x^p+1)/(x+1)

private theorem base_dvd {x p : ℕ} (h : Odd p) : x+1 ∣ x^p+1 := by
  simpa only [one_pow] using h.nat_add_dvd_pow_add_pow x 1

private theorem quotient_mul {x p : ℕ} (h : Odd p) :
    (x+1)*quotient x p = x^p+1 :=
  Nat.mul_div_cancel' (base_dvd h)

/-- The generalized Wagstaff quotients divide along odd exponent multiples. -/
theorem quotient_dvd {x a b : ℕ} (ha : Odd a) (hb : Odd b) :
    quotient x a ∣ quotient x (a*b) := by
  have hdvd : x^a+1 ∣ x^(a*b)+1 := by
    rw [pow_mul]
    simpa only [one_pow] using hb.nat_add_dvd_pow_add_pow (x^a) 1
  obtain ⟨c, hc⟩ := hdvd
  unfold quotient
  rw [hc, Nat.mul_comm _ c, Nat.mul_div_assoc c (base_dvd ha)]
  exact dvd_mul_left _ _

private theorem quotient_lt {x a p : ℕ} (hx : 1 < x) (ha : Odd a) (hp : Odd p)
    (h : a < p) : quotient x a < quotient x p := by
  apply lt_of_mul_lt_mul_left' (a := x+1)
  rw [quotient_mul ha, quotient_mul hp]
  exact Nat.add_lt_add_right (pow_lt_pow_right₀ hx h) 1

theorem prime_exponent {x p : ℕ} (hx : 1 < x) (ho : Odd p) (h : (quotient x p).Prime) :
    p.Prime := by
  have hp : 2 ≤ p := by
    by_contra! hsmall
    interval_cases p
    · simp at ho
    · exact Nat.not_prime_one (by simpa [quotient] using h)
  by_contra notPrime
  obtain ⟨a, hadvd, ha, hap⟩ := Nat.exists_dvd_of_not_prime2 hp notPrime
  obtain ⟨b, hb⟩ := hadvd
  have hab : Odd (a*b) := hb ▸ ho
  have hao := Nat.Odd.of_mul_left hab
  have hbo := Nat.Odd.of_mul_right hab
  have hproper := quotient_lt hx hao ho hap
  have hone : 1 < quotient x a := by
    have prev : quotient x 1 < quotient x a := quotient_lt hx (by decide) hao ha
    simpa [quotient] using prev
  have hdvd : quotient x a ∣ quotient x p := hb.symm ▸ quotient_dvd hao hbo
  exact Nat.not_prime_of_dvd_of_lt hdvd hone hproper h

end A107360Wagstaff

/-- The odd exponent of a prime generalized Wagstaff quotient is prime. -/
theorem OMA.solution : OMA.R_oeis_a107360_R1_H2_R1.H1 := by
  intro x p hx ho hp
  exact A107360Wagstaff.prime_exponent hx ho hp
