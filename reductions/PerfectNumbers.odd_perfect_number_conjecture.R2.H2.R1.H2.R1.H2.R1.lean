import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R1_H2_R1

-- Credit: @para1lel

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R1_H2_R1_H2_R1

open ArithmeticFunction Finset

private def halfSigma (p e : ℕ) : ℕ := sigma 1 (p^e) / 2

private theorem geom_dvd_blocks (p b k : ℕ) :
    (∑ i ∈ range b, p^i) ∣ ∑ i ∈ range (b*k), p^i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add]
    refine dvd_add ih ?_
    simp only [pow_add, ← mul_sum]
    exact dvd_mul_left _ _

private theorem euler_sigma_even {p e : ℕ} (hp : p.Prime) (hp4 : p%4=1) (he4 : e%4=1) :
    2 * halfSigma p e = sigma 1 (p^e) := by
  have hlen : 2*((e+1)/2) = e+1 := by omega
  have hsum : 2 ∣ sigma 1 (p^e) := by
    rw [sigma_one_apply_prime_pow hp, ← hlen]
    refine dvd_trans ?_ (geom_dvd_blocks p 2 ((e+1)/2))
    simp only [show (2 : ℕ) = 1+1 by decide, sum_range_succ, sum_range_zero, zero_add,
      pow_zero, pow_one]
    exact ⟨(p+1)/2, by omega⟩
  exact Nat.mul_div_cancel' hsum

private theorem geom_coprime {p e : ℕ} (hp : p.Prime) : p.Coprime (sigma 1 (p^e)) := by
  rw [sigma_one_apply_prime_pow hp, sum_range_succ', pow_zero]
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  have htail : p ∣ ∑ i ∈ range e, p^(i+1) := by
    exact dvd_sum (fun i _ => dvd_pow_self p (by omega))
  have hone := Nat.dvd_sub h htail
  rw [Nat.add_sub_cancel_left, Nat.dvd_one] at hone
  exact hp.ne_one hone

private theorem euler_constraints {p e m : ℕ} (hp : p.Prime) (hp4 : p%4=1) (he4 : e%4=1)
    (hpm : ¬p ∣ m) (hperfect : Nat.Perfect (p^e*m^2)) :
    halfSigma p e ∣ m^2 ∧ p^e ∣ sigma 1 (m^2) ∧ ¬ Nat.Abundant (p^e * halfSigma p e) := by
  have hcop : (p^e).Coprime (m^2) := ((hp.coprime_iff_not_dvd.mpr hpm).pow_left e).pow_right 2
  have hfull : sigma 1 (p^e) * sigma 1 (m^2) = 2*(p^e*m^2) := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperfect.2).mp hperfect
  have heven := euler_sigma_even hp hp4 he4
  have hdvd : halfSigma p e ∣ sigma 1 (p^e) := by rw [← heven]; exact dvd_mul_left _ _
  have hhalfCoprime : p.Coprime (halfSigma p e) := (geom_coprime (e := e) hp).coprime_dvd_right hdvd
  have hbalance : halfSigma p e * sigma 1 (m^2) = p^e*m^2 := by
    rw [← heven, mul_assoc] at hfull
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hfull
  have hhalf : halfSigma p e ∣ m^2 := by
    apply (hhalfCoprime.pow_left e).symm.dvd_of_dvd_mul_left
    rw [← hbalance]
    exact dvd_mul_right _ _
  have hpower : p^e ∣ sigma 1 (m^2) := by
    apply (hhalfCoprime.pow_left e).dvd_of_dvd_mul_left
    rw [hbalance]
    exact dvd_mul_right _ _
  refine ⟨hhalf,hpower,fun hab => ?_⟩
  have hdiv : p^e*halfSigma p e ∣ p^e*m^2 := Nat.mul_dvd_mul_left _ hhalf
  have ha := hab.of_dvd hdiv hperfect.2.ne'
  have hs := (Nat.perfect_iff_sum_divisors_eq_two_mul hperfect.2).mp hperfect
  exact (Nat.abundant_iff_sum_divisors.mp ha).ne' hs

private theorem five_exponent_restriction {e m : ℕ} (he4 : e%4=1)
    (hhalf : halfSigma 5 e ∣ m^2) (h105 : ¬105 ∣ 5^e*m^2) : e%12=1 ∨ e%12=9 := by
  by_contra! hbad
  have hlen : 6*((e+1)/6) = e+1 := by omega
  have hsum : 42 ∣ sigma 1 (5^e) := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5), ← hlen]
    exact dvd_trans (by decide : 42 ∣ ∑ i ∈ range 6, (5:ℕ)^i) (geom_dvd_blocks 5 6 ((e+1)/6))
  have heven := euler_sigma_even (by decide : Nat.Prime 5) (by decide) he4
  rw [← heven] at hsum
  have h21 : 21 ∣ halfSigma 5 e := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hsum
  exact h105 (Nat.mul_dvd_mul (dvd_pow_self 5 (by omega)) (h21.trans hhalf))

/-- For the Euler prime 5, only two exponent classes remain. -/
def H1 : Prop := ∀ e m : ℕ, (e%12=1 ∨ e%12=9) → Odd m → 1 < m → ¬ 5 ∣ m →
  ¬105 ∣ 5^e*m^2 → halfSigma 5 e ∣ m^2 → 5^e ∣ sigma 1 (m^2) →
  ¬ Nat.Abundant (5^e*halfSigma 5 e) → ¬ Nat.Perfect (5^e*m^2)

/-- For the other Euler primes, the divisor-sum constraints must all hold. -/
def H2 : Prop := ∀ p e m : ℕ, p.Prime → p%4=1 → p ≠ 5 → e%4=1 → Odd m → 1 < m → ¬ p ∣ m →
  ¬105 ∣ p^e*m^2 → halfSigma p e ∣ m^2 → p^e ∣ sigma 1 (m^2) →
  ¬ Nat.Abundant (p^e*halfSigma p e) → ¬ Nat.Perfect (p^e*m^2)

theorem main : H1 → H2 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 p e m hp hp4 he4 hm hmgt hpm h105 hperfect
  obtain ⟨hhalf,hpow,hab⟩ := euler_constraints hp hp4 he4 hpm hperfect
  by_cases h : p = 5
  · subst p
    exact h1 e m (five_exponent_restriction he4 hhalf h105) hm hmgt hpm h105 hhalf hpow hab hperfect
  · exact h2 p e m hp hp4 h he4 hm hmgt hpm h105 hhalf hpow hab hperfect

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R1_H2_R1_H2_R1
