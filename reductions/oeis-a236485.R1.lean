import OMAStatements.S_oeis_a236485

-- Reduction oeis-a236485.R1 of A236485: Primes p such that gpf(lpf(m)-1) = gpf(gpf(m)-1), where m = 2^p-1 is Mersenne composite.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a236485_R1

open OMA.S_oeis_a236485 (T gpf)

/-- For all sufficiently large prime exponents with composite Mersenne number, at least one
of the two endpoint cofactors has a prime divisor greater than the exponent. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, B < p → p.Prime →
    let m : ℕ := 2 ^ p - 1
    ¬ m.Prime → p < gpf ((m.minFac - 1) / (2 * p)) ∨ p < gpf ((gpf m - 1) / (2 * p))

/-- The endpoint cofactors cannot share a greatest prime factor above the exponent. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime →
    let m : ℕ := 2 ^ p - 1
    ¬ m.Prime → p < gpf ((m.minFac - 1) / (2 * p)) →
      gpf ((m.minFac - 1) / (2 * p)) ≠ gpf ((gpf m - 1) / (2 * p))

private theorem gpf_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    gpf (a * b) = max (gpf a) (gpf b) := by
  rw [gpf, Nat.primeFactors_mul ha hb, Finset.sup_union]
  rfl

private theorem gpf_prime {p : ℕ} (hp : p.Prime) : gpf p = p := by
  simp [gpf, hp.primeFactors]

/-- The order of `2` modulo the prime divisor `q` is exactly `p`. For odd `p` this also gives
the usual divisibility by `2 * p`, since `q` is odd. -/
theorem mersenne_factor_congruence {p q : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (hq : q.Prime) (hd : q ∣ 2 ^ p - 1) : 2 * p ∣ q - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hpow : (2 : ZMod q) ^ p = 1 := by
    have hz := (ZMod.natCast_eq_zero_iff (2 ^ p - 1) q).2 hd
    have hle : 1 ≤ (2 : ℕ) ^ p := Nat.succ_le_of_lt (pow_pos (by decide) _)
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_two, Nat.cast_one] at hz
    exact sub_eq_zero.mp hz
  have hne : (2 : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow hp.ne_zero] at hpow
    exact zero_ne_one hpow
  have hq₂ : q ≠ 2 := by
    intro heq
    apply hne
    simpa using (ZMod.natCast_eq_zero_iff 2 q).2 (show q ∣ 2 by simp [heq])
  have hord : orderOf (2 : ZMod q) = p := by
    rcases (Nat.dvd_prime hp).1 (orderOf_dvd_of_pow_eq_one hpow) with h | h
    · have heq := orderOf_eq_one_iff.mp h
      have hzero : (1 : ZMod q) = 0 := by
        apply add_left_cancel (a := (1 : ZMod q))
        simpa only [one_add_one_eq_two, add_zero] using heq
      exact (one_ne_zero hzero).elim
    · exact h
  have hpd : p ∣ q - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hne
  have h2d : 2 ∣ q - 1 := even_iff_two_dvd.mp (hq.even_sub_one hq₂)
  exact ((Nat.coprime_primes Nat.prime_two hp).2 hp₂.symm).mul_dvd_of_dvd_of_dvd h2d hpd

/-- Remove the forced prime factors `2` and `p` before comparing the largest factors of
the two predecessors. -/
theorem gpf_mersenne_factor_sub_one {p q : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (hq : q.Prime) (hd : q ∣ 2 ^ p - 1) :
    gpf (q - 1) = max p (gpf ((q - 1) / (2 * p))) := by
  have hdiv := mersenne_factor_congruence hp hp₂ hq hd
  have hmul : 2 * p * ((q - 1) / (2 * p)) = q - 1 := Nat.mul_div_cancel' hdiv
  have hcofactor : (q - 1) / (2 * p) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hmul
    have := hq.two_le
    omega
  calc
    gpf (q - 1) = gpf (2 * p * ((q - 1) / (2 * p))) := congrArg gpf hmul.symm
    _ = max p (gpf ((q - 1) / (2 * p))) := by
      rw [gpf_mul (Nat.mul_ne_zero (by decide) hp.ne_zero) hcofactor,
        gpf_mul (by decide) hp.ne_zero,
        gpf_prime Nat.prime_two, gpf_prime hp, max_eq_right hp.two_le]

private theorem endpoint_formulas {p : ℕ} (hp : p.Prime) (hm : ¬ (2 ^ p - 1).Prime) :
    let m : ℕ := 2 ^ p - 1
    gpf (m.minFac - 1) = max p (gpf ((m.minFac - 1) / (2 * p))) ∧
    gpf (gpf m - 1) = max p (gpf ((gpf m - 1) / (2 * p))) := by
  have hp₂ : p ≠ 2 := by
    rintro rfl
    exact hm (by decide)
  let m : ℕ := 2 ^ p - 1
  change gpf (m.minFac - 1) = _ ∧ gpf (gpf m - 1) = _
  have hbig : 1 < m := by
    have ht : (2 : ℕ) ^ 1 < 2 ^ p := Nat.pow_lt_pow_right (by decide) hp.one_lt
    change 2 < 2 ^ p at ht
    dsimp [m]
    omega
  have hmax : gpf m ∈ m.primeFactors := by
    have hmem := Finset.sup_mem_of_nonempty (f := id) (Nat.nonempty_primeFactors.2 hbig)
    obtain ⟨q, hq, heq⟩ := hmem
    exact (show q = gpf m from heq) ▸ hq
  exact ⟨gpf_mersenne_factor_sub_one hp hp₂ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd m),
    gpf_mersenne_factor_sub_one hp hp₂ (Nat.prime_of_mem_primeFactors hmax)
      (Nat.dvd_of_mem_primeFactors hmax)⟩

private theorem smooth_endpoints (hexclude : H2) {p : ℕ} (ht : T p) :
    let m : ℕ := 2 ^ p - 1
    gpf ((m.minFac - 1) / (2 * p)) ≤ p ∧ gpf ((gpf m - 1) / (2 * p)) ≤ p := by
  obtain ⟨hp, hm, heq⟩ := ht
  obtain ⟨hsmall, hlarge⟩ := endpoint_formulas hp hm
  let m : ℕ := 2 ^ p - 1
  let a := gpf ((m.minFac - 1) / (2 * p))
  let b := gpf ((gpf m - 1) / (2 * p))
  change a ≤ p ∧ b ≤ p
  have hmax : max p a = max p b := hsmall.symm.trans (heq.trans hlarge)
  have ha : a ≤ p := by
    by_contra! hpa
    have hab : a = b := by omega
    exact hexclude p hp hm hpa hab
  exact ⟨ha, by omega⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236485.main := by
  rintro ⟨B, hbound⟩ hexclude
  constructor
  · apply (Set.finite_le_nat B).subset
    intro p hp
    change T p at hp
    change p ≤ B
    by_contra! hBp
    have ⟨ha, hb⟩ := smooth_endpoints hexclude hp
    exact (hbound p hBp hp.1 hp.2.1).elim (not_lt_of_ge ha) (not_lt_of_ge hb)
  · intro p hp
    have ⟨hsmall, _⟩ := endpoint_formulas hp.1 hp.2.1
    have ⟨ha, _⟩ := smooth_endpoints hexclude hp
    exact hsmall.trans (max_eq_left ha)

end OMA.R_oeis_a236485_R1
