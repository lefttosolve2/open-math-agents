import Research.PrimePolynomialCompositeSieve

/-!
# Compatibility of extremal local factors in the A283450 sieve

Losing half of the unit residues at p forces 2n ≡ 1 modulo p and fixes the
gcd of n and p−1. When p divides q−1, those conditions at the two primes
are incompatible. At any prime where equality fails, at least two thirds
of the units actually survive.
-/

namespace PrimePolynomialLocalFactors

theorem half_iff (p n : ℕ) [Fact p.Prime] :
    p - 1 = 2 * localCount p n ↔
      p - 1 = 2 * n.gcd (p - 1) ∧ (n : ZMod p) + n = 1 := by
  have hp : p.Prime := Fact.out
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  have hg := Nat.gcd_pos_of_pos_right n hpos
  have hgle := Nat.le_of_dvd hpos (Nat.gcd_dvd_right n (p - 1))
  constructor
  · intro he
    unfold localCount at he
    dsimp only at he
    split at he
    · omega
    rename_i h
    have hn : 1 ≤ n := by
      by_contra! hn
      have : n = 0 := by omega
      exact h (Or.inl (this ▸ dvd_zero p))
    split at he
    · rename_i test
      have hd : p - 1 = 2 * n.gcd (p - 1) := by omega
      refine ⟨hd, ?_⟩
      have hquot : (p-1) / n.gcd (p-1) = 2 := by
        conv_lhs => lhs; rw [hd]
        exact Nat.mul_div_cancel _ hg
      rw [hquot, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow,
        Nat.cast_sub hn, Nat.cast_one, sq_eq_sq_iff_eq_or_eq_neg] at test
      rcases test with h | h
      · exact absurd (by linear_combination -h : (1 : ZMod p) = 0) one_ne_zero
      · linear_combination h
    · omega
  · rintro ⟨hd, he⟩
    have h0 : ¬ p ∣ n := by
      intro h
      rw [(ZMod.natCast_eq_zero_iff ..).2 h, zero_add] at he
      exact zero_ne_one he
    have hn : 1 ≤ n := by
      by_contra! hn
      have : n = 0 := by omega
      exact h0 (this ▸ dvd_zero p)
    have neg : ((n-1 : ℕ) : ZMod p) = -(n : ZMod p) := by
      rw [Nat.cast_sub hn, Nat.cast_one]
      linear_combination he
    have h1 : ¬ p ∣ n-1 := by
      intro h
      have hz := (ZMod.natCast_eq_zero_iff ..).2 h
      rw [neg, neg_eq_zero] at hz
      exact h0 ((ZMod.natCast_eq_zero_iff ..).1 hz)
    have hquot : (p-1) / n.gcd (p-1) = 2 := by
      conv_lhs => lhs; rw [hd]
      exact Nat.mul_div_cancel _ hg
    have test : (n - 1)^2 ≡ n^2 [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, neg, neg_sq]
    rw [localCount, if_neg (not_or.mpr ⟨h0,h1⟩), hquot, if_pos test]
    omega

theorem two_thirds_of_not_half (p n : ℕ) [Fact p.Prime] (h : p-1 ≠ 2 * localCount p n) :
    2 * (p - 1) ≤ 3 * localCount p n := by
  have hp : p.Prime := Fact.out
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  have half := half_units_survive p n
  unfold localCount at h half ⊢
  dsimp only at h half ⊢
  split <;> rename_i hbranch
  · rw [if_pos hbranch] at h half
    omega
  · rw [if_neg hbranch] at h half
    split <;> rename_i htest
    · rw [if_pos htest] at h half
      have hg := Nat.gcd_pos_of_pos_right n hpos
      have hle := Nat.le_of_dvd hpos (Nat.gcd_dvd_right n (p - 1))
      obtain ⟨d, hd⟩ := Nat.gcd_dvd_right n (p-1)
      have hd3 : 3 ≤ d := by
        by_contra! hsmall
        interval_cases d
        · rw [Nat.mul_zero] at hd
          omega
        · rw [Nat.mul_one] at hd
          omega
        · omega
      have hmul := Nat.mul_le_mul_left (n.gcd (p - 1)) hd3
      omega
    · omega

/-- If p divides q−1 and p is odd, the losses at p and q cannot both attain
their individual maxima. -/
theorem linked_primes (p q n : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : 3 ≤ p)
    (hdvd : p ∣ q - 1) : p - 1 ≠ 2 * localCount p n ∨ q - 1 ≠ 2 * localCount q n := by
  by_contra! h
  obtain ⟨_, he⟩ := (half_iff p n).1 h.1
  obtain ⟨hg, _⟩ := (half_iff q n).1 h.2
  rw [hg] at hdvd
  have h2 : ¬ p ∣ 2 := fun h => (Nat.le_of_dvd (by decide) h).not_gt hp
  have hpd := ((Fact.out : p.Prime).dvd_mul.mp hdvd).resolve_left h2
  have hz := (ZMod.natCast_eq_zero_iff ..).2 (hpd.trans (Nat.gcd_dvd_left n (q-1)))
  rw [hz, zero_add] at he
  exact zero_ne_one he

/-- A divisor of q−1 coprime to n limits the excluded fraction to at most 1/d. -/
theorem coprime_divisor_bound (q n d : ℕ) [Fact q.Prime] (hd : d ∣ q - 1) (hc : d.Coprime n) :
    (d - 1) * (q - 1) ≤ d * localCount q n := by
  have hq : q.Prime := Fact.out
  have hq1 : 0 < q - 1 := by have := hq.two_le; omega
  have hdpos := Nat.pos_of_dvd_of_pos hd hq1
  have hg := (hc.of_dvd_right (Nat.gcd_dvd_left n (q-1))).mul_dvd_of_dvd_of_dvd hd
    (Nat.gcd_dvd_right n (q-1))
  have hbound := Nat.le_of_dvd hq1 hg
  have hsum : q-1 ≤ localCount q n + n.gcd (q-1) := by
    unfold localCount
    dsimp only
    split
    · omega
    · split <;> omega
  have hscale := Nat.mul_le_mul_left d hsum
  rw [Nat.mul_add] at hscale
  rw [Nat.sub_mul, Nat.one_mul]
  omega

/-- If pᵉ divides q−1, at least (1−1/pᵉ)/2 of all units modulo pq survive,
uniformly in n. This improves the independent-prime guarantee of 1/4. -/
theorem linked_prime_power_bound (p q e n : ℕ) [Fact p.Prime] [Fact q.Prime] (he : 0 < e)
    (hdvd : p ^ e ∣ q - 1) :
    (p ^ e - 1) * (p * q).totient ≤ 2 * p ^ e * Nat.card (survivors (p*q) n) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hq1 : 0 < q - 1 := by have := hq.two_le; omega
  have hpd := (dvd_pow_self p he.ne').trans hdvd
  have hpq : p.Coprime q := (Nat.coprime_primes hp hq).2 (by
    have := Nat.le_of_dvd hq1 hpd
    omega)
  rw [survivors_mul hpq, survivors_eq_localCount, survivors_eq_localCount,
    Nat.totient_mul hpq, Nat.totient_prime hp, Nat.totient_prime hq]
  by_cases hn : p ∣ n
  · have hpall : localCount p n = p - 1 := by simp [localCount, hn]
    rw [hpall]
    have := Nat.mul_le_mul (show p ^ e - 1 ≤ p ^ e by omega) (half_units_survive q n)
    have := Nat.mul_le_mul_left (p-1) this
    nlinarith only [this]
  · have hqgood := coprime_divisor_bound q n (p^e) hdvd ((hp.coprime_iff_not_dvd.mpr hn).pow_left e)
    have hs := Nat.mul_le_mul (half_units_survive p n) hqgood
    nlinarith only [hs]

end PrimePolynomialLocalFactors

#print axioms PrimePolynomialLocalFactors.half_iff
#print axioms PrimePolynomialLocalFactors.two_thirds_of_not_half
#print axioms PrimePolynomialLocalFactors.linked_primes
#print axioms PrimePolynomialLocalFactors.linked_prime_power_bound
