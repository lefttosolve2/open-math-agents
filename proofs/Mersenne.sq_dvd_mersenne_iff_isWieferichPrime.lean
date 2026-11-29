import FormalConjectures.Wikipedia.Mersenne

/-! Independent practice proof: for primes `q`, `p` with `p ∣ 2 ^ q - 1`,
`p ^ 2 ∣ 2 ^ q - 1` exactly when `p` is a Wieferich prime. -/

namespace OMA

/-- `2 ^ m - 1` divides `2 ^ n - 1` whenever `m` divides `n`. -/
lemma two_pow_sub_one_dvd {m n : ℕ} (h : m ∣ n) : 2 ^ m - 1 ∣ 2 ^ n - 1 := by
  have key := Nat.pow_sub_one_gcd_pow_sub_one 2 m n
  rw [Nat.gcd_eq_left h] at key
  rw [← key]
  exact Nat.gcd_dvd_right _ _

end OMA

theorem OMA.solution : type_of% @Mersenne.sq_dvd_mersenne_iff_isWieferichPrime := by
  intro q p hq hp hdvd
  have hM : mersenne q = 2 ^ q - 1 := rfl
  rw [hM] at hdvd ⊢
  -- `p` is odd, because `2 ^ q - 1` is odd.
  have hp2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨a, ha⟩ := hdvd
    obtain ⟨b, hb⟩ := dvd_pow_self 2 hq.ne_zero
    have hx : 1 ≤ 2 ^ q := Nat.one_le_two_pow
    generalize 2 ^ q = x at ha hb hx
    omega
  -- Fermat's little theorem: `p ∣ 2 ^ (p - 1) - 1`.
  have hfermat : p ∣ 2 ^ (p - 1) - 1 := by
    have h := Nat.ModEq.pow_totient ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
    rw [Nat.totient_prime hp] at h
    exact (Nat.modEq_iff_dvd' Nat.one_le_two_pow).1 h.symm
  -- The order of `2` modulo `p` is `q`, hence `q ∣ p - 1`.
  have hqp : q ∣ p - 1 := by
    have h := Nat.dvd_gcd hdvd hfermat
    rw [Nat.pow_sub_one_gcd_pow_sub_one] at h
    rcases (Nat.dvd_prime hq).1 (Nat.gcd_dvd_left q (p - 1)) with h1 | h1
    · rw [h1] at h
      exact absurd (Nat.le_of_dvd (by norm_num) h) (by have := hp.two_le; omega)
    · exact h1 ▸ Nat.gcd_dvd_right q (p - 1)
  constructor
  · -- `p ^ 2 ∣ 2 ^ q - 1 ∣ 2 ^ (p - 1) - 1`.
    exact fun h => ⟨hp, h.trans (two_pow_sub_one_dvd hqp)⟩
  · intro hw
    -- From `2 ^ q ≡ 1 (mod p)` we get `2 ^ (q * p) ≡ 1 (mod p ^ 2)`.
    have hlift : p ^ 2 ∣ 2 ^ (q * p) - 1 := by
      have h1 : (p : ℤ) ∣ (2 : ℤ) ^ q - 1 := by
        have := Int.natCast_dvd_natCast.2 hdvd
        rwa [Nat.cast_sub Nat.one_le_two_pow] at this
      have h3 := dvd_sub_pow_of_dvd_sub h1 1
      rw [← Int.natCast_dvd_natCast, Nat.cast_sub Nat.one_le_two_pow]
      simpa [pow_mul] using h3
    -- So `p ^ 2` divides `2 ^ g - 1` with `g = gcd (p - 1) (q * p)`, and `g ∣ q`.
    have h := Nat.dvd_gcd hw.sq_dvd_pow_sub_one hlift
    rw [Nat.pow_sub_one_gcd_pow_sub_one] at h
    refine h.trans (two_pow_sub_one_dvd ?_)
    have hcop : Nat.Coprime (Nat.gcd (p - 1) (q * p)) p := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
      intro hpg
      have := Nat.le_of_dvd (by have := hp.two_le; omega) (hpg.trans (Nat.gcd_dvd_left _ _))
      have := hp.two_le
      omega
    exact hcop.dvd_of_dvd_mul_right (Nat.gcd_dvd_right _ _)
