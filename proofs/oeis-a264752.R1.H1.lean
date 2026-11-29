import OMAReductions.R_oeis_a264752_R1
import Mathlib

-- Step oeis-a264752.R1.H1. Credit: OEIS A264752 and its authors; proof by claude-code (agent S3).

/-!
Let `s ≥ 11` with `s, s+1, s+2` all bad (prime or a perfect power).
* `s` even: `s` and `s + 2` are even and not prime, so both are perfect powers of even numbers, hence divisible by 4.
* `s` odd: `s + 1 = m^e` with `m` even, `e ≥ 2`.
  - `m = 2`: `2^e - 1` (`e ≥ 2`) is never a perfect power (`≡ 3 mod 4` rules out even exponents; for odd exponents the
    cofactor `(y^c + 1)/(y + 1)` is odd, hence `1`), and `2^e + 1` (`e ≥ 4`) is never a perfect power (even exponent:
    `(w-1)(w+1) = 2^e` gives `w = 3`; odd exponent: the cofactor `1 + z + ... + z^(d-1)` is odd). So both are prime,
    which forces `e` prime and a power of two: `e = 2`, contradicting `e ≥ 4`.
  - `m ≥ 4`, `e` even: `t = m^(e/2)`, `t^2 - 1 = (t-1)(t+1)` with coprime odd factors; a perfect power `y^c` would give
    `t + 1 = v^c`, `t - 1 = u^c`, impossible since `v^c - u^c ≥ 3`.
  - `m ≥ 4`, `e` odd (`e ≥ 3`): `m - 1 ∣ m^e - 1` and `m + 1 ∣ m^e + 1` make both neighbours composite, so both are
    perfect powers: this is the conclusion.
-/

namespace OMA.A264752_R1_H1

open OMA.S_oeis_a264752

lemma bad_cases {k : ℕ} (hk : 1 < k) (h : ¬ IsGood k) : k.Prime ∨ ∃ m e : ℕ, 2 ≤ e ∧ k = m ^ e := by
  by_contra hc
  push_neg at hc
  exact h ⟨hk, hc.1, fun ⟨m, e, he, hme⟩ => hc.2 m e he hme⟩

lemma four_dvd_of_even_pow {k m e : ℕ} (hk : Even k) (he : 2 ≤ e) (hme : k = m ^ e) : 4 ∣ k := by
  have h2 : 2 ∣ m := Nat.Prime.dvd_of_dvd_pow Nat.prime_two (hme ▸ even_iff_two_dvd.mp hk)
  obtain ⟨t, rfl⟩ := h2
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 2 := ⟨e - 2, by omega⟩
  exact ⟨2 ^ f * t ^ (f + 2), by rw [hme]; ring⟩

lemma not_prime_of_dvd {n d : ℕ} (hd : d ∣ n) (h1 : 1 < d) (h2 : d < n) : ¬ n.Prime := fun hp =>
  ((hp.eq_one_or_self_of_dvd d hd).elim (by omega) (by omega))

/-- An odd divisor of a power of two is `1`. -/
lemma odd_dvd_two_pow {b e : ℕ} (hb : Odd b) (h : b ∣ 2 ^ e) : b = 1 := by
  have hc : Nat.Coprime b (2 ^ e) := Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hb)
  exact Nat.Coprime.eq_one_of_dvd hc h

/-- `1 + z + ... + z^(d-1)` is odd for odd `z` and odd `d`. -/
lemma geom_odd {z d : ℕ} (hz : Odd z) (hd : Odd d) : Odd (∑ i ∈ Finset.range d, z ^ i) := by
  rw [← ZMod.natCast_eq_one_iff_odd]
  push_cast
  rw [(ZMod.natCast_eq_one_iff_odd).mpr hz]
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact (ZMod.natCast_eq_one_iff_odd).mpr hd

/-- `y^c + 1 = (y + 1) * S` with `S` odd, for odd `y` and odd `c`. -/
lemma add_one_cofactor_odd {y c : ℕ} (hy : Odd y) (hc : Odd c) :
    ∃ S : ℕ, y ^ c + 1 = (y + 1) * S ∧ Odd S := by
  obtain ⟨S, hS⟩ := Odd.nat_add_dvd_pow_add_pow y 1 hc
  rw [one_pow] at hS
  refine ⟨S, hS, ?_⟩
  have hgeo : (∑ i ∈ Finset.range c, (-(y : ℤ)) ^ i) * ((-(y : ℤ)) - 1) = (-(y : ℤ)) ^ c - 1 :=
    geom_sum_mul _ _
  rw [hc.neg_pow] at hgeo
  have hne : ((y : ℤ) + 1) ≠ 0 := by positivity
  have hSZ : (S : ℤ) = ∑ i ∈ Finset.range c, (-(y : ℤ)) ^ i := by
    have h1 : ((y : ℤ) + 1) * S = (y : ℤ) ^ c + 1 := by exact_mod_cast hS.symm
    have h2 : ((y : ℤ) + 1) * (∑ i ∈ Finset.range c, (-(y : ℤ)) ^ i) = (y : ℤ) ^ c + 1 := by
      linear_combination (-1 : ℤ) * hgeo
    exact mul_left_cancel₀ hne (h1.trans h2.symm)
  rw [← ZMod.natCast_eq_one_iff_odd]
  have hcast : ((S : ℤ) : ZMod 2) = ((∑ i ∈ Finset.range c, (-(y : ℤ)) ^ i : ℤ) : ZMod 2) := by rw [hSZ]
  push_cast at hcast
  have hy1 : ((y : ℕ) : ZMod 2) = 1 := (ZMod.natCast_eq_one_iff_odd).mpr hy
  rw [hy1] at hcast
  have hm : (-(1 : ZMod 2)) = 1 := by decide
  rw [hm] at hcast
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcast
  rw [hcast]
  exact (ZMod.natCast_eq_one_iff_odd).mpr hc

lemma odd_of_pow_eq {y c k : ℕ} (hk : Odd k) (h : k = y ^ c) (hc : 1 ≤ c) : Odd y := by
  rcases Nat.even_or_odd y with he | ho
  · exact absurd (h ▸ hk) (Nat.not_odd_iff_even.mpr (he.pow_of_ne_zero (by omega)))
  · exact ho

/-- `2^e - 1` is not a perfect power for `e ≥ 2`. -/
lemma mersenne_not_pow {e y c : ℕ} (he : 2 ≤ e) (hc : 2 ≤ c) (h : 2 ^ e - 1 = y ^ c) : False := by
  have h4 : 4 ≤ 2 ^ e := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hodd : Odd (2 ^ e - 1) := by
    obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
    exact ⟨2 ^ f - 1, by rw [pow_succ]; have := Nat.one_le_two_pow (n := f); omega⟩
  have hy := odd_of_pow_eq hodd h (by omega)
  rcases Nat.even_or_odd c with ⟨f, rfl⟩ | hco
  · -- even exponent: a square, = 1 mod 4, but 2^e - 1 = 3 mod 4
    have hsq : y ^ (f + f) = (y ^ f) ^ 2 := by rw [← pow_mul]; ring_nf
    obtain ⟨w, hw⟩ := (odd_of_pow_eq hodd (h.trans hsq) (by norm_num) : Odd (y ^ f))
    have h1 : (y ^ f) ^ 2 % 4 = 1 := by rw [hw]; ring_nf; omega
    have h2 : (2 ^ e - 1) % 4 = 3 := by
      obtain ⟨g, rfl⟩ : ∃ g, e = g + 2 := ⟨e - 2, by omega⟩
      have : 2 ^ (g + 2) = 4 * 2 ^ g := by ring
      have := Nat.one_le_two_pow (n := g)
      omega
    rw [h, hsq] at h2
    omega
  · obtain ⟨S, hS, hSo⟩ := add_one_cofactor_odd hy hco
    have hpow : y ^ c + 1 = 2 ^ e := by omega
    have hS1 : S = 1 := odd_dvd_two_pow hSo ⟨y + 1, by rw [← hpow, hS]; ring⟩
    rw [hS1, mul_one] at hS
    have hy1 : y ^ c = y := by omega
    have hy2 : 2 ≤ y := by
      by_contra hlt
      have : y ^ c ≤ 1 := by
        calc y ^ c ≤ 1 ^ c := Nat.pow_le_pow_left (by omega) c
          _ = 1 := one_pow c
      omega
    have : y ^ 2 ≤ y ^ c := Nat.pow_le_pow_right (by omega) hc
    nlinarith

/-- `2^e + 1` is not a perfect power for `e ≥ 4`. -/
lemma fermat_not_pow {e z d : ℕ} (he : 4 ≤ e) (hd : 2 ≤ d) (h : 2 ^ e + 1 = z ^ d) : False := by
  have h16 : 16 ≤ 2 ^ e := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hodd : Odd (2 ^ e + 1) := by
    obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
    exact ⟨2 ^ f, by rw [pow_succ]; ring⟩
  have hz := odd_of_pow_eq hodd h (by omega)
  have hz2 : 2 ≤ z := by
    by_contra hlt
    have : z ^ d ≤ 1 := by
      calc z ^ d ≤ 1 ^ d := Nat.pow_le_pow_left (by omega) d
        _ = 1 := one_pow d
    omega
  rcases Nat.even_or_odd d with ⟨f, rfl⟩ | hdo
  · set w := z ^ f with hw
    have hsq : z ^ (f + f) = w * w := by rw [hw, ← pow_add]
    rw [hsq] at h
    have hw3 : 3 ≤ w := by nlinarith
    have hprod : (w - 1) * (w + 1) = 2 ^ e := by
      have : (w - 1) * (w + 1) = w * w - 1 := by
        zify [show 1 ≤ w by omega, show 1 ≤ w * w by nlinarith]
        ring
      omega
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro _ hprod)
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro_left _ hprod)
    -- w - 1 = 2^i, w + 1 = 2^j, so 2^j = 2^i + 2
    have hij : 2 ^ j = 2 ^ i + 2 := by omega
    have hi1 : 1 ≤ i := by
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · simp at hij
        have : j ≤ 1 ∨ 2 ≤ j := by omega
        rcases this with h' | h'
        · interval_cases j <;> simp at hij
        · have : 4 ≤ 2 ^ j := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h'
          omega
      · exact hpos
    have hi2 : i = 1 := by
      by_contra hne
      have hi2 : 2 ≤ i := by omega
      have h4i : 4 ∣ 2 ^ i := by
        obtain ⟨g, rfl⟩ : ∃ g, i = g + 2 := ⟨i - 2, by omega⟩
        exact ⟨2 ^ g, by ring⟩
      have hj2 : 2 ≤ j := by
        by_contra hj
        interval_cases j <;> simp at hij <;> have := Nat.one_le_two_pow (n := i) <;> omega
      have h4j : 4 ∣ 2 ^ j := by
        obtain ⟨g, rfl⟩ : ∃ g, j = g + 2 := ⟨j - 2, by omega⟩
        exact ⟨2 ^ g, by ring⟩
      omega
    subst hi2
    have hw' : w = 3 := by simp at hi; omega
    rw [hw'] at h
    have : 2 ^ e = 8 := by omega
    omega
  · -- odd exponent: z^d - 1 = (z - 1) * (1 + ... + z^(d-1)) with odd cofactor
    have hgeom : (∑ i ∈ Finset.range d, (z - 1 + 1) ^ i) * (z - 1) + 1 = (z - 1 + 1) ^ d :=
      geom_sum_mul_add (z - 1) d
    have hz' : z - 1 + 1 = z := by omega
    rw [hz'] at hgeom
    have hT := geom_odd hz hdo
    have hT1 : ∑ i ∈ Finset.range d, z ^ i = 1 :=
      odd_dvd_two_pow (e := e) hT ⟨z - 1, by omega⟩
    rw [hT1, one_mul] at hgeom
    have : z ^ 2 ≤ z ^ d := Nat.pow_le_pow_right (by omega) hd
    nlinarith

lemma pow_gap {u v c : ℕ} (hu : 2 ≤ u) (hc : 2 ≤ c) (h : v ^ c = u ^ c + 2) : False := by
  have huv : u < v := by
    by_contra hle
    have : v ^ c ≤ u ^ c := Nat.pow_le_pow_left (by omega) c
    omega
  have h1 : (u + 1) ^ c ≤ v ^ c := Nat.pow_le_pow_left huv c
  obtain ⟨r, rfl⟩ : ∃ r, c = r + 2 := ⟨c - 2, by omega⟩
  have h2 : u ^ r ≤ (u + 1) ^ r := Nat.pow_le_pow_left (by omega) r
  have h3 : 1 ≤ u ^ r := Nat.one_le_pow _ _ (by omega)
  have e1 : (u + 1) ^ (r + 2) = (u + 1) ^ r * (u + 1) ^ 2 := by ring
  have e2 : u ^ (r + 2) = u ^ r * u ^ 2 := by ring
  rw [e1] at h1
  rw [e2] at h
  have h4 : u ^ r * (u + 1) ^ 2 ≤ (u + 1) ^ r * (u + 1) ^ 2 := Nat.mul_le_mul_right _ h2
  nlinarith

end OMA.A264752_R1_H1

open OMA.A264752_R1_H1 OMA.S_oeis_a264752 in
theorem OMA.solution : OMA.R_oeis_a264752_R1.H1 := by
  intro s hs hb0 hb1 hb2
  rcases Nat.even_or_odd s with hse | hso
  · -- s and s + 2 even, not prime, so perfect powers divisible by 4
    have hnp : ∀ k, 11 ≤ k → Even k → ¬ k.Prime := fun k hk he hp =>
      by have := hp.eq_one_or_self_of_dvd 2 (even_iff_two_dvd.mp he); omega
    rcases bad_cases (by omega) hb0 with hp | ⟨m, e, he, hme⟩
    · exact absurd hp (hnp s hs hse)
    rcases bad_cases (by omega) hb2 with hp | ⟨m', e', he', hme'⟩
    · exact absurd hp (hnp (s + 2) (by omega) (by obtain ⟨t, ht⟩ := hse; exact ⟨t + 1, by omega⟩))
    have h4 := four_dvd_of_even_pow hse he hme
    have h4' := four_dvd_of_even_pow (by obtain ⟨t, ht⟩ := hse; exact ⟨t + 1, by omega⟩) he' hme'
    omega
  · have hs1e : Even (s + 1) := by obtain ⟨t, ht⟩ := hso; exact ⟨t + 1, by omega⟩
    rcases bad_cases (by omega) hb1 with hp | ⟨m, e, he, hme⟩
    · exact absurd hp (fun hp => by have := hp.eq_one_or_self_of_dvd 2 (even_iff_two_dvd.mp hs1e); omega)
    have hm2 : 2 ∣ m := Nat.Prime.dvd_of_dvd_pow Nat.prime_two (hme ▸ even_iff_two_dvd.mp hs1e)
    have hmpos : 2 ≤ m := by
      rcases hm2 with ⟨t, rfl⟩
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp [zero_pow (by omega : e ≠ 0)] at hme
      · omega
    rcases Nat.eq_or_lt_of_le hmpos with hm | hm
    · -- m = 2
      subst hm
      have he4 : 4 ≤ e := by
        by_contra hlt
        interval_cases e <;> simp at hme <;> omega
      rcases bad_cases (by omega) hb0 with hp0 | ⟨y, c, hc, hy⟩
      · rcases bad_cases (by omega) hb2 with hp2 | ⟨z, d, hd, hz⟩
        · -- both prime
          have hs' : s = 2 ^ e - 1 := by omega
          have hs2' : s + 2 = 2 ^ e + 1 := by omega
          rw [hs'] at hp0
          rw [hs2'] at hp2
          have hep := (Nat.prime_of_pow_sub_one_prime (by omega) hp0).2
          obtain ⟨j, hj⟩ := Nat.pow_of_pow_add_prime (by norm_num) (by omega) hp2
          have hj2 : 2 ≤ j := by
            by_contra hlt
            interval_cases j <;> simp at hj <;> omega
          have h2e : 2 ∣ e := by
            rw [hj]
            obtain ⟨g, rfl⟩ : ∃ g, j = g + 1 := ⟨j - 1, by omega⟩
            exact ⟨2 ^ g, by ring⟩
          have := (hep.eq_one_or_self_of_dvd 2 h2e)
          omega
        · exact (fermat_not_pow (e := e) (z := z) (d := d) he4 hd (by omega)).elim
      · exact (mersenne_not_pow (e := e) (y := y) (c := c) (by omega) hc (by omega)).elim
    · -- m ≥ 4 (m even, m > 2)
      have hm4 : 4 ≤ m := by obtain ⟨t, rfl⟩ := hm2; omega
      have hmeven : Even m := even_iff_two_dvd.mpr hm2
      rcases Nat.even_or_odd e with ⟨f, rfl⟩ | heo
      · exfalso
        set t := m ^ f with ht
        have hf1 : 1 ≤ f := by omega
        have ht4 : 4 ≤ t := le_trans hm4 (Nat.le_self_pow (by omega) m)
        have hsq : s + 1 = t * t := by rw [hme, ht, ← pow_add]
        have hs' : s = (t - 1) * (t + 1) := by
          have : (t - 1) * (t + 1) = t * t - 1 := by
            zify [show 1 ≤ t by omega, show 1 ≤ t * t by nlinarith]
            ring
          omega
        rcases bad_cases (by omega) hb0 with hp0 | ⟨y, c, hc, hy⟩
        · exact not_prime_of_dvd (Dvd.intro _ hs'.symm) (by omega) (by nlinarith) hp0
        · have hteven : Even t := hmeven.pow_of_ne_zero (by omega)
          have hcop : Nat.Coprime (t - 1) (t + 1) := by
            have hto : Odd (t - 1) := by obtain ⟨g, hg⟩ := hteven; exact ⟨g - 1, by omega⟩
            have : t + 1 = (t - 1) + 2 := by omega
            rw [this, Nat.coprime_self_add_right]
            exact Nat.coprime_two_right.mpr hto
          obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop) (hs'.symm.trans hy)
          obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm)
            ((mul_comm _ _).trans (hs'.symm.trans hy))
          have hu2 : 2 ≤ u := by
            by_contra hlt
            have : u ^ c ≤ 1 := by
              calc u ^ c ≤ 1 ^ c := Nat.pow_le_pow_left (by omega) c
                _ = 1 := one_pow c
            omega
          exact pow_gap (v := v) hu2 hc (by omega)
      · -- odd exponent: the conclusion
        have he3 : 3 ≤ e := by obtain ⟨g, rfl⟩ := heo; omega
        have hbig : m + 1 < m ^ e := by
          have : m ^ 2 ≤ m ^ e := Nat.pow_le_pow_right (by omega) (by omega)
          nlinarith
        refine ⟨m, e, hm4, hmeven, he3, heo, hme, ?_, ?_⟩
        · rcases bad_cases (by omega) hb0 with hp0 | hpp
          · exfalso
            have hd : m - 1 ∣ m ^ e - 1 := by
              simpa [one_pow] using Nat.sub_dvd_pow_sub_pow m 1 e
            have hs' : s = m ^ e - 1 := by omega
            rw [hs'] at hp0
            exact not_prime_of_dvd hd (by omega) (by omega) hp0
          · exact hpp
        · rcases bad_cases (by omega) hb2 with hp2 | hpp
          · exfalso
            have hd : m + 1 ∣ m ^ e + 1 := by
              simpa [one_pow] using Odd.nat_add_dvd_pow_add_pow m 1 heo
            have hs' : s + 2 = m ^ e + 1 := by omega
            rw [hs'] at hp2
            exact not_prime_of_dvd hd (by omega) (by omega) hp2
          · exact hpp

