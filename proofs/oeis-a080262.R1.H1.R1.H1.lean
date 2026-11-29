import OMAReductions.R_oeis_a080262_R1_H1_R1

-- Step oeis-a080262.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a080262.R1.H1.R1
-- Credit: @cee4rd
-- H1 := ∀ x : ℕ, IsPerfectPower x → IsPerfectPower (x + 1) →   ((∃ k : ℕ, x = 2 ^ k) ∨ (∃ k : ℕ, x + 1 = 2 ^ k)) → x = 8
--
-- For odd y and odd d the cofactor 1 + y + ... + y^(d-1) of y^d - 1 is odd, so if y^d - 1 is
-- plus or minus a power of two then so is y - 1, with the same exponent. That settles odd
-- exponents (y = c, and y = -a). Even exponents: a difference of squares, or a residue mod 4.

namespace ConsecutivePowers

open Finset

lemma odd_geom (y : ℤ) (d : ℕ) (hy : Odd y) (hd : Odd d) : Odd (∑ i ∈ range d, y ^ i) := by
  have h2 : (2 : ℤ) ∣ y - 1 := by
    obtain ⟨t, rfl⟩ := hy
    exact ⟨t, by ring⟩
  have h3 : (2 : ℤ) ∣ ∑ i ∈ range d, (y ^ i - 1) := by
    apply Finset.dvd_sum
    intro i _
    exact h2.trans (by simpa using sub_dvd_pow_sub_pow y 1 i)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range] at h3
  simp only [nsmul_eq_mul, mul_one] at h3
  obtain ⟨t, ht⟩ := h3
  obtain ⟨e, rfl⟩ := hd
  refine ⟨t + e, ?_⟩
  push_cast at ht ⊢
  linarith

lemma key (y : ℤ) (d k : ℕ) (hy : Odd y) (hd : Odd d)
    (hpow : (y ^ d - 1).natAbs = 2 ^ k) : (y - 1).natAbs = 2 ^ k := by
  have hS := odd_geom y d hy hd
  have hmul : (∑ i ∈ range d, y ^ i) * (y - 1) = y ^ d - 1 := geom_sum_mul y d
  have hn : (∑ i ∈ range d, y ^ i).natAbs * (y - 1).natAbs = 2 ^ k := by
    rw [← Int.natAbs_mul, hmul, hpow]
  have hodd : Odd (∑ i ∈ range d, y ^ i).natAbs := Int.natAbs_odd.mpr hS
  have hcop : Nat.Coprime (∑ i ∈ range d, y ^ i).natAbs (2 ^ k) :=
    Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr hodd)
  have h1 : (∑ i ∈ range d, y ^ i).natAbs = 1 :=
    Nat.Coprime.eq_one_of_dvd hcop (Dvd.intro _ hn)
  rw [h1, one_mul] at hn
  exact hn

lemma pow_gt (c d : ℕ) (hc : 2 ≤ c) (hd : 2 ≤ d) : c < c ^ d := by
  have h1 : c ^ 2 ≤ c ^ d := Nat.pow_le_pow_right (by omega) hd
  have h2 : c < c ^ 2 := by nlinarith
  omega

lemma no_two (c d : ℕ) (hc : 1 ≤ c) (hd : 2 ≤ d) : c ^ d ≠ 2 := by
  intro h
  by_cases hc1 : c = 1
  · rw [hc1, one_pow] at h
    omega
  · have := pow_gt c d (by omega) hd
    omega

end ConsecutivePowers

open ConsecutivePowers in
theorem OMA.solution : OMA.R_oeis_a080262_R1_H1_R1.H1 := by
  rintro x ⟨a, b, ha, hb, hab⟩ ⟨c, d, hc, hd, hcd⟩ (⟨k, hk⟩ | ⟨k, hk⟩)
  · -- x = 2 ^ k and x + 1 = c ^ d
    have hkpos : 0 < 2 ^ k := pow_pos (by norm_num) k
    have hc2 : 2 ≤ c := by
      by_contra h
      have hc1 : c = 1 := by omega
      rw [hc1, one_pow] at hcd
      omega
    have hk1 : 1 ≤ k := by
      by_contra h
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero] at hk
      rw [hk] at hcd
      exact no_two c d hc hd hcd
    have hcodd : Odd c := by
      have he : Even (2 ^ k) := Nat.even_pow.mpr ⟨even_two, by omega⟩
      have ho : Odd (c ^ d) := by
        rw [hcd, hk]
        exact he.add_one
      by_contra h
      exact (Nat.not_even_iff_odd.mpr ho) ((Nat.not_odd_iff_even.mp h).pow_of_ne_zero (by omega))
    rcases Nat.even_or_odd d with ⟨e, he⟩ | hdo
    · have hu : c ^ e * c ^ e = x + 1 := by rw [← pow_add, ← he, hcd]
      have hu2 : 2 ≤ c ^ e := le_trans hc2 (Nat.le_self_pow (by omega) c)
      obtain ⟨v, hv⟩ : ∃ v, c ^ e = v + 2 := ⟨c ^ e - 2, by omega⟩
      rw [hv] at hu
      have hring : (v + 1) * (v + 3) + 1 = (v + 2) * (v + 2) := by ring
      have hx : (v + 1) * (v + 3) = 2 ^ k := by omega
      obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro _ hx)
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro_left _ hx)
      have h4 : ∀ n : ℕ, 2 ^ (n + 1 + 1) = 4 * 2 ^ n := fun n => by ring
      have hv1 : v = 1 := by
        rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
          simp only [h4, pow_zero, pow_one, zero_add] at hi hj <;> omega
      subst hv1
      rw [hk, ← hx]
    · have e1 : (c : ℤ) ^ d = 2 ^ k + 1 := by
        have : c ^ d = 2 ^ k + 1 := by omega
        exact_mod_cast this
      have hkey := key (c : ℤ) d k (by exact_mod_cast hcodd) hdo (by
        rw [e1, add_sub_cancel_right, Int.natAbs_pow]
        rfl)
      have e2 : (c : ℤ) - 1 = ((c - 1 : ℕ) : ℤ) := by omega
      rw [e2, Int.natAbs_natCast] at hkey
      have := pow_gt c d hc2 hd
      omega
  · -- x + 1 = 2 ^ k and x = a ^ b
    by_cases ha1 : a = 1
    · rw [ha1, one_pow] at hab
      rw [← hab] at hcd
      exact absurd hcd (no_two c d hc hd)
    · have hgt := pow_gt a b (by omega) hb
      have hk2 : 2 ≤ k := by
        by_contra h
        have hk01 : k = 0 ∨ k = 1 := by omega
        rcases hk01 with h0 | h0 <;> rw [h0] at hk <;> norm_num at hk <;> omega
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      have h4 : 2 ^ (k' + 2) = 4 * 2 ^ k' := by ring
      have haodd : Odd a := by
        have ho : Odd (a ^ b) := by
          rw [hab]
          exact Nat.odd_iff.mpr (by omega)
        by_contra h
        exact (Nat.not_even_iff_odd.mpr ho) ((Nat.not_odd_iff_even.mp h).pow_of_ne_zero (by omega))
      rcases Nat.even_or_odd b with ⟨e, he⟩ | hbo
      · obtain ⟨t, ht⟩ : Odd (a ^ e) := haodd.pow
        have hsq : a ^ e * a ^ e = x := by rw [← pow_add, ← he, hab]
        rw [ht] at hsq
        have hring : (2 * t + 1) * (2 * t + 1) = 4 * (t * t + t) + 1 := by ring
        omega
      · have e1 : (-(a : ℤ)) ^ b - 1 = -((2 ^ (k' + 2) : ℕ) : ℤ) := by
          rw [Odd.neg_pow hbo]
          have h1 : (a : ℤ) ^ b = (x : ℤ) := by exact_mod_cast hab
          have h2 : (x : ℤ) + 1 = ((2 ^ (k' + 2) : ℕ) : ℤ) := by exact_mod_cast hk
          linarith
        have hkey := key (-(a : ℤ)) b (k' + 2) (Odd.neg (by exact_mod_cast haodd)) hbo (by
          rw [e1, Int.natAbs_neg, Int.natAbs_natCast])
        have e2 : -(a : ℤ) - 1 = -((a + 1 : ℕ) : ℤ) := by
          push_cast
          ring
        rw [e2, Int.natAbs_neg, Int.natAbs_natCast] at hkey
        omega
