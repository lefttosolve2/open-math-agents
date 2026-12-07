import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1

-- Credit: @Cylonyx

/-!
# Coprime factors of the odd leg

The odd leg of the primitive Pythagorean triple is a perfect power.
Its coprime factors give two smaller bases, one of which can be a unit.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H3_R1

/-- The small factor is one. -/
def H1 : Prop :=
  ∀ a u i j p l : ℕ, 0 < a → Even a → 1 < u → Odd u → a.Coprime u →
    2 ≤ i → 2 ≤ j → 2 ≤ l → i.Coprime j →
    (¬ ∃ s : ℕ, 0 < s ∧ a = 2 ^ s) → 2 < p → p.Prime → p % 4 = 1 →
    (u : ℤ) ^ (2 * j) - 1 = 2 * (a : ℤ) ^ i →
    (u : ℤ) ^ (2 * j) + 1 ≠ 2 * (p : ℤ) ^ l

/-- Both factors are powers of nonunit odd bases. -/
def H2 : Prop :=
  ∀ a u v i j p l : ℕ, 0 < a → Even a → 1 < v → v < u →
    Odd u → Odd v → u.Coprime v → a.Coprime (u * v) →
    2 ≤ i → 2 ≤ j → 2 ≤ l → i.Coprime j →
    (¬ ∃ s : ℕ, 0 < s ∧ a = 2 ^ s) → 2 < p → p.Prime → p % 4 = 1 →
    (u : ℤ) ^ (2 * j) - (v : ℤ) ^ (2 * j) = 2 * (a : ℤ) ^ i →
    (u : ℤ) ^ (2 * j) + (v : ℤ) ^ (2 * j) ≠ 2 * (p : ℤ) ^ l

private theorem leg_factors_coprime {m n : ℕ} (hle : n ≤ m)
    (hcop : m.Coprime n) (hodd : (m + n) % 2 = 1) :
    (m + n).Coprime (m - n) := by
  apply Nat.coprime_of_dvd
  intro q hq hsum hdiff
  have hadd := Nat.dvd_add hsum hdiff
  have htwo : m + n + (m - n) = 2 * m := by omega
  rw [htwo] at hadd
  have hm : q ∣ m := by
    rcases hq.dvd_mul.mp hadd with hq2 | hm
    · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2
      subst q
      have := Nat.mod_eq_zero_of_dvd hsum
      omega
    · exact hm
  have hn : q ∣ n := by simpa using Nat.dvd_sub hsum hm
  exact hq.not_dvd_one ((show Nat.gcd m n = 1 from hcop) ▸ Nat.dvd_gcd hm hn)

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1.H3 := by
  intro h1 h2 a b i j p l m n ha _ hi hj hl hab hae _ ha2 _ hp hp' hp4 hij hn hnm hcop hpar hb he hpow
  let M := m.toNat
  let N := n.toNat
  have hmN : (M : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hnN : (N : ℤ) = n := Int.toNat_of_nonneg (by omega)
  have hNM : N < M := by omega
  have hN : 0 < N := by omega
  have hcopN : M.Coprime N := by
    rw [← hmN, ← hnN] at hcop
    exact hcop
  have hodd : (M + N) % 2 = 1 := by omega
  have hminusOdd : (M - N) % 2 = 1 := by omega
  have hcast : ((M - N : ℕ) : ℤ) = m - n := by
    rw [Nat.cast_sub hNM.le, hmN, hnN]
  have hprod : (M + N) * (M - N) = b ^ j := by
    exact_mod_cast (show (↑(M + N) : ℤ) * ↑(M - N) = (b : ℤ) ^ j by
      rw [Nat.cast_add, hmN, hnN, hcast, hb]
      ring)
  have hfac := leg_factors_coprime hNM.le hcopN hodd
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow
    (by rw [Nat.isUnit_iff, gcd_eq_nat_gcd]; exact hfac) hprod
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow
    (by rw [Nat.isUnit_iff, gcd_eq_nat_gcd]; exact hfac.symm)
    (by simpa only [mul_comm] using hprod : (M - N) * (M + N) = b ^ j)
  have huv : v < u := by
    by_contra! h
    have := Nat.pow_le_pow_left h j
    omega
  have hvpos : 0 < v := by
    by_contra! h
    have : v = 0 := by omega
    rw [this, zero_pow (by omega)] at hv
    omega
  have huodd : Odd u := by
    by_contra h
    have hue : Even u := Nat.not_odd_iff_even.mp h
    have hpw := (hue.pow_of_ne_zero (by omega : j ≠ 0)).two_dvd
    rw [← hu] at hpw
    have := Nat.mod_eq_zero_of_dvd hpw
    omega
  have hvodd : Odd v := by
    by_contra h
    have hve : Even v := Nat.not_odd_iff_even.mp h
    have hpw := (hve.pow_of_ne_zero (by omega : j ≠ 0)).two_dvd
    rw [← hv] at hpw
    have := Nat.mod_eq_zero_of_dvd hpw
    omega
  have hrootcop : u.Coprime v := by
    rw [hu, hv] at hfac
    exact (Nat.coprime_pow_left_iff (by omega) u v).mp
      ((Nat.coprime_pow_right_iff (by omega) (u ^ j) v).mp hfac)
  have hbroot : u * v = b := by
    rw [hu, hv, ← mul_pow] at hprod
    exact Nat.pow_left_injective (by omega) hprod
  rw [← hbroot] at hab
  have hui : (u : ℤ) ^ j = m + n := by
    exact_mod_cast (show (↑(u ^ j) : ℤ) = m + n by rw [← hu, Nat.cast_add, hmN, hnN])
  have hvi : (v : ℤ) ^ j = m - n := by
    rw [← Nat.cast_pow, ← hv, hcast]
  have hd :
      (u : ℤ) ^ (2 * j) - (v : ℤ) ^ (2 * j) = 2 * (a : ℤ) ^ i := by
    rw [Nat.mul_comm 2 j, pow_mul, pow_mul, hui, hvi, he]
    ring
  have hs :
      (u : ℤ) ^ (2 * j) + (v : ℤ) ^ (2 * j) = 2 * (p : ℤ) ^ l := by
    rw [Nat.mul_comm 2 j, pow_mul, pow_mul, hui, hvi, hpow]
    ring
  by_cases hv1 : v = 1
  · subst v
    simp only [mul_one] at hab
    simp only [Int.ofNat_one, one_pow] at hd hs
    exact h1 a u i j p l ha hae huv huodd hab hi hj hl hij ha2 hp hp' hp4 hd hs
  · exact h2 a u v i j p l ha hae (by omega) huv huodd hvodd hrootcop hab
      hi hj hl hij ha2 hp hp' hp4 hd hs

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H3_R1
