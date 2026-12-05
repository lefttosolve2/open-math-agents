import OMAReductions.R_oeis_a080262_R1_H1_R1_H2_R1
import Mathlib

/-!
# Ko Chao's theorem, even base: `a ^ p + 1 = c ^ 2` has no solution for a prime `p ≥ 5`

Proof (Nagell + Chein).

* Nagell: `p ∣ c`.  Otherwise `a + 1` is coprime to the cofactor `(a ^ p + 1) / (a + 1)`, so
  `a + 1 = s ^ 2`, and `(c, a ^ ((p - 1) / 2))` solves the Pell equation `x² - (s² - 1) y² = 1`.
  Hence `a ^ m = yn n` (Mathlib's `Pell`), `n` is even as `yn n ≡ n (mod 2)`, so
  `a ^ m = 2 * xn k * yn k` with `xn k` coprime to `a`: `xn k = 1`, `k = 0`, `a ^ m = 0`.
* Chein: `c = 2 e + 1`, `4 e (e + 1) = a ^ p`; the odd one of `e`, `e + 1` is `β ^ p` and four
  times the even one is `(2 α) ^ p`.  Then `(β²) ^ p ∓ (2 α) ^ p = (β ^ p ∓ 2) ^ 2`, and
  `2 (β ^ p ∓ 2) = c ∓ 3` is prime to `p`.  So `β² ∓ 2 α` is coprime to its cofactor and is a
  square, which is impossible as `0 < α < β` puts it strictly between consecutive squares.
-/

namespace OMA.KoChaoEven

open Finset

theorem cofactor (X Y : ℤ) (p : ℕ) (hp : Odd p) :
    X ^ p + Y ^ p = (X + Y) * ∑ i ∈ range p, X ^ i * (-Y) ^ (p - 1 - i) := by
  have h := geom_sum₂_mul X (-Y) p
  rw [hp.neg_pow] at h
  linear_combination -h

theorem gcd_cofactor (X Y : ℤ) (p : ℕ) (hp : p.Prime) (hXY : IsCoprime X Y)
    (hnp : ¬ (p : ℤ) ∣ X + Y) :
    Int.gcd (X + Y) (∑ i ∈ range p, X ^ i * (-Y) ^ (p - 1 - i)) = 1 := by
  by_contra hg
  obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hg
  have h1 : (q : ℤ) ∣ X + Y := (Int.natCast_dvd_natCast.mpr hqg).trans (Int.gcd_dvd_left _ _)
  have h2 : (q : ℤ) ∣ ∑ i ∈ range p, X ^ i * (-Y) ^ (p - 1 - i) :=
    (Int.natCast_dvd_natCast.mpr hqg).trans (Int.gcd_dvd_right _ _)
  have h3 : (q : ℤ) ∣ (p : ℤ) * X ^ (p - 1) :=
    (dvd_geom_sum₂_iff_of_dvd_sub' (by simpa [sub_neg_eq_add] using h1)).mp h2
  have hqp := Nat.prime_iff_prime_int.mp hq
  rcases hqp.dvd_or_dvd h3 with h4 | h4
  · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (Int.natCast_dvd_natCast.mp h4)
    subst this
    exact hnp h1
  · have hX : (q : ℤ) ∣ X := hqp.dvd_of_dvd_pow h4
    have hY : (q : ℤ) ∣ Y := by
      have := dvd_sub h1 hX
      simpa using this
    exact hqp.not_isUnit (hXY.isUnit_of_dvd' hX hY)

/-- Nagell: `p ∣ c`. -/
theorem nagell (a c p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (ha2 : 2 ≤ a) (hae : Even a)
    (h : a ^ p + 1 = c ^ 2) : p ∣ c := by
  by_contra hpc
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hcof := cofactor (a : ℤ) 1 p hodd
  have hnp : ¬ (p : ℤ) ∣ (a : ℤ) + 1 := by
    intro hd
    have h1 : (p : ℤ) ∣ (c : ℤ) ^ 2 := by
      have : ((c : ℤ)) ^ 2 = (a : ℤ) ^ p + 1 ^ p := by rw [one_pow]; exact_mod_cast h.symm
      rw [this, hcof]
      exact Dvd.dvd.mul_right hd _
    have h2 : p ∣ c ^ 2 := by exact_mod_cast h1
    exact hpc (hp.dvd_of_dvd_pow h2)
  have hg := gcd_cofactor (a : ℤ) 1 p hp (isCoprime_one_right) hnp
  have heq : ((a : ℤ) + 1) * (∑ i ∈ range p, (a : ℤ) ^ i * (-1) ^ (p - 1 - i)) = (c : ℤ) ^ 2 := by
    rw [← hcof, one_pow]; exact_mod_cast h
  obtain ⟨a0, ha0 | ha0⟩ := Int.sq_of_gcd_eq_one hg heq
  swap
  · nlinarith [sq_nonneg a0, Int.natCast_nonneg a]
  set s := a0.natAbs with hsdef
  have hs' : ((s : ℤ)) ^ 2 = a0 ^ 2 := Int.natAbs_sq a0
  have hs : s * s = a + 1 := by
    have : ((s * s : ℕ) : ℤ) = ((a + 1 : ℕ) : ℤ) := by push_cast; rw [ha0, ← hs']; ring
    exact_mod_cast this
  have a1 : 1 < s := by
    by_contra hle
    have : s ≤ 1 := by omega
    have : s * s ≤ 1 * 1 := Nat.mul_le_mul this this
    omega
  have hdz := Pell.dz_val a1
  have hsz : (s : ℤ) * s = a + 1 := by exact_mod_cast hs
  have hd := Int.ofNat_inj.mp (hdz.trans (show Pell.az s * Pell.az s - 1 = ((a : ℕ) : ℤ) by
    simp only [Pell.az]; linarith))
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := hodd
  have hm0 : m ≠ 0 := by omega
  have hcc : c * c = a * a ^ m * a ^ m + 1 := by
    rw [← sq, ← h, hm]; ring
  obtain ⟨n, -, hyn⟩ := Pell.eq_pell a1 (x := c) (y := a ^ m) (by rw [hd, hcc]; simp)
  have hmod := Pell.yn_modEq_two a1 n
  rw [← hyn] at hmod
  have hev : a ^ m % 2 = 0 := Nat.even_iff.mp (hae.pow_of_ne_zero hm0)
  have hn2 : n % 2 = 0 := by
    have : a ^ m % 2 = n % 2 := hmod
    omega
  obtain ⟨k, rfl⟩ : ∃ k, n = k + k := ⟨n / 2, by omega⟩
  rw [Pell.yn_add] at hyn
  have hdvd : Pell.xn a1 k ∣ a ^ m := ⟨Pell.yn a1 k + Pell.yn a1 k, by rw [hyn]; ring⟩
  have hpk := Pell.pell_eq a1 k
  rw [hd] at hpk
  have hcop : Nat.Coprime (Pell.xn a1 k) a := by
    have h1 : Nat.gcd (Pell.xn a1 k) a ∣ Pell.xn a1 k * Pell.xn a1 k :=
      Dvd.dvd.mul_right (Nat.gcd_dvd_left _ _) _
    have h2 : Nat.gcd (Pell.xn a1 k) a ∣ a * Pell.yn a1 k * Pell.yn a1 k :=
      Dvd.dvd.mul_right (Dvd.dvd.mul_right (Nat.gcd_dvd_right _ _) _) _
    have := Nat.dvd_sub h1 h2
    rw [hpk] at this
    exact Nat.dvd_one.mp this
  have hx1 : Pell.xn a1 k = 1 := Nat.Coprime.eq_one_of_dvd (hcop.pow_right m) hdvd
  have hk := Pell.n_lt_xn a1 k
  have hk0 : k = 0 := by omega
  subst hk0
  simp at hyn
  omega

/-- Chein's descent step. -/
theorem chein (p α β : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hcop : Nat.Coprime β (2 * α))
    (hα : 1 ≤ α) (hαβ : α < β) (Z ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hZ : ((β : ℤ) ^ 2) ^ p + (ε * 2 * α) ^ p = Z ^ 2) (hpZ : ¬ (p : ℤ) ∣ Z) : False := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hc0 : IsCoprime (β : ℤ) ((2 * α : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hc1 : IsCoprime ((β : ℤ) ^ 2) (ε * 2 * α) := by
    have h1 : IsCoprime ((β : ℤ) ^ 2) (2 * (α : ℤ)) := by
      have := hc0.pow_left (m := 2)
      push_cast at this
      exact this
    rcases hε with rfl | rfl
    · simpa using h1
    · have := h1.neg_right
      rwa [show (-1 * 2 * (α : ℤ)) = -(2 * α) by ring]
  have hcof := cofactor ((β : ℤ) ^ 2) (ε * 2 * α) p hodd
  have hnp : ¬ (p : ℤ) ∣ (β : ℤ) ^ 2 + ε * 2 * α := by
    intro hd
    have h1 : (p : ℤ) ∣ Z ^ 2 := by
      rw [← hZ, hcof]
      exact Dvd.dvd.mul_right hd _
    exact hpZ ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h1)
  have hg := gcd_cofactor _ _ p hp hc1 hnp
  rw [hcof] at hZ
  obtain ⟨a0, ha0⟩ := Int.sq_of_gcd_eq_one hg hZ
  set n := a0.natAbs with hndef
  have hn' : ((n : ℤ)) ^ 2 = a0 ^ 2 := Int.natAbs_sq a0
  rw [← hn'] at ha0
  rcases hε with rfl | rfl
  · rcases ha0 with ha0 | ha0
    · have hn : β ^ 2 + 2 * α = n ^ 2 := by
        have : (((β ^ 2 + 2 * α : ℕ)) : ℤ) = ((n ^ 2 : ℕ) : ℤ) := by
          push_cast; rw [← ha0]; ring
        exact_mod_cast this
      have h1 : β < n := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (by omega)
      have h2 : n < β + 1 := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (by nlinarith)
      omega
    · nlinarith [sq_nonneg (n : ℤ), sq_nonneg (β : ℤ), Int.natCast_nonneg α]
  · rcases ha0 with ha0 | ha0
    · have hn : n ^ 2 + 2 * α = β ^ 2 := by
        have : (((n ^ 2 + 2 * α : ℕ)) : ℤ) = ((β ^ 2 : ℕ) : ℤ) := by
          push_cast; rw [← ha0]; ring
        exact_mod_cast this
      obtain ⟨b, rfl⟩ : ∃ b, β = b + 1 := ⟨β - 1, by omega⟩
      have h1 : n < b + 1 := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (by omega)
      have h2 : n ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    · have h1 : (α : ℤ) < β := by exact_mod_cast hαβ
      have h2 : (1 : ℤ) ≤ α := by exact_mod_cast hα
      nlinarith [sq_nonneg (n : ℤ), sq_nonneg ((β : ℤ) - 1)]

end OMA.KoChaoEven

open OMA.KoChaoEven in
theorem OMA.solution : OMA.R_oeis_a080262_R1_H1_R1_H2_R1.H3 := by
  intro a c p hp hp5 ha2 hae _ h
  have hpc := nagell a c p hp (by omega) ha2 hae h
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hap : Even (a ^ p) := hae.pow_of_ne_zero (by omega)
  have hcodd : Odd c := by
    by_contra hc
    have hc' : Even c := Nat.not_odd_iff_even.mp hc
    have : Even (c ^ 2) := hc'.pow_of_ne_zero (by norm_num)
    rw [← h] at this
    exact (Nat.not_even_iff_odd.mpr hap.add_one) this
  obtain ⟨e, rfl⟩ := hcodd
  have he : 4 * (e * (e + 1)) = a ^ p := by
    have : 4 * (e * (e + 1)) + 1 = a ^ p + 1 := by rw [h]; ring
    omega
  have hapos : 0 < a ^ p := Nat.pow_pos (by omega)
  have he1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with rfl | h0
    · simp at he; omega
    · exact h0
  have h32 : 32 ≤ 2 ^ p := by
    have : 2 ^ 5 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp5
    omega
  have hpc' : (p : ℤ) ∣ 2 * (e : ℤ) + 1 := by exact_mod_cast hpc
  have hp3 : ¬ (p : ℤ) ∣ 3 := by
    intro h3
    have : p ∣ 3 := by exact_mod_cast h3
    have := Nat.le_of_dvd (by norm_num) this
    omega
  rcases Nat.even_or_odd e with hee | heo
  · -- `e + 1 = β ^ p`, `4 e = (2 α) ^ p`
    have hcop : Nat.Coprime (e + 1) (4 * e) := by
      have h1 : Nat.Coprime (e + 1) 2 := Nat.coprime_two_right.mpr hee.add_one
      have h2 : Nat.Coprime (e + 1) e := by simp
      exact Nat.Coprime.mul_right (h1.pow_right 2) h2
    have hprod : (e + 1) * (4 * e) = a ^ p := by rw [← he]; ring
    obtain ⟨β, hβ⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop) hprod
    obtain ⟨γ, hγ⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm)
      (by rw [mul_comm]; exact hprod)
    have hγe : Even γ := by
      by_contra hc
      have : Odd (γ ^ p) := (Nat.not_even_iff_odd.mp hc).pow
      rw [← hγ] at this
      exact (Nat.not_even_iff_odd.mpr this) ⟨2 * e, by ring⟩
    obtain ⟨α, rfl⟩ : ∃ α, γ = 2 * α := ⟨γ / 2, by rcases hγe with ⟨t, rfl⟩; omega⟩
    have hcop' : Nat.Coprime β (2 * α) := by
      rw [hβ, hγ] at hcop
      exact (Nat.coprime_pow_right_iff hp.pos _ _).mp ((Nat.coprime_pow_left_iff hp.pos _ _).mp hcop)
    have hα : 1 ≤ α := by
      rcases Nat.eq_zero_or_pos α with rfl | h0
      · rw [mul_zero, zero_pow hp.ne_zero] at hγ; omega
      · exact h0
    have hαβ : α < β := by
      have h1 : (2 * α) ^ p < (2 * β) ^ p := by
        rw [← hγ, mul_pow, ← hβ]
        have : 4 * (e + 1) ≤ 2 ^ p * (e + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      have := lt_of_pow_lt_pow_left₀ p (Nat.zero_le _) h1
      omega
    have hβz : (β : ℤ) ^ p = e + 1 := by exact_mod_cast hβ.symm
    have hγz : (2 * (α : ℤ)) ^ p = 4 * e := by exact_mod_cast hγ.symm
    refine chein p α β hp hp5 hcop' hα hαβ ((e : ℤ) - 1) (-1) (Or.inr rfl) ?_ ?_
    · have : (-1 * 2 * (α : ℤ)) ^ p = -(2 * α) ^ p := by
        rw [show (-1 * 2 * (α : ℤ)) = -(2 * α) by ring, hodd.neg_pow]
      rw [this, ← pow_mul, mul_comm 2 p, pow_mul, hβz, hγz]; ring
    · intro hd
      apply hp3
      have h3 : (3 : ℤ) = (2 * (e : ℤ) + 1) - 2 * ((e : ℤ) - 1) := by ring
      rw [h3]
      exact dvd_sub hpc' (Dvd.dvd.mul_left hd 2)
  · -- `e = β ^ p`, `4 (e + 1) = (2 α) ^ p`
    have hcop : Nat.Coprime e (4 * (e + 1)) := by
      have h1 : Nat.Coprime e 2 := Nat.coprime_two_right.mpr heo
      have h2 : Nat.Coprime e (e + 1) := by simp
      exact Nat.Coprime.mul_right (h1.pow_right 2) h2
    have hprod : e * (4 * (e + 1)) = a ^ p := by rw [← he]; ring
    obtain ⟨β, hβ⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop) hprod
    obtain ⟨γ, hγ⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm)
      (by rw [mul_comm]; exact hprod)
    have hγe : Even γ := by
      by_contra hc
      have : Odd (γ ^ p) := (Nat.not_even_iff_odd.mp hc).pow
      rw [← hγ] at this
      exact (Nat.not_even_iff_odd.mpr this) ⟨2 * (e + 1), by ring⟩
    obtain ⟨α, rfl⟩ : ∃ α, γ = 2 * α := ⟨γ / 2, by rcases hγe with ⟨t, rfl⟩; omega⟩
    have hcop' : Nat.Coprime β (2 * α) := by
      rw [hγ, hβ] at hcop
      exact (Nat.coprime_pow_right_iff hp.pos _ _).mp ((Nat.coprime_pow_left_iff hp.pos _ _).mp hcop)
    have hα : 1 ≤ α := by
      rcases Nat.eq_zero_or_pos α with rfl | h0
      · rw [mul_zero, zero_pow hp.ne_zero] at hγ; omega
      · exact h0
    have hαβ : α < β := by
      have h1 : (2 * α) ^ p < (2 * β) ^ p := by
        rw [← hγ, mul_pow, ← hβ]
        have : 32 * e ≤ 2 ^ p * e := Nat.mul_le_mul_right _ h32
        omega
      have := lt_of_pow_lt_pow_left₀ p (Nat.zero_le _) h1
      omega
    have hβz : (β : ℤ) ^ p = e := by exact_mod_cast hβ.symm
    have hγz : (2 * (α : ℤ)) ^ p = 4 * (e + 1) := by exact_mod_cast hγ.symm
    refine chein p α β hp hp5 hcop' hα hαβ ((e : ℤ) + 2) 1 (Or.inl rfl) ?_ ?_
    · rw [one_mul, ← pow_mul, mul_comm 2 p, pow_mul, hβz, hγz]; ring
    · intro hd
      apply hp3
      have h3 : (3 : ℤ) = 2 * ((e : ℤ) + 2) - (2 * (e : ℤ) + 1) := by ring
      rw [h3]
      exact dvd_sub (Dvd.dvd.mul_left hd 2) hpc'
