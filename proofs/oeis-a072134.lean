import OMAStatements.S_oeis_a072134
import Mathlib

namespace LTS_A072134

open OMA.S_oeis_a072134 PowerSeries

theorem v_closed (k : ℕ) : v k = 6 * 3^k - 1 := by
  induction k with
  | zero => norm_num [v]
  | succ k ih => rw [v, ih, pow_succ]; ring

theorem a_even (k : ℕ) (hk : 1 ≤ k) : a (2*k+2) = v k := by
  have hk0 : k ≠ 0 := by omega
  simp [a, hk0, show 2*k+2 ≠ 0 by omega, show 2*k+2 ≠ 1 by omega, show 2*k+2 ≠ 2 by omega,
    show (2*k+2)/2-1 = k by omega, show (2*k+2)%2 = 0 by omega]

theorem a_odd (k : ℕ) : a (2*k+3) = v k + 2 := by
  simp [a, show 2*k+3 ≠ 0 by omega, show 2*k+3 ≠ 1 by omega, show 2*k+3 ≠ 2 by omega,
    show (2*k+3)/2-1 = k by omega, show (2*k+3)%2 = 1 by omega]

theorem two_step (n : ℕ) (hn : 3 ≤ n) : a (n+2) = 3*a n + 2*(-1 : ℤ)^n := by
  let k := n/2-1
  by_cases h : n%2=0
  · have hk : 1 ≤ k := by dsimp [k]; omega
    have h0 : n = 2*k+2 := by dsimp [k]; omega
    have h2 : n+2 = 2*(k+1)+2 := by omega
    have hsign : (-1 : ℤ)^n = 1 := by rw [h0, pow_add, pow_mul]; norm_num
    rw [hsign, h2, a_even (k+1) (by omega), h0, a_even k hk, v]
    ring
  · have h0 : n = 2*k+3 := by dsimp [k]; omega
    have h2 : n+2 = 2*(k+1)+3 := by omega
    have hsign : (-1 : ℤ)^n = -1 := by rw [h0, pow_add, pow_mul]; norm_num
    rw [hsign, h2, a_odd, h0, a_odd, v]
    ring

theorem recurrence (n : ℕ) (hn : 5 < n) :
    a n = -a (n-1) + 3*a (n-2) + 3*a (n-3) := by
  have h0 := two_step (n-2) (by omega)
  have h1 := two_step (n-3) (by omega)
  have hs : (-1 : ℤ)^(n-2) = -((-1 : ℤ)^(n-3)) := by
    rw [show n-2 = n-3+1 by omega, pow_succ]
    ring
  rw [show n-2+2 = n by omega, hs] at h0
  rw [show n-3+2 = n-1 by omega] at h1
  linarith

theorem closed (n : ℕ) (hn : 2 < n) :
    (a n : ℝ) = -(-1:ℝ)^n + (3:ℝ)^(((n:ℝ)-1)/2) *
        (1-(-1:ℝ)^n+Real.sqrt 3+(-1:ℝ)^n*Real.sqrt 3) := by
  let k := n/2-1
  by_cases h : n%2=0
  · have hk : 1 ≤ k := by dsimp [k]; omega
    have h0 : n = 2*k+2 := by dsimp [k]; omega
    have he : (((2*k+2 : ℕ) : ℝ)-1)/2 = (k:ℝ)+1/2 := by push_cast; ring
    have hsign : (-1 : ℝ)^(2*k+2) = 1 := by rw [pow_add, pow_mul]; norm_num
    rw [h0, a_even k hk, v_closed, hsign, he, Real.rpow_add (by norm_num : 0 < (3:ℝ)),
      Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    push_cast
    have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination -2*(3:ℝ)^k * hs
  · have h0 : n = 2*k+3 := by dsimp [k]; omega
    have he : (((2*k+3 : ℕ) : ℝ)-1)/2 = ((k+1 : ℕ) : ℝ) := by push_cast; ring
    have hsign : (-1 : ℝ)^(2*k+3) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [h0, a_odd, v_closed, hsign, he, Real.rpow_natCast, pow_succ]
    push_cast
    ring

theorem c_nat (n : ℕ) : PowerSeries.C (n : ℤ) = (n : PowerSeries ℤ) :=
  map_natCast (PowerSeries.C (R := ℤ)) n

theorem scaled_coeff (s : PowerSeries ℤ) (c : ℤ) (n i : ℕ) :
    coeff n ((PowerSeries.C c * X ^ i)*s) =
      if i ≤ n then c * coeff (n-i) s else 0 := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

theorem generating :
    (1+X)*(1-3*X^2)*PowerSeries.mk a =
      (3+8*X+2*X^2-11*X^3-9*X^4-3*X^5 : PowerSeries ℤ) := by
  have hp : ((1+X)*(1-3*X^2) : PowerSeries ℤ) =
      1+PowerSeries.C 1 * X^1-PowerSeries.C 3 * X^2-PowerSeries.C 3 * X^3 := by
    rw [show PowerSeries.C (3 : ℤ) = (3 : PowerSeries ℤ) from c_nat 3]
    simp <;> ring
  have hq : (3+8*X+2*X^2-11*X^3-9*X^4-3*X^5 : PowerSeries ℤ) =
      PowerSeries.C 3 + PowerSeries.C 8 * X^1 + PowerSeries.C 2 * X^2 -
      PowerSeries.C 11 * X^3 - PowerSeries.C 9 * X^4 - PowerSeries.C 3 * X^5 := by
    simp only [show PowerSeries.C (3 : ℤ) = (3 : PowerSeries ℤ) from c_nat 3,
      show PowerSeries.C (8 : ℤ) = (8 : PowerSeries ℤ) from c_nat 8,
      show PowerSeries.C (2 : ℤ) = (2 : PowerSeries ℤ) from c_nat 2,
      show PowerSeries.C (11 : ℤ) = (11 : PowerSeries ℤ) from c_nat 11,
      show PowerSeries.C (9 : ℤ) = (9 : PowerSeries ℤ) from c_nat 9, pow_one]
  rw [hp, hq]
  apply PowerSeries.ext
  intro n
  simp only [add_mul, sub_mul, one_mul, map_add, map_sub, scaled_coeff, coeff_mk,
    coeff_C, coeff_C_mul, coeff_X_pow]
  rcases n with _ | _ | _ | _ | _ | _ | n
  · norm_num [a, v]
  · norm_num [a, v]
  · norm_num [a, v]
  · norm_num [a, v]
  · norm_num [a, v]
  · norm_num [a, v]
  · have h := recurrence (n+6) (by omega)
    rw [show n+6-1=n+5 by omega, show n+6-2=n+4 by omega, show n+6-3=n+3 by omega] at h
    simp
    change a (n+6) + a (n+5) - 3*a (n+4) - 3*a (n+3) = 0
    linarith only [h]

end LTS_A072134

open OMA.S_oeis_a072134 in
theorem OMA.solution : type_of% @OMA.S_oeis_a072134.main := by
  exact ⟨LTS_A072134.generating, LTS_A072134.closed, LTS_A072134.recurrence⟩
