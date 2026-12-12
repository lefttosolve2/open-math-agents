import OMAReductions.R_arxiv_2603_17434_R1_H2_R1_H2_R1
import Mathlib

/-!
# Even-parameter square exclusions via quartic equations

Credit: @tyagishubham177
Problem: https://arxiv.org/abs/2603.17434
Builds on the Chebyshev reduction by @gabrielmontufar.

References for the three Diophantine inputs:
* He, Pink, Pintér and Togbé, Lemmas 2.3 and 2.4
  https://web.math.pmf.unizg.hr/glasnik/48.2/48%282%29-05.pdf
* P. G. Walsh, Arch. Math. 73 (1999), Theorem 2, part 1
  https://mysite.science.uottawa.ca/gwalsh/walsh_archiv.pdf

Only the upper bounds for the square coordinate are needed. In
particular the exceptional coefficient 338 must be excluded before
using the last one. All three inputs remain explicit hypotheses.
-/

namespace OMA.R_arxiv_2603_17434_R1_H2_R1_H2_R1_H2_R1

open Polynomial.Chebyshev

/-- Growth and preservation of the binary quadratic form. -/
def H1 : Prop :=
  ∀ x : ℤ, 3 ≤ x → ∀ m : ℕ,
    let a := (S ℤ (m : ℤ)).eval x
    let b := (S ℤ ((m : ℤ) + 1)).eval x
    1 ≤ a ∧ a < b ∧ x + (m : ℤ) ≤ b ∧ (2 ≤ m → x < a) ∧
      a ^ 2 + b ^ 2 - x * a * b = 1

/-- Ljunggren for adjacent coefficients. The solution (1,1) is present. -/
def H2 : Prop :=
  ∀ a x y : ℤ, 2 ≤ a → 0 < x → 0 < y →
    a * x ^ 2 - (a - 1) * y ^ 4 = 1 → y ^ 2 = 1

/-- Luca and Walsh for odd coefficients differing by two. The second
coordinate at the first and third indices is 1 and 2u+1 respectively. -/
def H3 : Prop :=
  ∀ u x y : ℤ, 2 ≤ u → u % 2 = 0 → 0 < x → 0 < y →
    (u + 1) * x ^ 2 - (u - 1) * y ^ 4 = 2 → y ^ 2 ≤ 2 * u + 1

/-- Walsh's even coefficient equation outside its exceptional case. -/
def H4 : Prop :=
  ∀ k x y : ℤ, 4 ≤ k → k % 2 = 0 → k ≠ 338 → 0 < x → 0 < y →
    x ^ 2 - k * x * y ^ 2 + y ^ 4 = 1 → y ^ 2 ≤ k

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2603_17434_R1_H2_R1_H2_R1.H2 := by
  intro grow adj oddPair evenCoeff
  constructor
  · intro u m hu hm z hz
    let a := (S ℤ (m : ℤ)).eval (2 * (u : ℤ))
    let b := (S ℤ ((m : ℤ) + 1)).eval (2 * (u : ℤ))
    change b + a = z ^ 2 at hz
    obtain ⟨ha, hab, hb, _, hnorm⟩ := grow (2 * (u : ℤ)) (by omega) m
    change 1 ≤ a at ha
    change a < b at hab
    change 2 * (u : ℤ) + (m : ℤ) ≤ b at hb
    change a ^ 2 + b ^ 2 - 2 * (u : ℤ) * a * b = 1 at hnorm
    have ysq : |z| ^ 2 = b + a := (sq_abs z).trans hz.symm
    have hy : 0 < |z| := abs_pos.mpr (by intro h; rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hz; omega)
    have big : 2 * (u : ℤ) + 1 < |z| ^ 2 := by omega
    have eq : ((u : ℤ) + 1) * (b - a) ^ 2 - ((u : ℤ) - 1) * |z| ^ 4 = 2 := by
      rw [show |z| ^ 4 = (|z| ^ 2) ^ 2 by ring, ysq]
      linear_combination 2 * hnorm
    by_cases he : (u : ℤ) % 2 = 0
    · exact (not_le.mpr big) (oddPair u (b - a) |z| (by omega) he (by omega) hy eq)
    · let r := ((u : ℤ) + 1) / 2
      have hr : 2 * r = (u : ℤ) + 1 := by dsimp [r]; omega
      have eq' : r * (b - a) ^ 2 - (r - 1) * |z| ^ 4 = 1 := by
        have twice : 2 * (r * (b - a) ^ 2 - (r - 1) * |z| ^ 4) = 2 := by
          linear_combination eq + ((b - a) ^ 2 - |z| ^ 4) * hr
        omega
      have small := adj r (b - a) |z| (by omega) (by omega) hy eq'
      omega
  · intro u m hu hm z hz
    let k := (2 * (u : ℤ)) ^ 2 - 2
    let a := (S ℤ (m : ℤ)).eval k
    let b := (S ℤ ((m : ℤ) + 1)).eval k
    change a = z ^ 2 at hz
    have hpar : k % 2 = 0 := by
      have e : k = 2 * (2 * (u : ℤ) ^ 2 - 1) := by dsimp [k]; ring
      omega
    have hu' : 2 ≤ (u : ℤ) := by omega
    have hk : 4 ≤ k := by
      dsimp [k]
      linarith only [mul_nonneg (show 0 ≤ (u : ℤ) - 2 by omega)
        (show 0 ≤ (u : ℤ) + 2 by omega)]
    have hne : k ≠ 338 := by
      intro e
      dsimp [k] at e
      rcases le_or_gt (u : ℤ) 9 with h | h
      · linarith only [e, mul_nonneg (show 0 ≤ 9 - (u : ℤ) by omega)
          (show 0 ≤ 9 + (u : ℤ) by omega)]
      · linarith only [e, mul_nonneg (show 0 ≤ (u : ℤ) - 10 by omega)
          (show 0 ≤ (u : ℤ) + 10 by omega)]
    obtain ⟨ha, hab, _, large, hnorm⟩ := grow k (by omega) m
    change 1 ≤ a at ha
    change a < b at hab
    change 2 ≤ m → k < a at large
    change a ^ 2 + b ^ 2 - k * a * b = 1 at hnorm
    have ysq : |z| ^ 2 = a := (sq_abs z).trans hz.symm
    have hy : 0 < |z| := abs_pos.mpr (by intro h; rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hz; omega)
    have eq : b ^ 2 - k * b * |z| ^ 2 + |z| ^ 4 = 1 := by
      rw [show |z| ^ 4 = (|z| ^ 2) ^ 2 by ring, ysq]
      linear_combination hnorm
    have small := evenCoeff k b |z| hk hpar hne (by omega) hy eq
    have := large (by omega)
    omega

end OMA.R_arxiv_2603_17434_R1_H2_R1_H2_R1_H2_R1
