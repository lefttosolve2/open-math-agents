import OMAReductions.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Circle-Method Fourier Orthogonality Reduction for Binary Goldbach Convolution (`5 · 10⁶ < n ≤ 4 · 10¹⁸`)

Reduces `TernaryGoldbachConjecture...H4.R1.H2` (`5,000,000 < n ≤ 4 · 10¹⁸`, `Even n`) to:
* `H1`: Unconditional Fourier orthogonality identity on `AddCircle (1 : ℝ)` expressing the binary
  von Mangoldt convolution `∑_{a=1}^n Λ(a) Λ(n - a)` as the exact `n`-th Fourier coefficient of
  `(∑_{a=1}^n Λ(a) e(a x))²`,
* `H2`: Circle-method real-part positivity `4 * √n * (log n)² < (fourierCoeff (S_Λ²) n).re`
  for even `5,000,000 < n ≤ 4 · 10¹⁸`.
-/

namespace OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1

open Finset MeasureTheory ArithmeticFunction
open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ,
    ((∑ a ∈ Finset.Ioc 0 n, vonMangoldt a * vonMangoldt (n - a) : ℝ) : ℂ) =
      fourierCoeff (T := 1)
        (fun x : AddCircle (1 : ℝ) =>
          (∑ a ∈ Finset.Ioc 0 n, (vonMangoldt a : ℂ) * fourier (a : ℤ) x) *
          (∑ b ∈ Finset.Ioc 0 n, (vonMangoldt b : ℂ) * fourier (b : ℤ) x))
        (n : ℤ)

def H2 : Prop :=
  ∀ n : ℕ, 5000000 < n → n ≤ 4 * 10 ^ 18 → Even n →
    4 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 <
      (fourierCoeff (T := 1)
        (fun x : AddCircle (1 : ℝ) =>
          (∑ a ∈ Finset.Ioc 0 n, (vonMangoldt a : ℂ) * fourier (a : ℤ) x) *
          (∑ b ∈ Finset.Ioc 0 n, (vonMangoldt b : ℂ) * fourier (b : ℤ) x))
        (n : ℤ)).re

theorem main : H1 → H2 → OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro horth hpos n hlo hhi hev
  have h1 := congrArg Complex.re (horth n)
  simp only [Complex.ofReal_re] at h1
  rw [h1]
  exact hpos n hlo hhi hev

end OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
