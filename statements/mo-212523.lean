import Mathlib
/-! # Rearrangement of summation expression
https://mathoverflow.net/questions/212523
At fixed time and angles, P includes normalization and polar factor. Negative-order products are conjugates (real-field convention); the zonal coefficient is unhalved. -/
namespace OMA.S_mo_212523
open Finset Complex
theorem main : ∀ (N : ℤ) (φ : ℝ) (U Y : ℤ → ℤ → ℂ) (a b P : ℤ → ℤ → ℝ),
 (∀ n, U n 0 = a n 0) → (∀ n, Y n 0 = P n 0) →
 (∀ n m, 0 < m → U n m = ((a n m : ℂ) - I * b n m) / 2) →
 (∀ n m, 0 < m → Y n m = (P n m : ℂ) * exp (((m : ℝ) * φ : ℝ) * I)) →
 (∀ n m, 0 < m → U n (-m) * Y n (-m) = star (U n m * Y n m)) →
 (∑ n ∈ Icc 2 N, ∑ m ∈ Icc (-n) n, U n m * Y n m) =
 (∑ n ∈ Icc 2 N, (a n 0 * P n 0 : ℝ)) + (∑ m ∈ Icc 1 N, ∑ n ∈ Icc (max 2 m) N,
 ((a n m * Real.cos (m * φ) + b n m * Real.sin (m * φ)) * P n m : ℝ)) := by sorry
end OMA.S_mo_212523
