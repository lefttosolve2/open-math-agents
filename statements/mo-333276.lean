import Mathlib

/-!
# A uniform strip for the de Bruijn–Newman zeros at negative time

Source: https://mathoverflow.net/questions/333276
Credit: Nmd (MathOverflow question).
The normalization of the kernel follows Rodgers and Tao, equation (3),
https://doi.org/10.1017/fmp.2020.6.

The question asks whether a single finite height bounds the imaginary
parts of all zeros of H_t simultaneously for every negative time t.
-/

namespace OMA.S_mo_333276

open MeasureTheory

noncomputable def phi (u : ℝ) : ℝ :=
  ∑' n : ℕ,
    let k : ℝ := (n : ℝ) + 1
    (2 * Real.pi ^ 2 * k ^ 4 * Real.exp (9 * u) -
      3 * Real.pi * k ^ 2 * Real.exp (5 * u)) *
      Real.exp (-Real.pi * k ^ 2 * Real.exp (4 * u))

noncomputable def H (t : ℝ) (z : ℂ) : ℂ :=
  ∫ u in Set.Ioi (0 : ℝ),
    (↑(Real.exp (t * u ^ 2) * phi u) : ℂ) * Complex.cos (z * (u : ℂ))

theorem main :
    ∃ y0 : ℝ, 0 < y0 ∧
      ∀ (t : ℝ) (z : ℂ), t < 0 → y0 ≤ |z.im| → H t z ≠ 0 := by
  sorry

end OMA.S_mo_333276
