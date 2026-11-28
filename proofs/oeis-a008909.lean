import OMAStatements.S_oeis_a008909
import Mathlib

/-!
# A008909: the continued-fraction and algebraic generating functions agree

Let `G` satisfy the continued-fraction system and `(1 - X) A = X (1 - X - G)`. Write
`Q = X² G² - (X² + 2X - 1) G + X`.

1. Multiplying the second equation by `X G - 1` and using the first gives `D₃ = 1 - X + X² G`.
2. Multiplying the fourth equation by `1 - G` and using the fifth gives `G D₂ = -X (1 - G)`.
3. Multiplying the third equation by `G` and substituting steps 1–2 gives `(1 - X) Q = 0`;
   since `1 - X ≠ 0` in the integral domain `ℚ⟦X⟧`, we get `Q = 0`.
4. Since `2X² - 2X = -2X (1 - X)`, we have `(2X² - 2X) A = -2X² (1 - X - G)`, and expanding,
   the claimed identity becomes `(2X² G - X² - 2X + 1)² - (X⁴ + 2X² - 4X + 1) = 4X² Q = 0`.
-/

namespace OMA.S_oeis_a008909

open PowerSeries

/-- Step 3: the quadratic equation satisfied by the continued fraction `G`. -/
lemma quad (G : PowerSeries ℚ) (hG : IsCF008909 G) :
    X ^ 2 * G ^ 2 - (X ^ 2 + 2 * X - 1) * G + X = 0 := by
  obtain ⟨-, D1, D2, D3, D4, -, -, -, -, h1, h2, h3, h4, h5⟩ := hG
  -- step 1: D₃ = 1 - X + X² G
  have hD3 : D3 = 1 - X + X ^ 2 * G := by
    linear_combination (1 - X * G) * h2 + (D3 - 1) * h1
  -- step 2: G D₂ = -X (1 - G)
  have hD2 : G * D2 = -X * (1 - G) := by
    linear_combination (1 - G) * h4 - D2 * h5
  -- step 3: (1 - X) Q = 0, then cancel the nonzero factor 1 - X
  have hQ : (1 - X) * (X ^ 2 * G ^ 2 - (X ^ 2 + 2 * X - 1) * G + X) = 0 := by
    linear_combination (-1 : PowerSeries ℚ) * (G * h3 - D3 * hD2 + (G + X - X * G) * hD3)
  have h1X : (1 - X : PowerSeries ℚ) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp at this
  exact (mul_eq_zero.mp hQ).resolve_left h1X

end OMA.S_oeis_a008909

open OMA.S_oeis_a008909 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a008909.main := by
  intro G A hG hA
  have hQ := quad G hG
  have e2 : (C 2 : PowerSeries ℚ) = 2 := map_ofNat C 2
  have e4 : (C 4 : PowerSeries ℚ) = 4 := map_ofNat C 4
  rw [e2, e4]
  -- step 4: replace (2X² - 2X) A using the defining equation of A, then use Q = 0
  linear_combination 4 * X ^ 2 * hQ +
    (-2 * X) * ((2 * X ^ 2 - 2 * X) * A + (-2 * X ^ 2 * (1 - X - G)) -
      2 * (2 * X ^ 3 - X ^ 2 + 2 * X - 1)) * hA
