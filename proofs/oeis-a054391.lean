import OMAStatements.S_oeis_a054391
import Mathlib.Tactic

open PowerSeries

-- The variable is a nonzero power series over ℚ.
theorem a054391_X_ne_zero : (X : PowerSeries ℚ) ≠ 0 := by
  intro h0
  have h1 : (PowerSeries.coeff 1) (X : PowerSeries ℚ) = 0 := by rw [h0]; simp
  rw [PowerSeries.coeff_X] at h1
  simp at h1

-- The constant series -2 is nonzero.
theorem a054391_neg_two_ne_zero : (-2 : PowerSeries ℚ) ≠ 0 := by
  intro h0
  have hc : constantCoeff (-2 : PowerSeries ℚ) = 0 := by rw [h0]; simp
  have h2 : constantCoeff (-(2 : PowerSeries ℚ)) = -(constantCoeff (2 : PowerSeries ℚ)) := by
    simp
  have h3 : constantCoeff (2 : PowerSeries ℚ) = 2 := map_natCast _ _
  rw [h2, h3] at hc
  exact absurd hc (by norm_num)

theorem OMA.solution : type_of% @OMA.S_oeis_a054391.main := by
  intro Sq A M B hSq0 hSq hA hM hB
  -- The series W = 1 - X - 2*X^2*M satisfies W^2 = 1 - 2*X - 3*X^2.
  have hW2 : (1 - X - 2 * X ^ 2 * M) ^ 2 = 1 - 2 * X - 3 * X ^ 2 := by
    linear_combination (-4 * X ^ 2) * hM
  -- Hence (Sq - W) * (Sq + W) = 0.
  have hprod : (Sq - (1 - X - 2 * X ^ 2 * M)) * (Sq + (1 - X - 2 * X ^ 2 * M)) = 0 := by
    linear_combination hSq - hW2
  -- The series Sq + W has constant coefficient 2, hence is a unit.
  have hcc2 : constantCoeff (Sq + (1 - X - 2 * X ^ 2 * M)) = 2 := by
    rw [map_add, hSq0]
    simp
    norm_num
  have hunit : IsUnit (Sq + (1 - X - 2 * X ^ 2 * M)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hcc2]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  -- Since Sq + W is a unit it is nonzero, so Sq - W = 0, i.e. Sq = W.
  rcases mul_eq_zero.mp hprod with h | h
  · have hSq' : Sq = 1 - X - 2 * X ^ 2 * M := by linear_combination h
    -- Rewrite the hypothesis on A using Sq = W, unfolding the def of D.
    rw [hSq'] at hA
    have hDun : OMA.S_oeis_a054391.D (1 - X - 2 * X ^ 2 * M)
        = 2 * X ^ 2 - 3 * X + 1 - (1 - X - 2 * X ^ 2 * M) := rfl
    rw [hDun] at hA
    -- Cancel the factor -2*X to extract the key identity for A.
    have key : (-2 : PowerSeries ℚ) * X * (A * (1 - X - X * M) - ((1 - X - X * M) + X)) = 0 := by
      linear_combination hA
    rcases mul_eq_zero.mp key with hc | hc
    · exact absurd hc (mul_ne_zero a054391_neg_two_ne_zero a054391_X_ne_zero)
    · have hA' : A * (1 - X - X * M) = 1 - X * M := by linear_combination hc
      -- Consequences of the Motzkin relation M * (1 - X - X^2*M) = 1.
      have hMexp : M = 1 + X * M + (X * M) ^ 2 := by
        linear_combination hM
      have hB3 : B * (1 - X * M) = M := by
        linear_combination (-B) * hM + M * hB
      have hMxB : M - X * B = B * (1 - X - X * M) := by
        linear_combination -hB3
      have hAM : A * (M - X * B) = M := by
        rw [hMxB]
        calc A * (B * (1 - X - X * M)) = (A * (1 - X - X * M)) * B := by ring
          _ = (1 - X * M) * B := by rw [hA']
          _ = B * (1 - X * M) := by ring
          _ = M := hB3
      have hfac1 : 1 - X * M - (X * M) ^ 3 = M * (1 - X - X * M) := by
        linear_combination (X * M - 1) * hMexp
      have hfac2 : (1 - X * M) * M = 1 - (X * M) ^ 3 := by
        linear_combination (1 - X * M) * hMexp
      constructor
      · -- Barry form: A * (1 - X - X^2*B) = 1.
        linear_combination hA' + X * hAM
      · -- Mathar form: A * (1 - X*M - (X*M)^3) = 1 - (X*M)^3.
        have hRHS : 1 - X * M - (X * M) ^ 3 + X * M = 1 - (X * M) ^ 3 := by ring
        rw [hRHS, hfac1]
        calc A * (M * (1 - X - X * M)) = (A * (1 - X - X * M)) * M := by ring
          _ = (1 - X * M) * M := by rw [hA']
          _ = 1 - (X * M) ^ 3 := hfac2
  · exact absurd h hunit.ne_zero
