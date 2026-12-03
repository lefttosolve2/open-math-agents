import Mathlib

namespace OMA.S_mo_206131

open scoped BigOperators ContDiff Matrix.Norms.Frobenius

abbrev NormalMatrix (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

/-- The radial curvature bound in a parallel orthonormal frame. Here A is
the negative of the curvature endomorphism in the Jacobi equation. -/
def CurvatureBound {m : ℕ} (A : ℝ → NormalMatrix m) (L : ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 L, (A t).transpose = A t ∧
    ∀ v : Fin m → ℝ, (∑ i, (v i)^2) ≤ ∑ i, v i * ((A t).mulVec v) i

/-- J(r,t) evolves normal Jacobi fields that vanish at r, with their initial
normal derivatives as input. Its determinant is the candle function. -/
def IsJacobiFamily {m : ℕ} (A : ℝ → NormalMatrix m)
    (J : ℝ → ℝ → NormalMatrix m) (L : ℝ) : Prop :=
  ContDiff ℝ 2 (fun p : ℝ × ℝ => J p.1 p.2) ∧
  ∀ r ∈ Set.Icc 0 L,
    J r r = 0 ∧ deriv (J r) r = 1 ∧
      ∀ t ∈ Set.Icc r L, deriv (deriv (J r)) t = A t * J r t

noncomputable def integratedCandle (m : ℕ) (j : ℝ → ℝ → ℝ) (L : ℝ) : ℝ :=
  j 0 L - m * (∫ t in 0..L, j 0 t) - m * (∫ r in 0..L, j r L) +
    (m : ℝ)^2 * (∫ t in 0..L, ∫ r in 0..t, j r t)

noncomputable def mixedCandle (m : ℕ) (j : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  -deriv (fun u => deriv (j u) t) r - m * deriv (j r) t +
    m * deriv (fun u => j u t) r + (m : ℝ)^2 * j r t

/-- Kloeckner's two candle comparison questions, expressed along a geodesic
using the matrix Jacobi equation in normal dimension m.
Source: https://mathoverflow.net/questions/206131 -/
theorem main : ∀ (m : ℕ) (L : ℝ), 1 ≤ m → 0 < L →
    ∀ (A : ℝ → NormalMatrix m) (J : ℝ → ℝ → NormalMatrix m),
      ContDiff ℝ ∞ A → CurvatureBound A L → IsJacobiFamily A J L →
      let j := fun r t => (J r t).det
      let s := fun r t => (Real.sinh (t - r))^m
      integratedCandle m s L ≤ integratedCandle m j L ∧
        ∀ r ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, r < t →
          mixedCandle m s r t ≤ mixedCandle m j r t := by
  sorry

end OMA.S_mo_206131
