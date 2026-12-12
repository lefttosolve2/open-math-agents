import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# An explicit statistical geodesic between multivariate Gaussians
Source: https://mathoverflow.net/questions/262988

This answers the alternative-metric question. A Gaussian law is specified
by its mean vector and covariance matrix. Use the maximum absolute error
over the entries of these two population statistics. This is the ordinary
product distance below. It separates Gaussian laws even in the singular
case and is coordinate dependent. No assertion about a closed formula
for the Fisher–Rao distance is made.

Interpolate the means and covariances, not the measures. The entire segment
is valid, has constant metric speed, and stays nondegenerate for positive
definite endpoints. The midpoint averages the two pairs of statistics.
-/

open Matrix Set
open scoped Matrix.Norms.Elementwise

namespace OMA.S_mo_262988

abbrev Parameters (n : ℕ) := (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ

noncomputable def segment {n : ℕ} (p q : Parameters n) (t : ℝ) : Parameters n :=
  (1-t) • p + t • q

theorem main : ∀ (n : ℕ) (p q : Parameters n),
    p.2.PosSemidef → q.2.PosSemidef →
    (∀ t ∈ Icc (0 : ℝ) 1, (segment p q t).2.PosSemidef) ∧
    (p.2.PosDef → q.2.PosDef → ∀ t ∈ Icc (0 : ℝ) 1, (segment p q t).2.PosDef) ∧
    segment p q 0 = p ∧ segment p q 1 = q ∧
    (∀ s t : ℝ, dist (segment p q s) (segment p q t) = |s-t| * dist p q) ∧
    dist p (segment p q (1/2)) = dist p q / 2 ∧
    dist (segment p q (1/2)) q = dist p q / 2 := by
  sorry

end OMA.S_mo_262988
