import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# Distortion of graph metrics in real hyperbolic space

Source: https://mathoverflow.net/questions/215550
Credit: @zggf-zggf

The question asks for a characterization or a spectral test and leaves the
distortion threshold open. For a finite connected unweighted graph, we ask
whether its vertex distances can be preserved in hyperbolic m-space up to one
positive global scale and any prescribed rational factor p/q, including 1.

We use the hyperboloid of curvature -1. A spatial vector x parametrizes the
point (sqrt(1 + |x|²), x) on its upper sheet. The inverse hyperbolic cosine
of the Lorentz product gives the ordinary hyperbolic distance.

The proposed test uses real polynomial feasibility and the rank and positive
semidefiniteness of one matrix indexed by vertices. Multiplying the positive
powers of t through the inequalities removes the displayed divisions.
-/

namespace OMA.S_mo_215550
open scoped BigOperators

noncomputable def height {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  Real.sqrt (1 + ∑ j, (x j)^2)

noncomputable def hypDist {m : ℕ} (x y : Fin m → ℝ) : ℝ :=
  Real.arcosh (height x * height y - ∑ j, x j * y j)

noncomputable def EmbedAt {n : ℕ} (G : SimpleGraph (Fin n)) (m p q : ℕ) : Prop :=
  ∃ (s : ℝ), 0 < s ∧ ∃ f : Fin n → Fin m → ℝ, ∀ u v,
    s * (q : ℝ) * (G.dist u v : ℝ) ≤ hypDist (f u) (f v) ∧
      hypDist (f u) (f v) ≤ s * (p : ℝ) * (G.dist u v : ℝ)

noncomputable def powerMean (t : ℝ) (k : ℕ) : ℝ := (t ^ k + (t ^ k)⁻¹) / 2

noncomputable def Certificate {n : ℕ} (G : SimpleGraph (Fin n)) (m p q : ℕ) : Prop :=
  ∃ t : ℝ, 1 < t ∧ ∃ (h : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ),
    K.PosSemidef ∧ K.rank ≤ m ∧
    (∀ u, 0 < h u ∧ (h u)^2 = 1 + K u u) ∧
    ∀ u v, powerMean t (q * G.dist u v) ≤ h u * h v - K u v ∧
      h u * h v - K u v ≤ powerMean t (p * G.dist u v)

/-- Exact feasibility at each positive rational distortion bound in every
positive dimension, with the scale of the embedding free. -/
theorem main : ∀ (n m p q : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
    0 < m → 0 < q → q ≤ p → (EmbedAt G m p q ↔ Certificate G m p q) := by
  sorry

end OMA.S_mo_215550
