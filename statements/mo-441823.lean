import Mathlib

/-!
For https://mathoverflow.net/questions/441823, does the complete Fisher information
approximate the observed information for a Poisson lattice with small Gaussian noise?
The product measure is the law of the independent Poisson label and standard normal
noise. In parameter order rate, lattice scale, shift, noise size, score is the joint
log-density gradient at the sample. The marginal score is its conditional expectation
given the observed real value. The two integrals are the corresponding Fisher matrix
entries in the score representation. Their difference tends to zero entrywise in
absolute units, including entries where the complete information is zero.
The question had no posted answer on MathOverflow at the time of formalization.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_441823
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

noncomputable def law (r : ℝ≥0) : Measure (ℕ × ℝ) :=
  (poissonMeasure r).prod (gaussianReal 0 1)

noncomputable def observation (a b e : ℝ) (w : ℕ × ℝ) : ℝ := w.1 / a + b + e * w.2

noncomputable def scoreAt (r a e y z : ℝ) (i : Fin 4) : ℝ :=
  ![y / r - 1, -(y * z) / (a^2 * e), z / e, (z^2 - 1) / e] i

noncomputable def score (r : ℝ≥0) (a e : ℝ) (i : Fin 4) (w : ℕ × ℝ) : ℝ :=
  scoreAt r a e w.1 w.2 i

noncomputable def observedScore (r : ℝ≥0) (a b e : ℝ) (i : Fin 4) : ℕ × ℝ → ℝ :=
  (law r)[score r a e i | MeasurableSpace.comap (observation a b e) inferInstance]

theorem main : ∀ (r : ℝ≥0) (a b : ℝ), 0 < r → a ≠ 0 → ∀ i j : Fin 4,
    Tendsto (fun e : ℝ =>
      (∫ w, score r a e i w * score r a e j w ∂law r) -
      (∫ w, observedScore r a b e i w * observedScore r a b e j w ∂law r))
      (𝓝[>] 0) (𝓝 0) := by sorry

end OMA.S_mo_441823
