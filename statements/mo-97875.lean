import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Random permutations from Brownian motion

Source: https://mathoverflow.net/questions/97875 (Douglas Zare)
Credit: @flash631

For both ordinary Brownian motion and a Brownian bridge, the question asks for the probability of
each permutation and for the permutations with highest and lowest probability. Write
`n = d + 1` and sample at integer times `0, …, d`. The bridge returns to the origin at time `d + 1`.

A permutation sends each sampling time to the zero-based rank of its height. The formula
in `gapProbability` can also be used at any minimizing or maximizing `rankEnergy` permutation
to give the corresponding extremal probability.
-/

namespace OMA.S_mo_97875

open MeasureTheory
open scoped BigOperators

inductive Model where
  | motion
  | bridge

abbrev RankPerm (d : ℕ) := Equiv.Perm (Fin (d + 1))

/-- Partial sums of the increments. For a bridge subtract the linear interpolation to the
sum at time `d + 1`. -/
noncomputable def sample {d : ℕ} (model : Model) (increments : Fin (d + 1) → ℝ)
    (t : Fin (d + 1)) : ℝ :=
  let partialSum := ∑ i : Fin (d + 1), if i < t then increments i else 0
  match model with
  | .motion => partialSum
  | .bridge => partialSum - ((t.val : ℝ) / ((d : ℝ) + 1)) * (∑ i, increments i)

/-- The probability that the sampled heights have the given chronological ranks. -/
noncomputable def probability {d : ℕ} (model : Model) (π : RankPerm d) : ℝ :=
  (Measure.pi fun _ : Fin (d + 1) => ProbabilityTheory.gaussianReal 0 1).real
    {increments | StrictMono (sample model increments ∘ π.symm)}

/-- Sum the squared jumps between consecutive heights. For the bridge also include the jump
from the last sample to the first. -/
def energy {R : Type*} [Ring R] {d : ℕ} (model : Model) (heights : Fin (d + 1) → R) : R :=
  (∑ i : Fin d, (heights i.succ - heights i.castSucc) ^ 2) +
    match model with
    | .motion => 0
    | .bridge => (heights 0 - heights (Fin.last d)) ^ 2

/-- Energy with each chronological height replaced by its integer rank. -/
def rankEnergy {d : ℕ} (model : Model) (π : RankPerm d) : ℤ :=
  energy model (fun t => ((π t).val : ℤ))

/-- From consecutive sorted gaps, recover the height at each rank relative to the minimum. -/
noncomputable def sortedHeight {d : ℕ} (gaps : Fin d → ℝ) (r : Fin (d + 1)) : ℝ :=
  ∑ i : Fin d, if i.val < r.val then gaps i else 0

/-- The gap integral uses ordinary `d`-dimensional Lebesgue measure. The factor `√(d + 1)`
in the bridge case is its Gaussian density normalization relative to ordinary motion. -/
noncomputable def gapProbability {d : ℕ} (model : Model) (π : RankPerm d) : ℝ :=
  let factor := match model with
    | .motion => 1
    | .bridge => Real.sqrt ((d : ℝ) + 1)
  factor * Real.rpow (2 * Real.pi) (-(d : ℝ) / 2) *
    (∫ gaps in {gaps : Fin d → ℝ | ∀ i, 0 < gaps i},
      Real.exp (-energy model (sortedHeight gaps ∘ π) / 2))

/-- The distributions on chronological ranks, and all permutations attaining either extreme. -/
theorem main :
    ∀ (d : ℕ) (model : Model) (π : RankPerm d),
      probability model π = gapProbability model π ∧
      ((∀ τ : RankPerm d, probability model τ ≤ probability model π) ↔
        ∀ τ : RankPerm d, rankEnergy model π ≤ rankEnergy model τ) ∧
      ((∀ τ : RankPerm d, probability model π ≤ probability model τ) ↔
        ∀ τ : RankPerm d, rankEnergy model τ ≤ rankEnergy model π) := by
  sorry

end OMA.S_mo_97875
