import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Average small gaps under a ranked Dirichlet density

Source: https://mathoverflow.net/questions/439156
Credit: @pq321

Use solid-simplex spacing coordinates y_j = (j+1)(x_j-x_{j+1}), with
the terminal coordinate followed by zero. Dividing x by its sum recovers
the ranked probability vector. The radial integral is constant because
the unnormalized weight is homogeneous. Indices in this file start at zero.
-/

namespace OMA.S_mo_439156
open MeasureTheory
noncomputable section
variable {n : ℕ}
abbrev Point (n : ℕ) := Fin n → ℝ

def level (y : Point n) (k : Fin n) : ℝ :=
  ∑ j, if k ≤ j then y j / ((j.val : ℝ) + 1) else 0

def block (k l : Fin n) := Finset.Ico k l

def gap (y : Point n) (k l : Fin n) : ℝ :=
  ∑ j ∈ block k l, y j / ((j.val : ℝ) + 1)

def solid (n : ℕ) := {y : Point n | (∀ j, 0 ≤ y j) ∧ ∑ j, y j ≤ 1}

def weight (α : Fin n → ℝ) (y : Point n) : ℝ :=
  ∏ k, (level y k) ^ (α k - 1)

def density (α : Fin n → ℝ) (y : Point n) : ENNReal :=
  (solid n).indicator (fun z => ENNReal.ofReal (weight α z)) y

def total (α : Fin n → ℝ) : ENNReal := ∫⁻ y, density α y

def closeProb (α : Fin n → ℝ) (ε : ℝ) (k l : Fin n) : ℝ :=
  (∫⁻ y, if (n : ℝ) * gap y k l < ε * ∑ j, y j then density α y else 0).toReal /
    (total α).toReal

/-- If all parameters are at least one, the normalized pair sum is at
most e times the mean parameter times the gap scale. Thus a uniform
upper bound on the mean parameter suffices for the requested modulus. -/
theorem main (hn : 0 < n) (α : Fin n → ℝ) (ha : ∀ i, 1 ≤ α i)
    (ε : ℝ) (he : 0 < ε) :
    (∑ k, ∑ l ∈ Finset.Ioi k, closeProb α ε k l) / (n : ℝ)^2 ≤
      Real.exp 1 * ((∑ i, α i) / n) * ε := by
  sorry

end
end OMA.S_mo_439156
