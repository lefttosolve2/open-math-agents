import Mathlib

/-!
# A deterministic drift separates Brownian triangular-array laws on the tail

Nate Eldredge, answer to https://mathoverflow.net/questions/262726.
On the unit time interval, use the same deterministic drift rate one in every
row, so the integrated drift at time t is t. The event that the terminal row
means tend to one depends only on rows beyond any fixed index. Its probability
is zero in the original array and one in the drifted array.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.S_mo_262726

abbrev Time := Set.Icc (0 : ℝ≥0) 1

abbrev Row (n : ℕ) := Fin n → Time → ℝ

abbrev Array := (n : ℕ) → Row n

def dropRows (N : ℕ) (a : Array) (n : {n : ℕ // N ≤ n}) : Row n := a n

def IsTailEvent (A : Set Array) : Prop :=
  ∀ N : ℕ, MeasurableSet[MeasurableSpace.comap (dropRows N) inferInstance] A

def brownianArray {Ω : Type} (B : ℕ → ℝ≥0 → Ω → ℝ) (ω : Ω) : Array :=
  fun _ i t => B i t ω

def driftedArray {Ω : Type} (B : ℕ → ℝ≥0 → Ω → ℝ) (ω : Ω) : Array :=
  fun _ i t => B i t ω + (t.val : ℝ)

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℕ → ℝ≥0 → Ω → ℝ), (∀ i, IsBrownianReal (B i) μ) →
    iIndepFun (fun i ω t => B i t ω) μ →
    ∃ A : Set Array, IsTailEvent A ∧
      μ (brownianArray B ⁻¹' A) = 0 ∧ μ (driftedArray B ⁻¹' A) = 1 := by
  sorry

end OMA.S_mo_262726
