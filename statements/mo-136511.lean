import Mathlib

/-!
# Averaging lengths and distances

Source: https://mathoverflow.net/questions/136511
Credit: @marcusbuffett

Question 1. The partition definition of length gives the same value before or
after averaging the distances. Extended nonnegative integrals allow infinite
curve lengths. The argument applies to the continuous action in the question,
and more generally to any jointly continuous family of transformations.
-/

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_136511

abbrev Time := Icc (0 : ℝ) 1

abbrev Partition (n : ℕ) := {u : Fin (n + 1) → Time // Monotone u}

def atIndex {n : ℕ} (u : Partition n) (i : ℕ) : Time := u.1 (Fin.clamp i n)

noncomputable def partitionSum (d : Time → Time → ℝ≥0∞) (n : ℕ) (u : Partition n) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range n, d (atIndex u (i + 1)) (atIndex u i)

theorem main : ∀ (G X : Type) [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [MetricSpace X] (μ : Measure G) (T : G → X → X) (γ : Time → X),
    Continuous (fun p : G × X ↦ T p.1 p.2) → Continuous γ →
    (⨆ (n : ℕ) (u : Partition n), partitionSum (fun a b ↦
      ∫⁻ g, edist (T g (γ a)) (T g (γ b)) ∂μ) n u) =
    ∫⁻ g, eVariationOn (T g ∘ γ) univ ∂μ := by
  sorry

end OMA.S_mo_136511
