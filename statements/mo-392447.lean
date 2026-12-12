import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A jump created at an accumulation point of steps

Source: https://mathoverflow.net/questions/392447
Credit: @thatoneguy006

The question also asks for other pathologies of sums of prescribed jumps.
Here the prescribed steps are at `-1/(k+1)`, with alternating weights
`1/(k+1)` and `-1/(k+1)`. The partial sums take one positive step and two
negative steps per block. Their pointwise limit has a jump at zero, although
every summand is constant in a neighborhood of zero.
-/

open Filter Finset Set
open scoped Topology

namespace OMA.S_mo_392447

noncomputable def reciprocal (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹

noncomputable def step (k : ℕ) (x : ℝ) : ℝ :=
  if -reciprocal k ≤ x then reciprocal k else 0

noncomputable def blockSum (n : ℕ) (x : ℝ) : ℝ :=
  (∑ k ∈ range n, step (2 * k) x) - ∑ k ∈ range (2 * n), step (2 * k + 1) x

theorem main :
    ∃ (f : ℝ → ℝ) (left : ℝ), 0 < left ∧
      (∀ x, Tendsto (fun n ↦ blockSum n x) atTop (𝓝 (f x))) ∧
      Tendsto f (𝓝[<] 0) (𝓝 left) ∧
      Tendsto f (𝓝[>] 0) (𝓝 (left / 2)) ∧
      f 0 = left / 2 ∧ ∀ k, -reciprocal k < 0 := by
  sorry

end OMA.S_mo_392447
