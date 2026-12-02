import Mathlib
/-! # Erdős–Turán inequality for complex numbers
https://mathoverflow.net/questions/414387 -/
namespace OMA.S_mo_414387
open Filter Topology
noncomputable def moment (k m : ℕ) (c g : ℕ → ℕ → ℝ) := 1 + 2 * ∑ j ∈ Finset.range (2*k), Real.exp (-c k j * m) * Real.cos (g k j * m)
/-- Rows have N=2k positive pairs in addition to the origin. Uniformity of the signed angles implies vanishing of the first cosine average. -/
theorem main : ∀ (c g : ℕ → ℕ → ℝ), (∀ k j, j < 2*k → 0 < c k j ∧ 0 < g k j) → (∃ C : ℝ, 0 < C ∧ ∀ k m : ℕ, 1 ≤ m → m < k+1 → |moment k m c g| ≤ C * Real.exp (-(m:ℝ))) → Tendsto (fun k : ℕ => (1 + 2 * ∑ j ∈ Finset.range (2*k), Real.cos (g k j)) / (4*k+1)) atTop (𝓝 0) := by sorry
end OMA.S_mo_414387
