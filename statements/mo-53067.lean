import Mathlib

/-! # Question in complex analysis arising from large N gauge theory
https://mathoverflow.net/questions/53067

Literal unsubtracted expansion with the poles summed in spectral order. Convergence
is ordinary convergence of the ordered partial sums, not absolute convergence. -/
namespace OMA.S_mo_53067
open Filter Topology

theorem main : ∃ (m : ℕ → ℝ) (r : ℕ → ℂ) (P : ℝ → ℂ) (c : ℂ),
    (∀ i, 0 < m i) ∧ StrictMono m ∧ (∀ i, r i ≠ 0) ∧ c ≠ 0 ∧
    (∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n,
      r i / ((-x - m i ^ 2 : ℝ) : ℂ)) atTop (𝓝 (P x))) ∧
    Tendsto (fun x : ℝ => P x / Real.log x) atTop (𝓝 c) := by sorry

end OMA.S_mo_53067
