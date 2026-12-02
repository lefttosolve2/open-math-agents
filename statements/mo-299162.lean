import Mathlib
/-! # Paving property
https://mathoverflow.net/questions/299162 -/
namespace OMA.S_mo_299162
noncomputable section
open scoped BigOperators
def box (a : ℤ) (n : ℕ) := Finset.Ico a (a+n)
def A (V : ℤ → ℝ) (u : ℤ → ℝ) (j : ℤ) := u (j-1) + u (j+1) + V j * u j
def d (i j : ℤ) : ℝ := |(i:ℝ)-j|
/-- Green representation with arbitrary exterior data (Dirichlet resolvent rows). -/
def localBound (b : ℤ) (n : ℕ) (V : ℤ → ℝ) (c r : ℝ) := ∀ i ∈ box b n, ∃ g : ℤ → ℝ, (∀ j ∈ box b n, |g j| ≤ Real.exp (-c*d i j+r)) ∧ ∀ u, u i = (∑ j ∈ box b n, g j * A V u j) - g b * u (b-1) - g (b+n-1) * u (b+n)
/-- Unique Dirichlet solutions for point sources and bounds on their entries. -/
def globalBound (a : ℤ) (N : ℕ) (V : ℤ → ℝ) (c r : ℝ) := ∀ k ∈ box a N, ∃! u : ℤ → ℝ, (∀ j ∉ box a N, u j = 0) ∧ (∀ j ∈ box a N, A V u j = if j=k then 1 else 0) ∧ ∀ j ∈ box a N, |u j| < Real.exp (-c*d j k+r)
theorem main : ∀ (v : AddCircle (1:ℝ) → ℝ) (θ ω : AddCircle (1:ℝ)) (E c : ℝ), 0<c → ∀ r : ℕ → ℝ, Filter.Tendsto (fun n => r n / n) Filter.atTop (nhds 0) → ∃ R : ℕ → ℝ, Filter.Tendsto (fun n => R n / n) Filter.atTop (nhds 0) ∧ ∀ᶠ n in Filter.atTop, ∀ (a : ℤ) (N : ℕ), n<N → (∀ i ∈ box a N, ∃ b, box b n ⊆ box a N ∧ (∀ j ∈ box a N, d i j < n/10 → j ∈ box b n) ∧ localBound b n (fun k => v (θ+k • ω)-E) c (r n)) → globalBound a N (fun k => v (θ+k • ω)-E) (c/2) (R n) := by sorry
end
end OMA.S_mo_299162
