import Mathlib

/-! David Cohen, [Embedding powers of a subshift into full shifts](https://mathoverflow.net/q/266040), question 2. YCor's comment reduces the question to the minimum alphabet for individual full shifts. Alphabets of size `d` are represented by `Fin d` with the discrete topology. The `n`-fold product carries the product topology and the diagonal translation action. The normalized nth-root limit is the exponential of the normalized logarithmic limit for nonempty alphabets, and also has a value for the empty alphabet. No assertion about the classification of general subshifts is intended. -/
namespace OMA.S_mo_266040

/-- Output alphabet sizes admitting a continuous, injective equivariant coding of the power of the full shift. For finite alphabets the domain is compact and the target Hausdorff, so such a map is a topological embedding. -/
def sizes (G : Type*) [Group G] (d n : ℕ) : Set ℕ :=
  {m | ∃ F : (Fin n → G → Fin d) → G → Fin m, Continuous F ∧ Function.Injective F ∧
    ∀ (t : G) (f : Fin n → G → Fin d) (x : G),
      F (fun i y => f i (y * t)) x = F f (x * t)}

/-- `k n` is the smallest alphabet for the nth power; the limit is Cohen's K* for a full shift. -/
theorem main : ∀ (G : Type*) [Group G] [Group.FG G] (d : ℕ),
    ∃ k : ℕ → ℕ, (∀ n, IsLeast (sizes G d n) (k n)) ∧
    Filter.Tendsto (fun n : ℕ => (k n : ℝ) ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds (d : ℝ)) := by sorry

end OMA.S_mo_266040
