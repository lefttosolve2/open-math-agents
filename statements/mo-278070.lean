import Mathlib

/-!
# Non-atomicity of submeasures: the answer is negative in general
Source: https://mathoverflow.net/questions/278070
The asker considers a lower semicontinuous submeasure `phi` on subsets of the naturals and
`tail phi A = lim_n phi (A \ [1,n])` (the decreasing limit, written as an infimum), and asks
whether every `A` with `0 < tail phi A <= phi A < infinity` has a subset `B` with
`0 < tail phi B < tail phi A`.
The claim below: this fails in general. There is a lower semicontinuous submeasure `phi`
(the indicator of nonemptiness) and a set `A` with `0 < tail A <= phi A < infinity` such that
no subset `B` of `A` has `0 < tail B < tail A`.
-/

open Filter Topology ENNReal

namespace OMA.S_mo_278070

/-- The norm `||A||_phi = lim_n phi (A \ [1,n])`; the sequence decreases, so the limit is an infimum. -/
noncomputable def tail (phi : Set ℕ → ℝ≥0∞) (A : Set ℕ) : ℝ≥0∞ := ⨅ n : ℕ, phi (A \ Set.Iic n)

theorem main : ∃ phi : Set ℕ → ℝ≥0∞, phi ∅ = 0 ∧ Monotone phi ∧
    (∀ A B : Set ℕ, phi (A ∪ B) ≤ phi A + phi B) ∧
    (∀ A : Set ℕ, Tendsto (fun n : ℕ => phi (A ∩ Set.Iic n)) atTop (𝓝 (phi A))) ∧
    ∃ A : Set ℕ, 0 < tail phi A ∧ tail phi A ≤ phi A ∧ phi A < ∞ ∧
      ∀ B : Set ℕ, B ⊆ A → ¬ (0 < tail phi B ∧ tail phi B < tail phi A) := by
  sorry

end OMA.S_mo_278070
