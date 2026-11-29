import Mathlib

/-!
# Joined cubic Bézier curves are not one Bézier curve of degree 3n

Source: https://mathoverflow.net/questions/95362
Credit: @marcusbuffett

The question asks whether n cubic Bézier curves joined end to end can be represented by a
single Bézier curve of degree 3n (for instance by reusing the 3n + 1 control points).

A Bézier curve of degree d with control points c 0, …, c d is
t ↦ ∑ k, C(d, k) t^k (1 - t)^(d - k) • c k for t ∈ [0, 1]. The statement refutes the claim that
for every chain of n ≥ 1 cubic Bézier curves (p i 0, …, p i 3), with p i 3 = p (i + 1) 0,
some degree-3n Bézier curve has exactly the union of their images as its image.
-/

namespace OMA.S_mo_95362

theorem main : ¬ ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ → ℕ → ℝ × ℝ, (∀ i, i + 1 < n → p i 3 = p (i + 1) 0) →
    ∃ q : ℕ → ℝ × ℝ,
      (fun t : ℝ => ∑ k ∈ Finset.range (3 * n + 1),
          (((3 * n).choose k : ℝ) * t ^ k * (1 - t) ^ (3 * n - k)) • q k) '' Set.Icc 0 1 =
        ⋃ i ∈ Finset.range n, (fun t : ℝ => ∑ k ∈ Finset.range 4,
          ((Nat.choose 3 k : ℝ) * t ^ k * (1 - t) ^ (3 - k)) • p i k) '' Set.Icc 0 1 := by
  sorry

end OMA.S_mo_95362
