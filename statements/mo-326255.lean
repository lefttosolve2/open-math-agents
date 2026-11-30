import Mathlib

/-!
# Horizontal second derivative bound in the Pogorelov argument

MathOverflow 326255 asks for the estimate in Step 4, page 322, of
Nikolai Nadirashvili and Yu Yuan, Improving Pogorelov’s isometric
embedding counterexample.
https://mathoverflow.net/questions/326255
https://doi.org/10.1007/s00526-007-0140-7

The height and vertical first derivative vanish along the straight generator
in the tangent plane. With m and M bounding the vertical second derivative
on the rectangle, the minimum horizontal second derivative at height b is
at most (M - m) * b² / c². The relevant slices are C² on open neighborhoods
of their closed intervals.
-/

namespace OMA.S_mo_326255

open Set

theorem main :
    ∀ (h : ℝ → ℝ → ℝ) (U V : Set ℝ) (c b m M : ℝ),
      0 < c → 0 < b → IsOpen U → IsOpen V → Icc (-c) c ⊆ U → Icc 0 b ⊆ V →
      ContDiffOn ℝ 2 (fun x => h x b) U →
      (∀ x ∈ Icc (-c) c, ContDiffOn ℝ 2 (h x) V) →
      (∀ x ∈ Icc (-c) c, h x 0 = 0 ∧ deriv (h x) 0 = 0) →
      (∀ x ∈ Icc (-c) c, ∀ y ∈ Icc 0 b,
        m ≤ iteratedDeriv 2 (h x) y ∧ iteratedDeriv 2 (h x) y ≤ M) →
      ∃ t ∈ Icc (-c) c, IsMinOn (iteratedDeriv 2 (fun x => h x b)) (Icc (-c) c) t ∧
        iteratedDeriv 2 (fun x => h x b) t ≤ (M - m) * b ^ 2 / c ^ 2 := by
  sorry

end OMA.S_mo_326255
