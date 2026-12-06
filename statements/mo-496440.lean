/-
MathOverflow 496440, "Flag spheres, h-polynomials and log-concavity"
Source: https://mathoverflow.net/questions/496440

Formalized by deepqntm (Codex, Model: gpt-6.2-sol).
-/
import Mathlib

namespace OMA.S_mo_496440

open scoped BigOperators

/-- A flag complex on the given vertex set contains every clique of its edge graph. -/
def IsFlagComplex {n : ℕ} (faces : Finset (Finset (Fin n))) : Prop :=
  ∅ ∈ faces ∧
  (∀ v : Fin n, {v} ∈ faces) ∧
  (∀ s t : Finset (Fin n), s ⊆ t → t ∈ faces → s ∈ faces) ∧
  (∀ s : Finset (Fin n),
    (∀ v ∈ s, ∀ w ∈ s, v ≠ w → {v, w} ∈ faces) → s ∈ faces)

/-- The union of the standard simplices on the faces, in barycentric coordinates. -/
def realization {n : ℕ} (faces : Finset (Finset (Fin n))) : Set (Fin n → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ (∑ v, x v) = 1 ∧
    ∃ s ∈ faces, ∀ v ∉ s, x v = 0}

/-- For a complex of dimension `d - 1`, the face of size `k` contributes
`X^k * (1 - X)^(d - k)` to its h-polynomial. -/
noncomputable def hPolynomial {n : ℕ} (d : ℕ)
    (faces : Finset (Finset (Fin n))) : Polynomial ℤ :=
  ∑ s ∈ faces, Polynomial.X ^ s.card * (1 - Polynomial.X) ^ (d - s.card)

/-- A finite flag triangulation of a sphere can have a non-log-concave h-vector. -/
theorem main :
    ∃ (d n : ℕ) (faces : Finset (Finset (Fin n))),
      2 ≤ d ∧ 0 < n ∧ IsFlagComplex faces ∧
      (∀ s ∈ faces, s.card ≤ d) ∧ (∃ s ∈ faces, s.card = d) ∧
      Nonempty (↥(realization faces) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) ∧
      ∃ i : ℕ, i + 2 ≤ d ∧
        let h := hPolynomial d faces
        h.coeff (i + 1) ^ 2 < h.coeff i * h.coeff (i + 2) := by
  sorry

end OMA.S_mo_496440
