import Mathlib

/-!
# Explicit formula for embedding of real projective spaces into Euclidean spaces

Source: https://mathoverflow.net/questions/434631
Credit: @marcusbuffett
-/

namespace OMA.S_mo_434631

open scoped BigOperators

open scoped Classical

/-- The unit sphere for the sup norm, which induces the usual topology
on the finite-dimensional coordinate space. -/
abbrev UnitSphere (n : ℕ) := Metric.sphere (0 : Fin (n + 1) → ℝ) 1

/-- Real projective space as the sphere modulo the antipodal relation. -/
def antipodal (n : ℕ) : Setoid (UnitSphere n) where
  r u v := u.val = v.val ∨ u.val = -v.val
  iseqv := ⟨fun _ => Or.inl rfl, by
    intro u v h
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by simpa using (congrArg Neg.neg h).symm), by
    intro u v w huv hvw
    rcases huv with h | h <;> rcases hvw with g | g
    · exact Or.inl (h.trans g)
    · exact Or.inr (h.trans g)
    · exact Or.inr (h.trans (congrArg Neg.neg g))
    · exact Or.inl (by rw [h, g, neg_neg])⟩

/-- The coordinates are the coefficients of the square of the polynomial
whose coefficients are the entries of v. -/
noncomputable def squareCoords (n : ℕ) (v : Fin (n + 1) → ℝ) (i : Fin (2 * n + 1)) : ℝ :=
  ((Polynomial.ofFn (n + 1) v) ^ 2).coeff i

theorem main : ∀ n : ℕ, 1 ≤ n →
    Continuous (squareCoords n) ∧
    (∀ u v, squareCoords n u = squareCoords n v ↔ u = v ∨ u = -v) ∧
    ∃ e : Quotient (antipodal n) → (Fin (2 * n + 1) → ℝ),
      Topology.IsEmbedding e ∧ ∀ u : UnitSphere n, e (Quotient.mk'' u) = squareCoords n u.val := by
  sorry

end OMA.S_mo_434631
