import Mathlib

/-! Source: https://mathoverflow.net/questions/281878, vertex enumeration. -/

namespace OMA.S_mo_281878

/-- The extra index represents the constant zero. Thus each comparison of
variables plus constants gives one constraint on a difference. -/
def feasible {n m : ℕ} (src dst : Fin m → Option (Fin n)) (c : Fin m → ℝ)
    (x : Option (Fin n) → ℝ) : Prop :=
  x none = 0 ∧ ∀ e, x (dst e) - x (src e) ≤ c e

/-- A directed edge for each tight comparison. Its equivalence closure is the
undirected graph of tight comparisons. -/
def tight {n m : ℕ} (src dst : Fin m → Option (Fin n)) (c : Fin m → ℝ)
    (x : Option (Fin n) → ℝ) (u v : Option (Fin n)) : Prop :=
  ∃ e, src e = u ∧ dst e = v ∧ x v - x u = c e

/-- The vertices are precisely the feasible points where every variable is
connected to the fixed zero by tight comparisons. Their values can therefore
be enumerated from tight spanning trees and tested against the inequalities. -/
theorem main : ∀ (n m : ℕ) (src dst : Fin m → Option (Fin n)) (c : Fin m → ℝ)
    (x : Option (Fin n) → ℝ), feasible src dst c x →
    ((∀ y z, feasible src dst c y → feasible src dst c z →
      (∀ i, y i + z i = 2 * x i) → y = x) ↔
      ∀ i, Relation.EqvGen (tight src dst c x) none i) := by sorry

end OMA.S_mo_281878
