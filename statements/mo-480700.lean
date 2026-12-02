import Mathlib
/-! # Ordering of norms and the Shapovalov form on highest weight modules
https://mathoverflow.net/questions/480700

Counterexample setting: the standard highest weight representation of sl₃(ℂ)
(highest vector e₁), with diagonal Cartan, upper triangular Borel, adjoint
anti-involution and standard positive definite Hermitian product. Its positive
roots εᵢ−εⱼ (i<j) are sums of the simple roots on the intervals [i,j),
so root order is interval containment. Their root spaces are ℂ Eᵢⱼ.
-/
namespace OMA.S_mo_480700
abbrev V := EuclideanSpace ℂ (Fin 3)
structure PosRoot where
  i : Fin 3
  j : Fin 3
  lt : i < j
def RootLE (r s : PosRoot) : Prop := s.i ≤ r.i ∧ r.j ≤ s.j
noncomputable def act (r : PosRoot) (a : ℂ) (v : V) : V :=
  WithLp.toLp 2 (fun k => if k = r.i then a * v r.j else 0)
theorem main : ∀ (v : V), v ≠ 0 → ∀ (r s : PosRoot) (a b : ℂ), a ≠ 0 → b ≠ 0 →
    (‖act r a v‖ ≤ ‖act s b v‖ ↔ RootLE r s) := by sorry
end OMA.S_mo_480700
