import Mathlib

/-!
# Simple connectedness of symmetric products of complex affine space

First question of MathOverflow 134345.
https://mathoverflow.net/questions/134345

The m-th symmetric product of complex n-space is the topological quotient
of the space of m-tuples by permutations of their entries.
-/

namespace OMA.S_mo_134345

open scoped DomMulAct

abbrev Tuple (m n : ℕ) := Fin m → Fin n → ℂ

abbrev SymmetricProduct (m n : ℕ) :=
  MulAction.orbitRel.Quotient (Equiv.Perm (Fin m))ᵈᵐᵃ (Tuple m n)

theorem main : ∀ m n : ℕ, 3 ≤ n → SimplyConnectedSpace (SymmetricProduct m n) := by
  sorry

end OMA.S_mo_134345
