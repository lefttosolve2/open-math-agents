import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Palfy's theorem for nilpotent groups?

Source: https://mathoverflow.net/questions/137501

Pálfy proved a polynomial bound on the order of a primitive solvable subgroup of `S_n`.
The question asks for an analogue for nilpotent groups. The analogue stated here is the
sharp one: a primitive nilpotent subgroup of `S_n` (with `n ≥ 2`) is cyclic of prime
order `n`. In particular its order is at most `n`, and the bound is attained exactly when
`n` is prime. A subgroup `N` of `Equiv.Perm (Fin n)` acts on `Fin n` by evaluation, and
`MulAction.IsPreprimitive` is Mathlib's notion of a primitive action (transitive, with only
trivial blocks).
-/

namespace OMA.S_mo_137501

/-- Every primitive nilpotent subgroup of `S_n`, `n ≥ 2`, is cyclic of order `n`, and
`n` is prime. -/
theorem main :
    ∀ (n : ℕ) (N : Subgroup (Equiv.Perm (Fin n))), 2 ≤ n → Group.IsNilpotent N →
      MulAction.IsPreprimitive N (Fin n) → n.Prime ∧ IsCyclic N ∧ Nat.card N = n := by
  sorry

end OMA.S_mo_137501
