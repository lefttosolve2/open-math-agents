import Mathlib

/-!
# Primitive nilpotent permutation groups are cyclic of prime order

Source: https://mathoverflow.net/questions/137501
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

The question asks for an analogue of Pálfy's theorem (an order bound for primitive solvable
permutation groups) for nilpotent groups. The answer proves: "Let `N < S_n` be a nilpotent
primitive group. Then `n` is prime and `N` is cyclic of order `n`."

`main` formalises this proposition: for every `n ≥ 2` and every subgroup `N` of the symmetric
group `Equiv.Perm (Fin n)` which is nilpotent and acts primitively on `Fin n` (Mathlib's
`MulAction.IsPreprimitive`: transitive, and the only blocks of imprimitivity are the trivial
ones), `n` is prime, `N` has exactly `n` elements, and `N` is cyclic.
Convention: `n ≥ 2` is assumed, since primitivity is only meaningful for at least two points
(for `n = 1` the trivial group acts primitively on one point, which is not prime).
-/

namespace OMA.S_mo_137501

theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ (N : Subgroup (Equiv.Perm (Fin n))),
    Group.IsNilpotent N → MulAction.IsPreprimitive N (Fin n) →
      n.Prime ∧ Nat.card N = n ∧ IsCyclic N := by sorry

end OMA.S_mo_137501
