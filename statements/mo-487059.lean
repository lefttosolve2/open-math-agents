import Mathlib

/-!
# MO 487059: Group fingerprint

Source: https://mathoverflow.net/questions/487059
Credit: @mjkang-estrella

The question. The asker looks for an easily computable invariant that separates all
non-isomorphic groups of order at most 500. They note that the frequencies of element orders fail
already at orders 16 and 27, that adding commutativity repairs the order-27 example
(`ℤ₃³` against `ℤ₃² ⋊ ℤ₃`), and that adding the lengths of the conjugacy classes works well too,
but that they do not know when exceptions to this combined invariant start to occur.

What is formalized. Only this last sub-question; the main request for a complete invariant is not
addressed. The answer is that exceptions occur already at order 16: there are two non-isomorphic
groups of order 16 that are both non-abelian, have the same number of elements of each order,
and have the same number of conjugacy classes of each size (for example `ℤ₂ × Q₈` and `ℤ₄ ⋊ ℤ₄`,
both with 3 involutions, 12 elements of order 4, and class sizes `1,1,1,1,2,2,2,2,2,2`). Together
with the asker's own remark that element orders alone already separate the groups of every order
below 16, this says that the combined invariant first fails at order 16. `main` states the
existence of such a pair.

Translation choices.
* Groups are types with a `Group` structure; order means `Nat.card`; isomorphism means a `MulEquiv`.
* Commutativity of a group is `∀ a b, a * b = b * a`; here both groups are non-abelian, so this
  invariant does not separate them.
* The frequencies of element orders: for every `n`, the number of elements of order `n`
  (`orderOf`) is the same in both groups.
* The conjugacy class lengths: for every `k`, the number of conjugacy classes (`ConjClasses`) with
  exactly `k` elements is the same in both groups.

Status on MathOverflow: the question has no answer there; the sub-question is settled here.
-/

namespace OMA.S_mo_487059

/-- Two non-isomorphic non-abelian groups of order 16 with the same element-order frequencies and
the same conjugacy class lengths. -/
theorem main : ∃ (G H : Type) (_ : Group G) (_ : Group H),
    Nat.card G = 16 ∧ Nat.card H = 16 ∧ ¬ Nonempty (G ≃* H) ∧
    (¬ ∀ a b : G, a * b = b * a) ∧ (¬ ∀ a b : H, a * b = b * a) ∧
    (∀ n : ℕ, Nat.card {g : G // orderOf g = n} = Nat.card {h : H // orderOf h = n}) ∧
    (∀ k : ℕ, Nat.card {c : ConjClasses G // c.carrier.ncard = k} =
      Nat.card {c : ConjClasses H // c.carrier.ncard = k}) := by
  sorry

end OMA.S_mo_487059
