import Mathlib

/-!
# When a join semilattice gives a semiring

Source: https://arxiv.org/abs/2611.32271, Proposition 2.4(3), by Jawad Abuhlail.

Addition is join. The top element is the multiplicative identity,
and the product of two nontop elements is bottom. These operations
satisfy the semiring laws exactly when top is join-irreducible.
-/

namespace OMA.S_arxiv_2611_32271

def product {L : Type} [SemilatticeSup L] [BoundedOrder L] [DecidableEq L] (x y : L) : L :=
  if y = ⊤ then x else if x = ⊤ then y else ⊥

structure SemiringLaws (L : Type) [SemilatticeSup L] [BoundedOrder L] [DecidableEq L] : Prop where
  add_assoc : ∀ x y z : L, (x ⊔ y) ⊔ z = x ⊔ (y ⊔ z)
  add_comm : ∀ x y : L, x ⊔ y = y ⊔ x
  add_zero : ∀ x : L, x ⊔ ⊥ = x
  mul_assoc : ∀ x y z : L, product (product x y) z = product x (product y z)
  mul_comm : ∀ x y : L, product x y = product y x
  mul_one : ∀ x : L, product x ⊤ = x
  mul_zero : ∀ x : L, product x ⊥ = ⊥
  left_distrib : ∀ x y z : L, product x (y ⊔ z) = product x y ⊔ product x z
  right_distrib : ∀ x y z : L, product (x ⊔ y) z = product x z ⊔ product y z

theorem main :
    ∀ (L : Type) [SemilatticeSup L] [BoundedOrder L] [DecidableEq L], (⊥ : L) ≠ ⊤ →
      (SemiringLaws L ↔ ∀ y z : L, y ⊔ z = ⊤ → y = ⊤ ∨ z = ⊤) := by
  sorry

end OMA.S_arxiv_2611_32271