import Mathlib

/-!
# MathOverflow 188717: Wolfram's axiom completeness

Source: https://mathoverflow.net/questions/188717
Credit: @YevhenDiachenko0

The asker quotes Wolfram's single axiom ((a.b).c).(a.((a.c).a)) = c for the Nand (Sheffer stroke)
operation `.` and asks for a proof that the usual axioms of Boolean logic follow from it.
We state: for every type `α` with a binary operation `f` satisfying the axiom, `f` is commutative
and satisfies Sheffer's 1913 basis (S1) (x|x)|(x|x) = x, (S2) x|(y|(y|y)) = x|x,
(S3) (x|(y|z))|(x|(y|z)) = ((y|y)|x)|((z|z)|x); and, if `α` is nonempty, `α` carries a Boolean
algebra structure (Mathlib `BooleanAlgebra`) for which `f x y = (x ⊓ y)ᶜ`, i.e. `f` is the Nand
of a Boolean algebra. (Nonemptiness is needed only because Mathlib Boolean algebras contain ⊤.)
-/

namespace OMA.S_mo_188717

theorem main : ∀ (α : Type) (f : α → α → α),
    (∀ a b c : α, f (f (f a b) c) (f a (f (f a c) a)) = c) →
      (∀ x y : α, f x y = f y x) ∧
      (∀ x : α, f (f x x) (f x x) = x) ∧
      (∀ x y : α, f x (f y (f y y)) = f x x) ∧
      (∀ x y z : α, f (f x (f y z)) (f x (f y z)) = f (f (f y y) x) (f (f z z) x)) ∧
      (Nonempty α → ∃ B : BooleanAlgebra α, ∀ x y : α, f x y = (letI := B; (x ⊓ y)ᶜ)) := by
  sorry

end OMA.S_mo_188717
