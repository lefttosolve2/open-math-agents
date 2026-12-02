import Mathlib.Computability.Ackermann
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.CategoryTheory.FintypeCat

/-! MathOverflow 392387 asks for a faithful functor to finite sets with a
fast-growing count of isomorphism classes. We state the exact diagonal
Ackermann alternative in the question. A representative family expresses
the cardinality of isomorphism classes without choosing a quotient. -/

namespace OMA.S_mo_392387

open CategoryTheory

/-- In each positive size there are exactly as many isomorphism classes
as specified by the diagonal Ackermann function. -/
theorem main :
    ∃ (C : Type) (_ : SmallCategory C) (F : C ⥤ FintypeCat.{0}), F.Faithful ∧
      ∀ n : ℕ, 0 < n → ∃ rep : Fin (ack n n) → C,
        (∀ i, Nat.card (F.obj (rep i)) = n) ∧
        (∀ X : C, Nat.card (F.obj X) = n → ∃! i, Nonempty (X ≅ rep i)) := by
  sorry

end OMA.S_mo_392387
