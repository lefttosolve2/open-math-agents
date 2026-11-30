import Mathlib

/-!
# When can we cancel in direct sum (or direct product) isomorphisms for algebraic structures?

Source: https://mathoverflow.net/questions/486866
Credit: @jaredwilder

READING CHOICES:
- The question requests examples where cancellation fails and examples where it holds,
  rather than asserting a single theorem in all algebraic signatures.
- We formalize the explicit non-cancellation example in the posted answer: two
  two-element sets each carrying a single unary operation, one identity and
  one nonidentity permutation.
- Unary algebra isomorphisms are bijections commuting with the unary operation.
- Products carry the operation coordinatewise.
- We use Bool as the standard two-element carrier.
- The conclusion is existential, expressing that cancellation fails for this
  algebraic signature, not a claim about all signatures.
-/

namespace OMA.S_mo_486866

def UnaryIso {α β : Type} (f : α → α) (g : β → β) : Prop :=
  ∃ e : α ≃ β, ∀ x : α, e (f x) = g (e x)

def unaryProduct {α β : Type} (f : α → α) (g : β → β) :
    α × β → α × β :=
  fun p => (f p.1, g p.2)

/-- There are two two-element unary algebras A and B for which
A × B ≅ B × B, but A ≇ B. Thus direct-product cancellation
fails for the language with one unary operation. -/
theorem main :
    ∃ f g : Bool → Bool,
      UnaryIso (unaryProduct f g) (unaryProduct g g) ∧
      ¬ UnaryIso f g := by
  sorry

end OMA.S_mo_486866
