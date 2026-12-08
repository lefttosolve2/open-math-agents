import Mathlib

/-!
# In a ring with 1, commutativity of addition follows from the other axioms

The question: in the definition of a ring with unity, `(R, ⊕)` is required to be a commutative group; is commutativity of `⊕` needed? Stated: for any operations `add`, `mul` on a set with `add` associative with identity `z` and two-sided inverses, `o` a two-sided identity for `mul`, and both distributive laws, `add` is commutative (associativity of `mul` is not even used). Expanding `(o + o)(a + b)` both ways gives `(a + a) + (b + b) = (a + b) + (a + b)`, and cancelling `a` on the left and `b` on the right leaves `a + b = b + a`.

Source: https://math.stackexchange.com/questions/346375
-/

namespace OMA.S_mse_346375

theorem main : ∀ (R : Type) (add mul : R → R → R) (z o : R) (neg : R → R), (∀ a b c, add (add a b) c = add a (add b c)) → (∀ a, add z a = a) → (∀ a, add a z = a) → (∀ a, add (neg a) a = z) → (∀ a, add a (neg a) = z) → (∀ a, mul o a = a) → (∀ a, mul a o = a) → (∀ a b c, mul a (add b c) = add (mul a b) (mul a c)) → (∀ a b c, mul (add b c) a = add (mul b a) (mul c a)) → ∀ a b, add a b = add b a := by
  sorry

end OMA.S_mse_346375
