import Mathlib

/-!
# Potentially identity elements of an abelian group (elements of finite additive order)
Source: https://mathoverflow.net/questions/155179

The asker wants to determine, for an abelian group `A`, the set of elements `x` that can be the
identity of an associative unital ring structure on `A` (the additive group being the given one).

Here `A` is an arbitrary additive abelian group and `x` an element of finite additive order.
The claim: `x` is potentially an identity (there is a biadditive associative multiplication `m`
on `A` with `x` a two-sided identity) if and only if the additive order of `x` equals the
exponent of `A` (equivalently `ord(x) * a = 0` for all `a`; in particular `A` must be bounded).
This completely determines the set of potentially identity elements of finite order, in every
abelian group.
-/

namespace OMA.S_mo_155179

theorem main : ∀ (A : Type) [AddCommGroup A] (x : A), 0 < addOrderOf x →
    ((∃ m : A → A → A,
        (∀ a b c, m (m a b) c = m a (m b c)) ∧
        (∀ a b c, m a (b + c) = m a b + m a c) ∧
        (∀ a b c, m (a + b) c = m a c + m b c) ∧
        (∀ a, m x a = a) ∧ (∀ a, m a x = a)) ↔
      addOrderOf x = AddMonoid.exponent A) := by
  sorry

end OMA.S_mo_155179
