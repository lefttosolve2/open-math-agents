import Mathlib

/-!
# Second cohomology group

Source: https://mathoverflow.net/questions/39048
Credit: ＠StanislavHronek94
Problem by Victor Mazurov (MathOverflow; CC BY-SA 3.0).

The question: *Let A be an associative division algebra (i.e. a skew field), G a subgroup of the
multiplicative group of A and E an extension of the additive group A+ of A by G such that G acts
on A+ by multiplication in A. Is it true that E always splits? In other words is H^(G,A)=0?*
(The printed `H^(G,A)` is the second cohomology group `H²(G, A)`, as in the title.) This file
states the affirmative answer in the form the source gives first: every such extension splits.

Conventions: `A : Type` with `[DivisionRing A]`; `G` is a `Subgroup Aˣ`. An extension of `A+`
by `G` is a group `E : Type` with an injective homomorphism `i` from `Multiplicative A` (the
additive group of `A`, written multiplicatively) and a surjective homomorphism `π : E →* G`
with `range i = ker π`. *G acts on A+ by multiplication in A* is read as left multiplication:
conjugation by `e` on the normal subgroup `i(A)` is `a ↦ π(e) · a`. The extension *splits* if
there is a homomorphism `s : G →* E` with `π ∘ s = id`.
-/

namespace OMA.S_mo_39048

theorem main : ∀ (A : Type) [DivisionRing A] (G : Subgroup Aˣ) (E : Type) [Group E]
    (i : Multiplicative A →* E) (π : E →* G),
    Function.Injective i → Function.Surjective π → i.range = π.ker →
    (∀ (e : E) (a : A), e * i (Multiplicative.ofAdd a) * e⁻¹ =
      i (Multiplicative.ofAdd (((π e : Aˣ) : A) * a))) →
    ∃ s : G →* E, ∀ g : G, π (s g) = g := by
  sorry

end OMA.S_mo_39048
