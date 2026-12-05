import Mathlib

/-!
# Marrying boys with girls: Hall's marriage condition gives a perfect matching

The question asks for a proof that if every group of `k` boys knows at least `k` girls, each boy can marry
a girl he knows, with no girl married twice.
Formalized here: for a finite set of boys and a `knows` map to finite sets of girls, if every set of boys
knows at least as many girls as it has members, there is an injective assignment of a known girl to each boy.

Source: https://math.stackexchange.com/questions/3533440
-/

namespace OMA.S_mse_3533440

theorem main : ∀ (B G : Type) [DecidableEq G] (knows : B → Finset G),
    (∀ s : Finset B, s.card ≤ (s.biUnion knows).card) →
    ∃ f : B → G, Function.Injective f ∧ ∀ b, f b ∈ knows b := by
  sorry

end OMA.S_mse_3533440
