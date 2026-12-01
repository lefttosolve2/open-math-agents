import Mathlib

/-!
# mo-344896: an uncountable group with no proper subgroup of maximal cardinal

Source: https://mathoverflow.net/questions/344896

Question (MathOverflow): the Prüfer group `Z(p^∞)` is infinite and every proper subgroup is
finite, but of unbounded size, so it has no proper subgroup of maximum cardinality.  Is there
an **uncountable** group with the same property, i.e. an uncountable `G` such that the set of
cardinals `{card S : S ∈ Sub(G) \ {G}}` has no largest member?

Status:
* Reduced to the existence of a Jónsson group of
  uncountable limit cardinality.
* Corson (2021): equivalence with Jónsson algebras.
* Poór–Rinot (2025): positive consistency result.
* Unconditional ZFC existence: no known proof found.

References:
https://arxiv.org/abs/2101.11035
https://arxiv.org/abs/2305.11155

Formalization notes.
* `Subgroup G` with `H ≠ ⊤` is exactly `Sub(G) \ {G}`.
* `Cardinal.mk H` is `card(S)`; `Cardinal.mk` applies to `H` viewed as a type.
* "No largest member" is: for every proper `H` there is a proper `K` with `#H < #K`.
  The cardinals of proper subgroups are always **bounded above by `#G`**; what is asked is
  the absence of a **largest** one, not unboundedness of the cardinals.
-/

namespace OMA.S_mo_344896

/-- Is there an uncountable group `G` whose proper subgroups have no largest cardinality? -/
theorem main :
    ∃ (G : Type) (_ : Group G),
      Uncountable G ∧
        ∀ H : Subgroup G, H ≠ ⊤ →
          ∃ K : Subgroup G, K ≠ ⊤ ∧ Cardinal.mk H < Cardinal.mk K := by
  sorry

end OMA.S_mo_344896