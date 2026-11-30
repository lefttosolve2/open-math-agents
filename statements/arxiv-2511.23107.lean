import Mathlib

/-!
# Identity components of closures under a finite coset cover

Viviana del Barco and Andrei Moroianu,
*The characteristic group of Lie LCP manifolds*, the closure identity and
identity-component equality in the proof of Proposition 4.7.
https://arxiv.org/abs/2511.23107

If a subgroup P is a finite union of right cosets of a subgroup Q,
its closure is the union of the corresponding right cosets of the closure
of Q. The two closures have the same identity component. The paper applies
this to the projected lattice and the image of its finite-index subgroup.
-/

namespace OMA.S_arxiv_2511_23107

open Set

theorem main : ∀ {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (P Q : Subgroup H) (n : ℕ) (p : Fin n → H),
    Q ≤ P →
    (P : Set H) = (⋃ i, Homeomorph.mulRight (p i) '' (Q : Set H)) →
    closure (P : Set H) = (⋃ i, Homeomorph.mulRight (p i) '' closure (Q : Set H)) ∧
    connectedComponentIn (closure (Q : Set H)) (1 : H) =
      connectedComponentIn (closure (P : Set H)) (1 : H) := by
  sorry

end OMA.S_arxiv_2511_23107
