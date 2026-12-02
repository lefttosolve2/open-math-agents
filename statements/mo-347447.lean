import Mathlib

/-!
# Infinite trees whose spectrum has more than 3 connected components

Does there exist an infinite tree T such that the action of Aut(T) on the vertex set V(T)
has finitely many orbits, and the spectrum of the adjacency operator of T on l^2(V(T))
has strictly more than 3 connected components?

Source: https://mathoverflow.net/questions/347447
-/

namespace OMA.S_mo_347447

/-- Does there exist a locally finite infinite tree T whose automorphism group acts with
finitely many orbits on V(T) and whose bounded adjacency operator on l^2(V(T)) has
spectrum with strictly more than 3 connected components? -/
theorem main :
    ∃ (V : Type) (_ : Infinite V) (T : SimpleGraph V)
      (A : lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2),
      T.IsTree ∧
      Finite (MulAction.orbitRel.Quotient (T ≃g T) V) ∧
      (∀ v : V, (T.neighborSet v).Finite) ∧
      (∀ (f : lp (fun _ : V => ℂ) 2) (v : V),
        (A f : V → ℂ) v = ∑' w : T.neighborSet v, (f : V → ℂ) w) ∧
      3 < ENat.card (ConnectedComponents ↥(spectrum ℂ A)) := by
  sorry

end OMA.S_mo_347447
