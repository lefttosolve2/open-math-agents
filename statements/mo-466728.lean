import Mathlib

/-!
# Finite approximability of graphs with finitely many automorphisms

Source: https://mathoverflow.net/questions/466728
Credit: @stoyanov-x

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_466728

/-!
`F : Finset V` is the finite part of the countable graph which must be
preserved.  The injection `ι` realizes the inclusion `F ⊆ V₀`, where the
finite graph has vertex type `Fin N`.  Only adjacency between vertices of `F`
is required to agree, and the prescribed automorphism `φ i` is only required
to agree with `ψ i` on vertices of `F` whose image under `φ i` remains in `F`,
exactly as in the source question.
-/
theorem main :
    ∀ (V : Type u) [Countable V] (G : SimpleGraph V)
      (F : Finset V) (n : ℕ) (φ : Fin n → (G ≃g G)),
      ∃ (N : ℕ) (G₀ : SimpleGraph (Fin N))
        (ι : V ↪ Fin N) (ψ : Fin n → (G₀ ≃g G₀)),
        (∀ v₁ ∈ F, ∀ v₂ ∈ F,
          (G.Adj v₁ v₂ ↔ G₀.Adj (ι v₁) (ι v₂))) ∧
        (∀ (i : Fin n) (v : V), v ∈ F → φ i v ∈ F →
          ι (φ i v) = ψ i (ι v)) := by
  sorry

end OMA.S_mo_466728

