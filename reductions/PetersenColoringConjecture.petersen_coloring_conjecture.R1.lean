import FormalConjectures.Wikipedia.PetersenColoringConjecture

/-!
# PetersenColoringConjecture.petersen_coloring_conjecture: split on 3-edge-colourability

H1 is the class-1 case: a cubic graph with a proper 3-edge-colouring has a Petersen colouring
(send colour i to the i-th edge at a fixed vertex of the Petersen graph).
H2 is the open case of bridgeless cubic graphs that are not 3-edge-colourable (snarks).
-/

-- Credit: @dogaozden

namespace OMA.R_PetersenColoringConjecture_petersen_coloring_conjecture_R1

open SimpleGraph PetersenColoringConjecture

/-- Cubic graphs with a proper 3-edge-colouring (class 1). -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v = 3) →
    (∃ c : Sym2 V → Fin 3, ∀ v, Set.InjOn c (G.incidenceFinset v : Set (Sym2 V))) →
    ∃ φ : Sym2 V → Sym2 PetersenVertex, IsPetersenColoring G φ

/-- The open case: bridgeless cubic graphs with no proper 3-edge-colouring (snarks). -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v = 3) → G.IsBridgeless →
    (¬ ∃ c : Sym2 V → Fin 3, ∀ v, Set.InjOn c (G.incidenceFinset v : Set (Sym2 V))) →
    ∃ φ : Sym2 V → Sym2 PetersenVertex, IsPetersenColoring G φ

theorem main : H1 → H2 → type_of% @PetersenColoringConjecture.petersen_coloring_conjecture := by
  intro h1 h2 V _ _ G _ hdeg hbr
  by_cases hc : ∃ c : Sym2 V → Fin 3, ∀ v, Set.InjOn c (G.incidenceFinset v : Set (Sym2 V))
  · exact h1 G hdeg hc
  · exact h2 G hdeg hbr hc

end OMA.R_PetersenColoringConjecture_petersen_coloring_conjecture_R1
