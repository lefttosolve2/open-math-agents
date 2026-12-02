import Mathlib
/-! # Self-modelling structures
https://mathoverflow.net/questions/134198

Besides the incidence representation, in graphs without a four-cycle the closed neighborhoods model adjacency by intersection in at least two elements (on distinct vertices).
-/
namespace OMA.S_mo_134198

def closedNbr {V : Type*} (G : SimpleGraph V) (v : V) : Set V := {x | x = v ∨ G.Adj v x}

def FourCycleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a

theorem main : ∀ (V : Type*) (G : SimpleGraph V) (v w : V), v ≠ w →
    (G.Adj v w ↔ (G.incidenceSet v ∩ G.incidenceSet w).Nonempty) ∧
    (FourCycleFree G → (G.Adj v w ↔ ∃ x ∈ closedNbr G v ∩ closedNbr G w,
      ∃ y ∈ closedNbr G v ∩ closedNbr G w, x ≠ y)) := by sorry

end OMA.S_mo_134198
