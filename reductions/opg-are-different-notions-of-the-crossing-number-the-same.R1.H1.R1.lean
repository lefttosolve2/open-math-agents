import OMAReductions.R_opg_are_different_notions_of_the_crossing_number_the_same_R1
import Mathlib

/-!
# Step `…crossing-number-the-same.R1.H1`: the two halves of Pach–Tóth

`H1` of that reduction is the classical easy half, stated as a **conjunction** for every graph:

    pcr G ≤ cr G  ∧  (pcr G = 0 → cr G = 0)

The conjunction is in the **conclusion**, so it splits into the two facts the source itself distinguishes
("every drawing has at least as many crossing points as crossing pairs of edges, so `pcr G ≤ cr G`, and the
planar case `pcr G = 0` forces `cr G = 0`"):

* `H1` — the inequality `pcr G ≤ cr G`, a counting statement about a single fixed drawing;
* `H2` — the vanishing implication `pcr G = 0 → cr G = 0`, which is the planar-case argument.

They are different obligations: the second is not obtained by specialising the first (from `0 ≤ cr G` and
`cr G` a natural number one gets `cr G = 0`, but the interesting content is that a drawing with no crossing
*pairs* can be cleaned of crossing *points*, which is an argument about the drawing, not an inequality).
`main` is the pair constructor.
-/

-- Reduction opg-are-different-notions-of-the-crossing-number-the-same.R1.H1.R1 of step
-- opg-are-different-notions-of-the-crossing-number-the-same.R1.H1
-- Credit: @thread3d

namespace OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R1_H1_R1

open OMA.S_opg_are_different_notions_of_the_crossing_number_the_same

/-- The counting inequality `pcr G ≤ cr G`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), pcr G ≤ cr G

/-- The vanishing implication: no crossing pairs forces no crossing points. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), pcr G = 0 → cr G = 0

theorem main : H1 → H2 →
    OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R1.H1 := by
  intro h1 h2 V fV G
  exact ⟨h1 V G, h2 V G⟩

end OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R1_H1_R1
