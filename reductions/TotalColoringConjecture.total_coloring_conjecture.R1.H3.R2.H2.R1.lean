import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R2

-- Reduction TotalColoringConjecture.total_coloring_conjecture.R1.H3.R2.H2.R1 of step TotalColoringConjecture.total_coloring_conjecture.R1.H3.R2.H2
-- Credit: @zxcipo753

/-!
# Total colouring for core graphs (`D ≥ 6`): separate `D = 6` from `D ≥ 7`

Splits `TotalColoringConjecture.total_coloring_conjecture.R1.H3.R2.H2` (`6 ≤ D`,
`G.maxDegree ≤ D`, every vertex isolated or of degree at least three) at `D = 6`:

* `H1`: finite simple graphs with `G.maxDegree ≤ 6` and no vertices of degree one or two.
* `H2`: finite simple graphs with `7 ≤ D`, `G.maxDegree ≤ D`, and no vertices of degree one or two.
-/

open SimpleGraph

namespace OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R2_H2_R1

/-- Total 8-colourability for core graphs of maximum degree at most six. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ 6 →
    (∀ v, G.degree v = 0 ∨ 3 ≤ G.degree v) →
    G.totalChromaticNumber ≤ 8

/-- Total `(D + 2)`-colourability for core graphs with degree bound `D ≥ 7`. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ),
    7 ≤ D → G.maxDegree ≤ D →
    (∀ v, G.degree v = 0 ∨ 3 ≤ G.degree v) →
    G.totalChromaticNumber ≤ D + 2

theorem main : H1 → H2 → OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R2.H2 := by
  intro h1 h2 V _ _ G _ D hD hBound hCore
  by_cases h6 : D = 6
  · subst h6
    exact h1 G hBound hCore
  · exact h2 G D (by omega) hBound hCore

end OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R2_H2_R1
