import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

theorem OMA.solution : OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3.H1 := by
  intro V _ G _ ⟨coloring⟩
  refine ⟨∅, ?_, ?_⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  · have hSame : G.deleteEdges (↑(∅ : Finset (Sym2 V)) : Set (Sym2 V)) = G := by
      rw [Finset.coe_empty, SimpleGraph.deleteEdges_empty]
    have hEven (K : SimpleGraph V) (hK : K = G) (v : V) (walk : K.Walk v v) :
        Even walk.length := by
      subst K
      let coloringBool := G.recolorOfEquiv finTwoEquiv coloring
      exact (coloringBool.even_length_iff_congr walk).2 Iff.rfl
    intro v walk _
    exact hEven _ hSame v walk
