import OMAStatements.S_arxiv_1910_06843
import Mathlib

/-!
Unfold both sides at a point `(i, j)`. A cell `c` lies in a transposed diagram exactly when the
swapped cell lies in the diagram, so the two conditions are the same three alternatives listed
in a different order.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_06843.main := by
  intro a d μ α _ _
  ext ⟨i, j⟩
  simp only [Set.mem_preimage, Prod.swap_prod_mk, OMA.S_arxiv_1910_06843.withRectangle,
    Set.mem_ofPred_eq, YoungDiagram.mem_transpose]
  tauto
