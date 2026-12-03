import OMAStatements.S_arxiv_2410_13168
import Mathlib

/-!
All four quantities are explicit integer combinations of the numbers of dashed edges, solid
edges, white vertices and black vertices; the claim is a polynomial identity in these numbers.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_13168.main := by
  intro W B D S _ _ _ _ Γ n j
  unfold OMA.S_arxiv_2410_13168.ConnectedPlainGraph.degree
    OMA.S_arxiv_2410_13168.ConnectedPlainGraph.order
    OMA.S_arxiv_2410_13168.ConnectedPlainGraph.firstBetti
    OMA.S_arxiv_2410_13168.ConnectedPlainGraph.defect
  ring
