import OMAStatements.S_arxiv_2008_10597
import Mathlib

/-!
The three-term Plücker relation: after unfolding the two-index quantities it is a polynomial
identity in the eight numbers `Q a (n ± 1)`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_10597.main := by
  intro Q n
  unfold OMA.S_arxiv_2008_10597.twoIndexQ
  ring
