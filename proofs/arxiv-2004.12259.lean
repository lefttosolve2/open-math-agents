import OMAStatements.S_arxiv_2004_12259
import Mathlib

/-!
After substituting `u = H / 2 + a` and `v = H / 2 - a`, both sides are the same polynomial in
`H, a, b, c`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_12259.main := by
  intro H a b c
  dsimp only
  ring
