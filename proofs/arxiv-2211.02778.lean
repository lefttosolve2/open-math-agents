import OMAStatements.S_arxiv_2211_02778
import Mathlib

/-!
Compare the two optimality conditions at each other's optimum and add them: the `A` terms
cancel and what is left is `(penalty₂ - penalty₁) * (B x₂ - B x₁) ≤ 0`. Since the penalties are
strictly ordered, `B x₂ ≤ B x₁`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_02778.main := by
  intro d A B p1 p2 _ h12 x1 x2 h1 h2
  have a := h1 x2
  have b := h2 x1
  by_contra hc
  have hc' : B x1 < B x2 := not_le.mp hc
  have hpos : 0 < (p2 - p1) * (B x2 - B x1) := mul_pos (sub_pos.mpr h12) (sub_pos.mpr hc')
  nlinarith
