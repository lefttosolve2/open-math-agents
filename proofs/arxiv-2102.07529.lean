import OMAStatements.S_arxiv_2102_07529
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_07529.main := by
  intro a b m₁ m₂ m₃ m₄ bottom left right top h1 h2 h3 h4
  cases a <;> cases b <;> cases m₁ <;> cases m₂ <;> cases m₃ <;> cases m₄ <;>
    first
      | decide
      | (exfalso
         simp only [OMA.S_arxiv_2102_07529.surgery, Bool.false_eq_true, eq_self_iff_true,
           if_true, if_false, ↓reduceIte] at h1 h2 h3 h4
         omega)
