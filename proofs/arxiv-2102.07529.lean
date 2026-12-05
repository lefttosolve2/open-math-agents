import OMAStatements.S_arxiv_2102_07529
import Mathlib

namespace OMA.D210207

open OMA.S_arxiv_2102_07529

theorem key_main : type_of% @OMA.S_arxiv_2102_07529.main := by
  intro a b m₁ m₂ m₃ m₄ bottom left right top h1 h2 h3 h4
  cases a <;> cases b <;> cases m₁ <;> cases m₂ <;> cases m₃ <;> cases m₄ <;>
    simp only [surgery, signAdjustment, if_true, if_false, Bool.and_true, Bool.and_false,
      Bool.true_and, Bool.false_and, Bool.false_eq_true] at h1 h2 h3 h4 ⊢ <;>
    first | decide | omega

end OMA.D210207

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_07529.main := OMA.D210207.key_main
