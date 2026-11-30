import OMAStatements.S_mo_436751
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_436751.main := by
  intro α β f g hf hg
  first
    | exact Function.Embedding.schroeder_bernstein hf hg
    | exact Function.Embedding.schroeder_bernstein (f := f) (g := g) hf hg
