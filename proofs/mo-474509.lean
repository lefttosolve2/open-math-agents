import OMAStatements.S_mo_474509

-- Credit: @joe-salamy-2
-- Cantor-Schroeder-Bernstein (Mathlib: Function.Embedding.schroeder_bernstein).

theorem OMA.solution : type_of% @OMA.S_mo_474509.main := by
  intro α β f g hf hg
  exact Function.Embedding.schroeder_bernstein hf hg
