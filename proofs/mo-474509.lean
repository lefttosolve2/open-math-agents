import OMAStatements.S_mo_474509

namespace OMA.X_mo_474509

theorem X_main : type_of% @OMA.S_mo_474509.main := by
  intro α β f g hf hg
  exact Function.Embedding.schroeder_bernstein hf hg

end OMA.X_mo_474509

theorem OMA.solution : type_of% @OMA.S_mo_474509.main := OMA.X_mo_474509.X_main
