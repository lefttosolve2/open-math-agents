import OMAStatements.S_mo_321210

theorem OMA.solution : type_of% @OMA.S_mo_321210.main :=
  fun _ A B => Matrix.charpoly_mul_comm A B
