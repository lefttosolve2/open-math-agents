import OMAStatements.S_mo_224874

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_224874.main := by
  exact fun m n => Nat.gcd_rec m n
