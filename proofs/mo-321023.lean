import OMAStatements.S_mo_321023

-- Counterexample: the dihedral group of order 8 has exponent 4, so for `n = 4` every element
-- is marginal for `x^4`, but the rotation `r 1` is not central.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321023.main) := by
  intro h
  have hm := (h (DihedralGroup 4) 4 (by norm_num) (DihedralGroup.r 1)).1 (by decide)
  have hc := Subgroup.mem_center_iff.1 hm.1 (DihedralGroup.sr 0)
  exact absurd hc (by decide)
