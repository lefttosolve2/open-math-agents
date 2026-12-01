import OMAStatements.S_mo_345359

/-!
In `ZMod 2` the only nonzero element is `1`, and `1 + 1 = 0 ≠ 1 = 1 * 1`: the statement fails
for `n = 2`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345359.main) := by
  intro h
  have hc : ringChar (ZMod 2) ≠ 0 := by
    rw [ZMod.ringChar_zmod_n]
    norm_num
  obtain ⟨a, ha, hs⟩ := h (ZMod 2) hc 2 le_rfl
  rw [Fin.sum_univ_two, Fin.prod_univ_two] at hs
  have h0 := ha 0
  have h1 := ha 1
  revert h0 h1 hs
  generalize a 0 = x
  generalize a 1 = y
  revert x y
  decide
