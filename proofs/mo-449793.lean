import OMAStatements.S_mo_449793

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_449793.main := by
  have e : (Finset.univ : Finset (Fin 2 → Bool)) = {![false,false], ![false,true], ![true,false], ![true,true]} := by decide
  constructor <;> (rw [e]; simp [Finset.sum_insert]; norm_num)
