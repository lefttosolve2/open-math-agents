import OMAStatements.S_mo_306797

open CongruenceSubgroup UpperHalfPlane in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306797.main) := by
  intro h
  apply h 1 0 one_pos
  refine ⟨1, fun n => if n = 0 then 1 else 0, ?_, ?_, ?_⟩
  · intro h1
    have := congrArg (fun f : ModularForm (Gamma1 1) 0 => f I) h1
    simp at this
  · intro n
    rw [ModularForm.qExpansion_one]
    rcases n with _ | n <;> simp [PowerSeries.coeff_one]
  · refine ⟨2, fun p hp _ => ?_⟩
    simp [show p ≠ 0 by omega]
