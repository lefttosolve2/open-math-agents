import OMAStatements.S_mo_137270

open OMA.S_mo_137270 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137270.main) := fun ⟨R, hR⟩ => by
  let p : Ω := ⟨0, by constructor <;> norm_num⟩
  have := hR 0 contDiff_const p
  have := hR 1 contDiff_const p
  simp [A] at *
  linarith
