import OMAStatements.S_mo_155953
open Filter

theorem OMA.solution : type_of% @OMA.S_mo_155953.main := by
  constructor
  · intro m
    apply Nat.le_antisymm
    · exact Nat.find_min' _ (Nat.lt_succ_self m)
    · exact Nat.succ_le_iff.mpr (Nat.find_spec _)
  · have hs : Tendsto (fun m : ℕ => Real.sqrt m) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hi : Tendsto (fun m : ℕ => (Real.sqrt m)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hs
    convert hi using 1 <;> funext m <;> simp