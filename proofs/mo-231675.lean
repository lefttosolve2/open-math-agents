import OMAStatements.S_mo_231675

theorem OMA.solution : type_of% @OMA.S_mo_231675.main := by
  intro d t hd
  refine ⟨fun x => ?_, ?_⟩
  · have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    rw [div_le_iff₀ hd0]
    norm_cast
    rw [Nat.mul_comm]
  · rw [Nat.card_Icc]
    omega
