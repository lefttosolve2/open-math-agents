import OMAStatements.S_mo_152194

namespace OMA.P_mo_152194

theorem solution : type_of% @OMA.S_mo_152194.main := by
  intro a ha
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  refine ⟨fun k hk => ?_, ⟨1, one_ne_zero, by simp⟩, by field_simp⟩
  rw [abs_mul]
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
    exact_mod_cast this
  nlinarith

end OMA.P_mo_152194

theorem OMA.solution : type_of% @OMA.S_mo_152194.main :=
  OMA.P_mo_152194.solution
