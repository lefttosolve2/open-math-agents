import OMAStatements.S_mo_393556
import Mathlib

open OMA.S_mo_393556


theorem OMA.solution : type_of% @OMA.S_mo_393556.main := by
  refine ⟨fun w => ⟨?_, ?_⟩, fun z n => ?_⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨Complex.exp_ne_zero z, by rw [Complex.norm_exp, ← Real.exp_zero]; exact Real.exp_le_exp.mpr hz⟩
  · rintro ⟨hw, hw1⟩
    refine ⟨Complex.log w, ?_, Complex.exp_log hw⟩
    rw [Complex.log_re]
    exact Real.log_nonpos (norm_nonneg w) hw1
  · exact Complex.exp_periodic.int_mul n z
