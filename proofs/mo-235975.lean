import OMAStatements.S_mo_235975
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_235975.main := by
  intro a b
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨ha, hb, hab⟩
    refine ⟨ha, div_ne_zero hb ha, ?_⟩
    intro h
    rw [div_eq_one_iff_eq ha] at h
    exact hab h.symm
  · rintro ⟨ha, hb, hab⟩
    refine ⟨ha, ?_, ?_⟩
    · rintro rfl
      simp at hb
    · rintro rfl
      exact hab (div_self ha)
  · intro ha
    exact mul_div_cancel₀ b ha
