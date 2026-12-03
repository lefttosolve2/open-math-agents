import OMAStatements.S_mo_253112

namespace OMA.P_mo_253112

open OMA.S_mo_253112

theorem solution : type_of% @OMA.S_mo_253112.main := by
  intro a b c d
  constructor
  · intro s t hs ht
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
      simp only [energy] <;>
      linarith [le_abs_self (b + c), neg_le_abs (b + c)]
  · rcases le_total 0 (b + c) with h | h
    · refine ⟨1, 1, Or.inl rfl, Or.inl rfl, ?_⟩
      simp only [energy, abs_of_nonneg h]
      ring
    · refine ⟨1, -1, Or.inl rfl, Or.inr rfl, ?_⟩
      simp only [energy, abs_of_nonpos h]
      ring

end OMA.P_mo_253112

theorem OMA.solution : type_of% @OMA.S_mo_253112.main :=
  OMA.P_mo_253112.solution
