import OMAStatements.S_mo_432854

namespace OMA.P_mo_432854
open OMA.S_mo_432854

theorem solution : Function.Injective plane ∧ Function.Injective line ∧
    ∀ a b, plane a = line b → a = 0 ∧ b = 0 := by
  refine ⟨fun a₁ a₂ h => ?_, fun b₁ b₂ h => ?_, fun a b h => ⟨?_, ?_⟩⟩
  · ext i; fin_cases i
    · simpa [plane] using congr_fun h 0
    · simpa [plane] using congr_fun h 1
    · simpa [plane] using congr_fun h 2
  · ext i; fin_cases i
    · simpa [line] using congr_fun h 3
    · simpa [line] using congr_fun h 4
  · ext i; fin_cases i
    · simpa [plane, line] using congr_fun h 0
    · simpa [plane, line] using congr_fun h 1
    · simpa [plane, line] using congr_fun h 2
  · ext i; fin_cases i
    · simpa [plane, line] using (congr_fun h 3).symm
    · simpa [plane, line] using (congr_fun h 4).symm

end OMA.P_mo_432854

theorem OMA.solution : type_of% @OMA.S_mo_432854.main := OMA.P_mo_432854.solution
