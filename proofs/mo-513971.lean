import OMAStatements.S_mo_513971
import Mathlib

open OMA.S_mo_513971

theorem OMA.mo513971_three : ∀ a b c d e f g h i : Bool,
    Stable (iter 3 (toRows ![![a, b, c], ![d, e, f], ![g, h, i]])) := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_513971.main := by
  refine ⟨fun A => ?_, ?_⟩
  · have hA : A = ![![A 0 0, A 0 1, A 0 2], ![A 1 0, A 1 1, A 1 2], ![A 2 0, A 2 1, A 2 2]] := by
      funext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [hA]
    exact OMA.mo513971_three _ _ _ _ _ _ _ _ _
  · refine ⟨![![false, true, false], ![true, false, true], ![true, true, false]], ?_⟩
    intro t h1 h2
    have : t = 1 ∨ t = 2 := by omega
    rcases this with rfl | rfl <;> decide +kernel
