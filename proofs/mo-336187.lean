import OMAStatements.S_mo_336187
import Mathlib

open OMA.S_mo_336187


theorem OMA.solution : type_of% @OMA.S_mo_336187.main := by
  intro M B bracket
  have hB : ∀ u v, B u v = u 0 * M 0 0 * v 0 + u 0 * M 0 1 * v 1 + u 1 * M 1 0 * v 0 + u 1 * M 1 1 * v 1 :=
    fun u v => rfl
  have hbr : ∀ u v, bracket u v = ![0, u 0 * v 1 - u 1 * v 0] := fun u v => rfl
  constructor
  · rintro ⟨hs, ha⟩
    have h1 := hs ![1, 0] ![0, 1]
    have h2 := ha ![1, 0] ![0, 1] ![1, 0]
    have h3 := ha ![1, 0] ![0, 1] ![0, 1]
    simp only [hB, hbr] at h1 h2 h3
    simp at h1 h2 h3
    have e : M 0 1 = 0 := by linear_combination (h1 + h2) / 2
    refine ⟨e, ?_, ?_⟩
    · linear_combination e - h1
    · linear_combination h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun u v => ?_, fun u v w => ?_⟩
    · rw [hB, hB, h1, h2, h3]; ring
    · rw [hB, hB, hbr, hbr, h1, h2, h3]; simp
