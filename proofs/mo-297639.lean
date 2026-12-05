import OMAStatements.S_mo_297639
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_297639.main := by
  intro E _ _ _ R center r P S hS
  have h0 : S 0 = P := by simp [S, P]
  have hPP : P.comp P = P := by
    have h := hS 0 0 le_rfl le_rfl
    rw [add_zero, h0] at h
    exact h.symm
  refine ⟨h0, fun t ht x => ?_, ?_, ?_⟩
  · have h := hS 0 t le_rfl ht
    rw [zero_add, h0] at h
    exact ⟨S t x, (congrArg (fun T : E →L[ℂ] E => T x) h).symm⟩
  · rintro x ⟨y, rfl⟩
    rw [h0]
    exact congrArg (fun T : E →L[ℂ] E => T y) hPP
  · rw [h0]
    constructor
    · intro h x
      exact ⟨x, by rw [h]; rfl⟩
    · intro hsurj
      ext x
      obtain ⟨y, rfl⟩ := hsurj x
      exact congrArg (fun T : E →L[ℂ] E => T y) hPP
