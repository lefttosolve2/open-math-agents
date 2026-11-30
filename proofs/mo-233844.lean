import OMAStatements.S_mo_233844
import Mathlib

namespace OMA.P_mo_233844
open OMA.S_mo_233844

theorem not_l (x : Fin 4) : ¬ independentPair 0 x := by
  intro h
  have := h 1 0 (by intro i; fin_cases i <;> simp [vector])
  exact absurd this.1 (by decide)

theorem not_r (x : Fin 4) : ¬ independentPair x 0 := by
  intro h
  have := h 0 1 (by intro i; fin_cases i <;> simp [vector])
  exact absurd this.2 (by decide)

end OMA.P_mo_233844

open OMA.S_mo_233844 OMA.P_mo_233844 in
theorem OMA.solution : type_of% @OMA.S_mo_233844.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v w h
    have h0 := h 0
    have h1 := h 1
    fin_cases v <;> fin_cases w <;> simp_all [vector] <;> revert h0 h1 <;> decide
  · intro x y
    fin_cases x <;> fin_cases y
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
  · unfold independentPair vector; decide
  · unfold independentPair vector; decide
  · unfold independentPair vector; decide
  · intro a b c d h1 h2 h3 h4 h5 h6
    rintro ⟨hab, hac, had, hbc, hbd, hcd⟩
    have v1 := Fin.val_ne_of_ne h1
    have v2 := Fin.val_ne_of_ne h2
    have v3 := Fin.val_ne_of_ne h3
    have v4 := Fin.val_ne_of_ne h4
    have v5 := Fin.val_ne_of_ne h5
    have v6 := Fin.val_ne_of_ne h6
    have ha := a.isLt
    have hb := b.isLt
    have hc := c.isLt
    have hd := d.isLt
    rcases (by omega : a.val = 0 ∨ b.val = 0 ∨ c.val = 0 ∨ d.val = 0) with h | h | h | h
    · rw [show a = 0 from Fin.ext h] at hab; exact not_l _ hab
    · rw [show b = 0 from Fin.ext h] at hab; exact not_r _ hab
    · rw [show c = 0 from Fin.ext h] at hac; exact not_r _ hac
    · rw [show d = 0 from Fin.ext h] at had; exact not_r _ had
