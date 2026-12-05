import OMAStatements.S_mo_197787
import Mathlib

open OMA.S_mo_197787

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_197787.main) := by
  intro h
  have hs := h 3 4 (by norm_num) (by norm_num)
  have h0 : Submodule.Quotient.mk (p := boundaries (((4 : ℕ) : ℤ) - 2 * ((3 : ℕ) : ℤ)))
      (Finsupp.single (-1 : ℤ) (1 : ℂ)) = 0 := Subsingleton.elim _ _
  rw [Submodule.Quotient.mk_eq_zero] at h0
  have hle : boundaries (((4 : ℕ) : ℤ) - 2 * ((3 : ℕ) : ℤ)) ≤
      LinearMap.ker (Finsupp.lapply (R := ℂ) (M := ℂ) (-1 : ℤ)) := by
    rw [boundaries, Submodule.span_le]
    rintro x (⟨n, rfl⟩ | ⟨n, rfl⟩) <;> simp [Finsupp.single_apply] <;> omega
  have := hle h0
  simp at this
