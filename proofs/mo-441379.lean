import OMAStatements.S_mo_441379
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_441379.main := by
  intro r C
  let S : Finset (ℕ × ℕ) := {(0,0), (1,0), (0,1), (1,1)}
  obtain ⟨d, hd, ⟨x,y⟩, color, h⟩ := Combinatorics.exists_mono_homothetic_copy S C
  have h00 := h (0,0) (by simp [S])
  have h10 := h (1,0) (by simp [S])
  have h01 := h (0,1) (by simp [S])
  have h11 := h (1,1) (by simp [S])
  simp [Prod.smul_mk, Nat.add_comm d x, Nat.add_comm d y] at h00 h10 h01 h11
  exact ⟨x, y, d, hd, h00.trans h10.symm, h00.trans h01.symm, h00.trans h11.symm⟩
