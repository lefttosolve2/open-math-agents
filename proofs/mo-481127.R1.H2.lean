import OMAReductions.R_mo_481127_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_481127_R1.H2 := by
  intro x y z hx hy hz hne h
  rw [abs_le] at hx hy hz
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨hz1, hz2⟩ := hz
  interval_cases x <;> interval_cases y <;> interval_cases z <;> simp_all
