import OMAReductions.R_Andrica_andrica_conjecture_ferreira_large_n_R1_H1_R1_H1_R1
import Mathlib

/-!
# Andrica.andrica_conjecture.ferreira_large_n.R1.H1.R1.H1.R1.H1: shifting the index

A prime in `(m (m+1), (m+1)^2)` for `m = x - 1` is a prime in `(x (x-1), x^2)`.
-/

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨N, hN⟩
  rw [Filter.eventually_atTop]
  refine ⟨N + 1, fun x hx => ?_⟩
  obtain ⟨p, h1, h2, hp⟩ := hN (x - 1) (by omega)
  rw [show x - 1 + 1 = x by omega] at h1 h2
  exact ⟨p, Finset.mem_Ioo.mpr ⟨by rw [mul_comm]; exact h1, h2⟩, hp⟩
