import OMAReductions.R_mo_230382_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_230382_R1.H1 := by
  intro N r hN hr hrN
  exact ⟨1, N - 1, 0, le_refl _, by omega, by omega, Nat.zero_le _, by simp⟩
