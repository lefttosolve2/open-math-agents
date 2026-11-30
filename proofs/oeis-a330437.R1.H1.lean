import OMAReductions.R_oeis_a330437_R1
import Mathlib

/-! A prime start is already prime after zero iterations. -/

theorem OMA.solution : OMA.R_oeis_a330437_R1.H1 := fun _ _ hp => ⟨0, hp⟩
