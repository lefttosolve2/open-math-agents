import OMAReductions.R_oeis_a224481_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a224481_R1.H1 := by
  constructor
  · intro a _ha b _hb hab
    dsimp only at hab
    omega
  · intro m hm
    refine ⟨by omega, ?_, ?_⟩
    · have hexp : (6 * m + 2) ^ 2 = 36 * m ^ 2 + 24 * m + 4 := by ring
      rw [hexp]
      omega
    · have hexp : (6 * m + 2) ^ 2 = 36 * m ^ 2 + 24 * m + 4 := by ring
      rw [hexp]
      omega
