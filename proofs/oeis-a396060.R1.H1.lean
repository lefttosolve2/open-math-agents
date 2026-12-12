import OMAReductions.R_oeis_a396060_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a396060_R1.H1 := by
  constructor
  · intro a _ha b _hb hab
    dsimp only at hab
    omega
  · intro k _hk
    have hexp : (6 * k) ^ 2 = 36 * k ^ 2 := by ring
    exact ⟨by rw [hexp], by rw [hexp]⟩
