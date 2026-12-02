import OMAStatements.S_mo_317221
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_317221.main := by
  intro s L n hL h0 hstep hprev hcross
  rcases n with _ | n
  · rw [h0] at hcross
    omega
  · have h1 := hstep n
    have h2 := hprev n (by omega)
    omega
