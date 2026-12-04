import OMAStatements.S_mo_317221
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_317221.main := by
  intro s L n hL h0 hstep hprev hcross
  cases n with
  | zero => rw [h0] at hcross; omega
  | succ m =>
    have := hstep m
    have := hprev m (by omega)
    omega
