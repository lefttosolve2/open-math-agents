import OMAStatements.S_mo_317221
import Mathlib

-- n cannot be 0 (s 0 = 0 <= L). For n = m + 1: s n <= s m + 1 <= L + 1 and L < s n.

theorem OMA.solution : type_of% @OMA.S_mo_317221.main := by
  intro s L n hL h0 hstep hprev hcross
  cases n with
  | zero => rw [h0] at hcross; omega
  | succ m =>
    have h1 := hstep m
    have h2 := hprev m (Nat.lt_succ_self m)
    omega
