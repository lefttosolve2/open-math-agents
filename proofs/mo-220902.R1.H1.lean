import OMAReductions.R_mo_220902_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_220902_R1.H1 := by
  constructor
  · intro a ha b hb hab
    have ha2 : 2 ≤ a := ha.1
    have hb2 : 2 ≤ b := hb.1
    dsimp only at hab
    have hza : 7 ≤ 4 * a ^ 2 + 4 * a := by nlinarith
    have hzb : 7 ≤ 4 * b ^ 2 + 4 * b := by nlinarith
    have heq : 4 * a ^ 2 + 4 * a = 4 * b ^ 2 + 4 * b := by omega
    nlinarith
  · intro m hm
    have h7 : 7 ≤ 4 * m ^ 2 + 4 * m := by nlinarith
    rw [Nat.cast_sub h7]
    push_cast
    ring
