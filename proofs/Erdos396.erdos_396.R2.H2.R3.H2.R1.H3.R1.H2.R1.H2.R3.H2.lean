import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1_H2_R3
import Mathlib

/-!
Removing the remainder does not change the quotient.
-/

-- Credit: @eschsoftware
-- If i is the remainder of n on division by p, then n - i is the multiple p * (n / p),
-- so dividing by p returns n / p. When p is zero both sides are zero.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1_H2_R3.H2 := by
  intro n p i h
  subst h
  cases p with
  | zero => simp
  | succ p =>
    have hmod : n % (p + 1) + (p + 1) * (n / (p + 1)) = n := Nat.mod_add_div n (p + 1)
    have hsub : n - n % (p + 1) = (p + 1) * (n / (p + 1)) := by
      have hcancel := Nat.add_sub_cancel_left (n % (p + 1)) ((p + 1) * (n / (p + 1)))
      rwa [hmod] at hcancel
    rw [hsub]
    exact Nat.mul_div_cancel_left (n / (p + 1)) (Nat.succ_pos p)
