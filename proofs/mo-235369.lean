import OMAStatements.S_mo_235369
import Mathlib

namespace MO235369

open OMA.S_mo_235369

theorem Hstep (k : ℕ) (x : ℝ) :
    H (k + 2) x = 2 * x * H (k + 1) x - 2 * ((k : ℝ) + 1) * H k x := by
  rw [H]

end MO235369

theorem OMA.solution : type_of% @OMA.S_mo_235369.main := by
  intro n x y hxy
  have hne : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  induction n with
  | zero =>
    have h2x : OMA.S_mo_235369.H (0 + 2) x = 2 * x * (2 * x) - 2 * (((0 : ℕ) : ℝ) + 1) * 1 :=
      MO235369.Hstep 0 x
    have h2y : OMA.S_mo_235369.H (0 + 2) y = 2 * y * (2 * y) - 2 * (((0 : ℕ) : ℝ) + 1) * 1 :=
      MO235369.Hstep 0 y
    have h1x : OMA.S_mo_235369.H (0 + 1) x = 2 * x := rfl
    have h1y : OMA.S_mo_235369.H (0 + 1) y = 2 * y := rfl
    have h0y : OMA.S_mo_235369.H 0 y = 1 := rfl
    rw [Finset.sum_range_one, h2x, h2y, h1x, h1y, h0y]
    simp only [Nat.factorial, Nat.cast_one, Nat.cast_zero, pow_zero, zero_add]
    field_simp
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have e1 : OMA.S_mo_235369.H (n + 1 + 2) x
        = 2 * x * OMA.S_mo_235369.H (n + 2) x
          - 2 * ((n : ℝ) + 1 + 1) * OMA.S_mo_235369.H (n + 1) x := by
      have h := MO235369.Hstep (n + 1) x
      push_cast at h
      exact h
    have e2 : OMA.S_mo_235369.H (n + 1 + 2) y
        = 2 * y * OMA.S_mo_235369.H (n + 2) y
          - 2 * ((n : ℝ) + 1 + 1) * OMA.S_mo_235369.H (n + 1) y := by
      have h := MO235369.Hstep (n + 1) y
      push_cast at h
      exact h
    have e3 : OMA.S_mo_235369.H (n + 2) y
        = 2 * y * OMA.S_mo_235369.H (n + 1) y - 2 * ((n : ℝ) + 1) * OMA.S_mo_235369.H n y :=
      MO235369.Hstep n y
    have e5 : OMA.S_mo_235369.H (n + 1 + 1) x = OMA.S_mo_235369.H (n + 2) x := rfl
    have e6 : OMA.S_mo_235369.H (n + 1 + 1) y = OMA.S_mo_235369.H (n + 2) y := rfl
    rw [e1, e2, e5, e6, e3, Nat.factorial_succ (n + 1)]
    have hF : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
    have hn2 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
