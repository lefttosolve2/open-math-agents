import OMAStatements.S_mo_235369
import Mathlib.Tactic

open OMA.S_mo_235369

theorem OMA.solution : type_of% @OMA.S_mo_235369.main := by
  intro n x y hxy
  have hd : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  induction n with
  | zero =>
    simp [H]
    field_simp
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hF : ((n+1).factorial : ℝ) ≠ 0 := by positivity
    have hn : (n : ℝ) + 2 ≠ 0 := by positivity
    have hn' : 2 + (n : ℝ) ≠ 0 := by positivity
    have hp : (2 : ℝ)^(n+1) ≠ 0 := by positivity
    have hx2 : H (n+2) x = 2*x*H (n+1) x - 2*((n:ℝ)+1)*H n x := rfl
    have hy2 : H (n+2) y = 2*y*H (n+1) y - 2*((n:ℝ)+1)*H n y := rfl
    have hx3 : H (n+1+2) x = 2*x*H (n+2) x - 2*((n:ℝ)+2)*H (n+1) x := by
      rw [H, Nat.cast_succ]
      ring
    have hy3 : H (n+1+2) y = 2*y*H (n+2) y - 2*((n:ℝ)+2)*H (n+1) y := by
      rw [H, Nat.cast_succ]
      ring
    rw [hx3, hy3, hx2, hy2, pow_succ (2 : ℝ) (n+2), pow_succ (2 : ℝ) (n+1),
      Nat.factorial_succ (n+1)]
    push_cast
    have hnn : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp [hn, hn', hnn]
    ring_nf
