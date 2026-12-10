import OMAStatements.S_mse_2084716
import Mathlib

namespace MSE2084716Aux

open OMA.S_mse_2084716

theorem a_closed (n : ℕ) : aTerm n = 2 * (n.factorial : ℚ) * ((2*n).factorial : ℚ) /
      ((3*n+2).factorial : ℚ) := by
  induction n with
  | zero => simp [aTerm]
  | succ n ih =>
    rw [aTerm, ih]
    have e1 : ((n+1).factorial : ℚ) = (n + 1) * n.factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have e2 : ((2*(n+1)).factorial : ℚ) = (2*n+2) * (2*n+1) * (2*n).factorial := by
      rw [show 2*(n+1) = (2*n+1)+1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have e3 : ((3*(n+1)+2).factorial : ℚ) =
        (3*n+5) * (3*n+4) * (3*n+3) * (3*n+2).factorial := by
      rw [show 3*(n+1)+2 = (3*n+2)+1+1+1 by ring, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ]
      push_cast; ring
    rw [e1, e2, e3]
    have h1 : ((3*n+2).factorial : ℚ) ≠ 0 := by positivity
    have h2 : (3*(n:ℚ)+4) ≠ 0 := by positivity
    have h3 : (3*(n:ℚ)+5) ≠ 0 := by positivity
    have h4 : ((n:ℚ) + 4/3) ≠ 0 := by positivity
    have h5 : ((n:ℚ) + 5/3) ≠ 0 := by positivity
    field_simp
    ring

theorem b_closed (n : ℕ) : bTerm n = 3 * (n.factorial : ℚ) * ((2*(n+1)).factorial : ℚ) /
      ((3*(n+1)).factorial : ℚ) := by
  induction n with
  | zero => simp [bTerm]; norm_num [Nat.factorial]
  | succ n ih =>
    rw [bTerm, ih]
    have e1 : ((n+1).factorial : ℚ) = (n + 1) * n.factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have e2 : ((2*(n+1+1)).factorial : ℚ) = (2*n+4) * (2*n+3) * (2*(n+1)).factorial := by
      rw [show 2*(n+1+1) = (2*(n+1)+1)+1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have e3 : ((3*(n+1+1)).factorial : ℚ) =
        (3*n+6) * (3*n+5) * (3*n+4) * (3*(n+1)).factorial := by
      rw [show 3*(n+1+1) = 3*(n+1)+1+1+1 by ring, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ]
      push_cast; ring
    rw [e1, e2, e3]
    have h1 : ((3*(n+1)).factorial : ℚ) ≠ 0 := by positivity
    have h2 : (3*(n:ℚ)+4) ≠ 0 := by positivity
    have h3 : (3*(n:ℚ)+5) ≠ 0 := by positivity
    have h6 : (3*(n:ℚ)+6) ≠ 0 := by positivity
    have h4 : ((n:ℚ) + 4/3) ≠ 0 := by positivity
    have h5 : ((n:ℚ) + 5/3) ≠ 0 := by positivity
    field_simp
    ring

end MSE2084716Aux

theorem OMA.solution : type_of% @OMA.S_mse_2084716.main := by
  intro n
  refine ⟨MSE2084716Aux.a_closed n, ?_⟩
  rw [MSE2084716Aux.b_closed, Nat.cast_choose ℚ (by omega : n+1 ≤ 3*(n+1)),
    show 3*(n+1) - (n+1) = 2*(n+1) by omega]
  have e1 : ((n+1).factorial : ℚ) = (n + 1) * n.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [e1]
  have h1 : ((3*(n+1)).factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((2*(n+1)).factorial : ℚ) ≠ 0 := by positivity
  have h3 : (n.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
