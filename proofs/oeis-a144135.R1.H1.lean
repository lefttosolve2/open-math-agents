import OMAReductions.R_oeis_a144135_R1

-- Step oeis-a144135.R1.H1: hypothesis H1 of reduction oeis-a144135.R1
-- Credit: @moopmopper
-- H1 := for 4 ≤ n, a n = 32 a(n-1) - 258 a(n-2) + 32 a(n-3) - a(n-4), where a n = C_n^(2)(8).
-- By definition a satisfies the three-term relation
--   R(n):  (n+2) a(n+2) = 16 (n+3) a(n+1) - (n+4) a n.
-- The combination R(m+2) - 16 R(m+1) + R(m) is exactly
--   (m+4) (a(m+4) - 32 a(m+3) + 258 a(m+2) - 32 a(m+1) + a m) = 0,
-- that is (E^2 - 16E + 1) ((n+2) E^2 - 16 (n+3) E + (n+4)) = (n+4) (E^2 - 16E + 1)^2 for the shift E,
-- and m + 4 is nonzero in ℚ, so the fourth-order recurrence follows.

namespace OMA.P_oeis_a144135_R1_H1

open OMA.S_oeis_a144135

theorem a_rec (n : ℕ) :
    ((n : ℚ) + 2) * a (n + 2) = 16 * ((n : ℚ) + 3) * a (n + 1) - ((n : ℚ) + 4) * a n := by
  have h : (n : ℚ) + 2 ≠ 0 := by positivity
  have e : a (n + 2) = (2 * 8 * ((n : ℚ) + 1 + 2) * a (n + 1) - ((n : ℚ) + 2 * 2) * a n) /
      ((n : ℚ) + 2) := by
    rfl
  rw [eq_div_iff h] at e
  linear_combination e

theorem recur (m : ℕ) :
    a (m + 4) = 32 * a (m + 3) - 258 * a (m + 2) + 32 * a (m + 1) - a m := by
  have h2 : ((m : ℚ) + 2) * a (m + 2) =
      16 * ((m : ℚ) + 3) * a (m + 1) - ((m : ℚ) + 4) * a m := a_rec m
  have h3 : ((m : ℚ) + 3) * a (m + 3) =
      16 * ((m : ℚ) + 4) * a (m + 2) - ((m : ℚ) + 5) * a (m + 1) := by
    have h := a_rec (m + 1)
    rw [show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega] at h
    push_cast at h
    linear_combination h
  have h4 : ((m : ℚ) + 4) * a (m + 4) =
      16 * ((m : ℚ) + 5) * a (m + 3) - ((m : ℚ) + 6) * a (m + 2) := by
    have h := a_rec (m + 2)
    rw [show m + 2 + 2 = m + 4 by omega, show m + 2 + 1 = m + 3 by omega] at h
    push_cast at h
    linear_combination h
  have hne : (m : ℚ) + 4 ≠ 0 := by positivity
  have key : ((m : ℚ) + 4) *
      (a (m + 4) - (32 * a (m + 3) - 258 * a (m + 2) + 32 * a (m + 1) - a m)) = 0 := by
    linear_combination h4 - 16 * h3 + h2
  have hz := (mul_eq_zero.mp key).resolve_left hne
  linear_combination hz

end OMA.P_oeis_a144135_R1_H1

open OMA.P_oeis_a144135_R1_H1 OMA.S_oeis_a144135 in
theorem OMA.solution : OMA.R_oeis_a144135_R1.H1 := by
  unfold OMA.R_oeis_a144135_R1.H1
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
    show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
  exact recur m
