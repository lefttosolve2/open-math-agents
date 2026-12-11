import OMAReductions.R_mo_304251_R1
import Mathlib.Tactic
-- Step mo-304251.R1.H1: hypothesis H1 of reduction mo-304251.R1
-- Credit: @ehsanmok
-- For k = 2 and m = n + 4 the sum is (-1)^(n+6) * (x - 8 y + z) with x, y, z = C(n+7,7), C(n+8,7),
-- C(n+9,7). From x (n+8) = y (n+1) and y (n+9) = z (n+2) we get
-- (n+1)(n+2)(x - 8y + z) = -6 x (n+1)(n+9) < 0. The case m = 2 is a direct computation.

namespace OMA.Amo304251H1

open OMA.S_mo_304251

theorem tail (n : ℕ) : racahSum 2 (n + 4) ≠ 0 := by
  have e1 : (n + 7).choose 7 * (n + 7 + 1) = (n + 7 + 1).choose 7 * (n + 7 + 1 - 7) :=
    Nat.choose_mul_succ_eq (n + 7) 7
  have e2 : (n + 8).choose 7 * (n + 8 + 1) = (n + 8 + 1).choose 7 * (n + 8 + 1 - 7) :=
    Nat.choose_mul_succ_eq (n + 8) 7
  rw [show n + 7 + 1 - 7 = n + 1 by omega, show n + 7 + 1 = n + 8 by omega] at e1
  rw [show n + 8 + 1 - 7 = n + 2 by omega, show n + 8 + 1 = n + 9 by omega] at e2
  have hx : 0 < (n + 7).choose 7 := Nat.choose_pos (by omega)
  have hsum : racahSum 2 (n + 4) = (-1 : ℤ) ^ (n + 6) *
      (((n + 7).choose 7 : ℤ) - 8 * (n + 8).choose 7 + (n + 9).choose 7) := by
    simp only [racahSum, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    ring_nf
  set x := (n + 7).choose 7
  set y := (n + 8).choose 7
  set z := (n + 9).choose 7
  have e1' : (x : ℤ) * (n + 8) = y * (n + 1) := by exact_mod_cast e1
  have e2' : (y : ℤ) * (n + 9) = z * (n + 2) := by exact_mod_cast e2
  have hxz : (0 : ℤ) < x := by exact_mod_cast hx
  have key : ((n : ℤ) + 1) * (n + 2) * ((x : ℤ) - 8 * y + z) = -6 * x * ((n + 1) * (n + 9)) := by
    linear_combination (7 * ((n : ℤ) + 1)) * e1' - ((n : ℤ) + 1) * e2'
  rw [hsum]
  apply mul_ne_zero (pow_ne_zero _ (by norm_num))
  intro h0
  rw [h0, mul_zero] at key
  have : (0 : ℤ) < 6 * x * ((n + 1) * (n + 9)) := by positivity
  linarith

end OMA.Amo304251H1

open OMA.S_mo_304251 OMA.Amo304251H1

theorem OMA.solution : OMA.R_mo_304251_R1.H1 := by
  intro m hm h3
  rcases (show m = 2 ∨ 4 ≤ m by omega) with rfl | h4
  · decide
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 4 := ⟨m - 4, by omega⟩
    exact tail n
