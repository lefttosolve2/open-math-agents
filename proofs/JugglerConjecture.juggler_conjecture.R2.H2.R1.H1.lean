import OMAReductions.R_JugglerConjecture_juggler_conjecture_R2_H2_R1
import Mathlib
-- Step JugglerConjecture.juggler_conjecture.R2.H2.R1.H1: hypothesis H1 of reduction
-- JugglerConjecture.juggler_conjecture.R2.H2.R1
-- Credit: @ehsanmok
-- For odd n >= 3 the step gives floor(n^(3/2)) = floor(n sqrt n) > n. A second step either grows again (odd
-- value) or takes floor(sqrt m) with m <= n^(3/2) < n^2, which is below n. So no cycle of length 1 or 2 through n.

open JugglerConjecture

namespace OMA.AJuggler12

theorem rpow32 (x : ℝ) (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
  rcases hx.lt_or_eq with h | h
  · rw [Real.rpow_add h, Real.rpow_one]
  · subst h; rw [Real.zero_rpow (by norm_num)]; simp

theorem step_odd (m : ℕ) (hm : Odd m) : jugglerStep m = ⌊(m : ℝ) * Real.sqrt m⌋₊ := by
  unfold jugglerStep
  rw [if_neg (Nat.not_even_iff_odd.mpr hm), rpow32 _ (Nat.cast_nonneg _)]

theorem step_even (m : ℕ) (hm : Even m) : jugglerStep m = ⌊Real.sqrt m⌋₊ := by
  unfold jugglerStep
  rw [if_pos hm, ← Real.sqrt_eq_rpow]

theorem odd_grows (m : ℕ) (hm : Odd m) (h3 : 3 ≤ m) : m < jugglerStep m := by
  rw [step_odd m hm]
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast h3
  have hs : (3 / 2 : ℝ) ≤ Real.sqrt m := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    nlinarith
  have hge : (m : ℝ) + 1 ≤ (m : ℝ) * Real.sqrt m := by nlinarith
  have : m + 1 ≤ ⌊(m : ℝ) * Real.sqrt m⌋₊ := Nat.le_floor (by push_cast; linarith)
  omega

end OMA.AJuggler12

theorem OMA.solution : OMA.R_JugglerConjecture_juggler_conjecture_R2_H2_R1.H1 := by
  intro n k h1 hodd hk0 hk2
  have h3 : 3 ≤ n := by obtain ⟨t, rfl⟩ := hodd; omega
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast h3
  have hmn : n < jugglerStep n := OMA.AJuggler12.odd_grows n hodd h3
  interval_cases k
  · simp only [Function.iterate_one]
    exact hmn.ne'
  · rw [Function.iterate_succ_apply', Function.iterate_one]
    rcases Nat.even_or_odd (jugglerStep n) with he | ho
    · rw [OMA.AJuggler12.step_even _ he]
      intro heq
      have hm_le : ((jugglerStep n : ℕ) : ℝ) ≤ (n : ℝ) * Real.sqrt n := by
        rw [OMA.AJuggler12.step_odd n hodd]
        exact Nat.floor_le (by positivity)
      have hn_le : (n : ℝ) ≤ Real.sqrt (jugglerStep n : ℕ) := by
        have := Nat.floor_le (Real.sqrt_nonneg ((jugglerStep n : ℕ) : ℝ))
        rw [heq] at this
        exact this
      have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (jugglerStep n))
      have hn2 : (n : ℝ) ^ 2 ≤ (jugglerStep n : ℝ) := by
        nlinarith [Real.sqrt_nonneg ((jugglerStep n : ℕ) : ℝ)]
      have hsn : Real.sqrt (n : ℝ) < n := by
        rw [Real.sqrt_lt' (by linarith)]
        nlinarith
      nlinarith
    · have := OMA.AJuggler12.odd_grows _ ho (by omega)
      omega
