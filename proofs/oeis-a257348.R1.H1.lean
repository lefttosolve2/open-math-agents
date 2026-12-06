import OMAReductions.R_oeis_a257348_R1
import Mathlib

-- Step oeis-a257348.R1.H1

open OMA.S_oeis_a257348

/-!
The first eight iterates of 2 under sigma are 2, 3, 4, 7, 8, 15, 24, 60 and those of 5 are
5, 6, 12, 28, 56, 120, 360, 1170. The fourteen values of sigma are evaluated by the kernel; the two
lists have no common member.
-/

namespace A257348H1

theorem s2 : sigma 2 = 3 := by decide +kernel
theorem s3 : sigma 3 = 4 := by decide +kernel
theorem s4 : sigma 4 = 7 := by decide +kernel
theorem s7 : sigma 7 = 8 := by decide +kernel
theorem s8 : sigma 8 = 15 := by decide +kernel
theorem s15 : sigma 15 = 24 := by decide +kernel
theorem s24 : sigma 24 = 60 := by decide +kernel
theorem s5 : sigma 5 = 6 := by decide +kernel
theorem s6 : sigma 6 = 12 := by decide +kernel
theorem s12 : sigma 12 = 28 := by decide +kernel
theorem s28 : sigma 28 = 56 := by decide +kernel
theorem s56 : sigma 56 = 120 := by decide +kernel
theorem s120 : sigma 120 = 360 := by decide +kernel
theorem s360 : sigma 360 = 1170 := by decide +kernel

theorem it2 (i : ℕ) (hi : i ≤ 7) : (sigma^[i]) 2 = [2, 3, 4, 7, 8, 15, 24, 60].getD i 0 := by
  interval_cases i <;> simp [Function.iterate_succ_apply, s2, s3, s4, s7, s8, s15, s24]

theorem it5 (j : ℕ) (hj : j ≤ 7) : (sigma^[j]) 5 = [5, 6, 12, 28, 56, 120, 360, 1170].getD j 0 := by
  interval_cases j <;> simp [Function.iterate_succ_apply, s5, s6, s12, s28, s56, s120, s360]

theorem h1 : ∀ i j : ℕ, i ≤ 7 → j ≤ 7 → (sigma^[i]) 2 ≠ (sigma^[j]) 5 := by
  intro i j hi hj
  rw [it2 i hi, it5 j hj]
  interval_cases i <;> interval_cases j <;> decide

end A257348H1

theorem OMA.solution : OMA.R_oeis_a257348_R1.H1 := A257348H1.h1
