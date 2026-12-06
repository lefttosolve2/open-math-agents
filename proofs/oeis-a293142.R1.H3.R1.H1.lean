import OMAReductions.R_oeis_a293142_R1_H3_R1
import Mathlib

-- Step oeis-a293142.R1.H3.R1.H1: 3121 is a nonrepunit base-5 circular prime.

/-!
3121 is 44441 in base 5 (`Nat.digits 5 3121 = [1, 4, 4, 4, 4]`). Its five cyclic permutations are
44441, 14444, 41444, 44144 and 44414 in base 5; `norm_num` evaluates each and proves it prime. The digit 4
shows that 3121 is not a repunit.
-/

open OMA.S_oeis_a293142

theorem OMA.solution : OMA.R_oeis_a293142_R1_H3_R1.H1 := by
  show 3121 ∈ S 5
  have hd : Nat.digits 5 3121 = [1, 4, 4, 4, 4] := by norm_num
  refine ⟨by norm_num, ?_, ?_⟩
  · intro i hi
    rw [hd] at hi ⊢
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i
    · norm_num [Nat.ofDigits]
    · norm_num [List.rotate, Nat.ofDigits]
    · norm_num [List.rotate, Nat.ofDigits]
    · norm_num [List.rotate, Nat.ofDigits]
    · norm_num [List.rotate, Nat.ofDigits]
  · rw [hd]
    intro h
    have := h 4 (by simp)
    omega
