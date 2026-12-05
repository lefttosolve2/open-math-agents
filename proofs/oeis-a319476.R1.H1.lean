import OMAReductions.R_oeis_a319476_R1

-- Step oeis-a319476.R1.H1: hypothesis H1 of reduction oeis-a319476.R1
-- Credit: @58trgrgy2s-oss
-- Base cases by kernel computation: a 1 = 0 = b 0 - 1 and a 4 = 2 = b 1 - 1 (all 24 permutations of Fin 4).

namespace OMA.P_oeis_a319476_R1_H1
open OMA.S_oeis_a319476
theorem a1 : a 1 = 0 := by decide +kernel
theorem a4 : a 4 = 2 := by decide +kernel
theorem b0 : b 0 = 1 := by decide +kernel
theorem b1 : b 1 = 3 := by decide +kernel
end OMA.P_oeis_a319476_R1_H1

theorem OMA.solution : OMA.R_oeis_a319476_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · simp only [Nat.reducePow, Nat.sub_self]
    rw [OMA.P_oeis_a319476_R1_H1.a1, OMA.P_oeis_a319476_R1_H1.b0]
  · simp only [Nat.reducePow, Nat.reduceSub]
    rw [OMA.P_oeis_a319476_R1_H1.a4, OMA.P_oeis_a319476_R1_H1.b1]

