import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R1
import Mathlib

/-!
# Every unitary perfect number is at least `6`

A unitary perfect number is the sum of its proper unitary divisors, and is
positive. The only candidates below `6` are `0, 1, 2, 3, 4, 5`; for each of
them the defining sum is not equal to the number, so no such number is below
`6`.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R1.H3 := by
  intro n hn
  by_contra h
  have hn5 : n ≤ 5 := by omega
  interval_cases n <;>
    (unfold Erdos1052.IsUnitaryPerfect Erdos1052.properUnitaryDivisors at hn
     exact absurd hn (by decide))
