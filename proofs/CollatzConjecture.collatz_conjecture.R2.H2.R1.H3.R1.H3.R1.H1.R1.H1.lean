import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @wqty123

open CollatzConjecture

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro n hn
  let P : List (ℕ × ℕ) := [(42015, 29), (44063, 29), (48159, 29), (53279, 29), (56351, 29), (95263, 29), (98335, 29), (101407, 29), (102431, 29), (110623, 29), (150559, 29), (152607, 29), (155679, 29), (161823, 29), (201759, 29), (204831, 29), (210975, 29), (219167, 29), (261151, 29)]
  apply OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1.from_pairs n 18 P
  · decide +kernel
  · rw [show (2 : ℕ) ^ 18 = 262144 by norm_num]
    simpa [P] using hn
