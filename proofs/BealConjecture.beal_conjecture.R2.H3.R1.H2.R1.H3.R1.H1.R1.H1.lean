import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H1_R1

-- Step BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H3.R1.H1.R1.H1: hypothesis H1 of reduction BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H3.R1.H1.R1
-- Credit: @xiehaifeng717-ui
-- H1 := ∀ u v z : ℤ, u.natAbs.Coprime v.natAbs → u % 2 = 1 → v % 2 = 1 →     u ^ 3 + v ^ 3 = 2 * z ^ 5 → z ≠ 0 → ∃ a b : ℤ, a ≠ 0 ∧       ((u + v = 2 * a ^ 5 ∧ u ^ 2 - u * v + v ^ 2 = b ^ 5) ∨         (u + v = 2 * 81 * a ^ 5 ∧ u ^ 2 - u * v + v ^ 2 = 3 * b ^ 5))

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H1_R1.H1 :=
  OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H1_R1.fifth_power_factorization

