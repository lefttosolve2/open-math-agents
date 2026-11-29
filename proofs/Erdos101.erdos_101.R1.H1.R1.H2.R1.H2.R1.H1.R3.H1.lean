import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.R3.H1
-- Credit: @BobAlex1234
-- A sum of values each at most M is at most M times the number of terms.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3.H1 := by
  intro I f M h
  calc
    ∑ i ∈ I, f i ≤ ∑ i ∈ I, M := Finset.sum_le_sum h
    _ = I.card * M := Finset.sum_const_nat (fun _ _ => rfl)
    _ = M * I.card := Nat.mul_comm _ _
