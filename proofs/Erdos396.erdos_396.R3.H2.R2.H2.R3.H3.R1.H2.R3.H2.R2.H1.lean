import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3_H2_R2
import Mathlib

open Finset

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3_H2_R2.H1 := by
  intro p X hp
  have hX : X ≤ 2 * X := by omega
  have hlog : Nat.log p (2 * X) < Nat.log p (2 * X) + 1 := Nat.lt_succ_self _
  rw [Nat.centralBinom, Nat.factorization_choose hp hX hlog]
  have hsub : 2 * X - X = X := by omega
  have hI : Ico 1 (Nat.log p (2 * X) + 1) = Icc 1 (Nat.log p (2 * X)) := by
    simpa using (Ico_succ_right_eq_Icc (1 : ℕ) (Nat.log p (2 * X)))
  rw [hsub, hI]
  refine le_of_eq ?_
  congr 1
  ext j
  simp only [mem_filter]
  constructor
  · rintro ⟨hj, hc⟩
    exact ⟨hj, by simpa [two_mul] using hc⟩
  · rintro ⟨hj, hc⟩
    exact ⟨hj, by simpa [two_mul] using hc⟩
