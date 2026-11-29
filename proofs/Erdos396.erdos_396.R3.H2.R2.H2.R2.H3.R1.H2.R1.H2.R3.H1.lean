import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R1_H2_R3
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R1_H2_R3.H1 := by
  intro p X hp
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose,
    padicValNat_choose (by omega : X ≤ 2 * X) (Nat.lt_add_one (Nat.log p (2 * X))),
    show 2 * X - X = X by omega]
  refine Finset.card_le_card fun j hj => ?_
  rw [Finset.mem_filter, Finset.mem_Ico] at hj
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hj.1.1, by omega⟩, by omega⟩
