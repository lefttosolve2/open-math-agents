import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R3

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R3.H3 := by
  intro p q hp hlt
  have : Fact p.Prime := ⟨hp⟩
  have hleg := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := p) (k := q) (n := q)
  have hpos_val : 0 < padicValNat p ((q + q).choose q) := by grind
  have hfac_pos : 0 < ((q + q).choose q).factorization p := by
    rw [Nat.factorization_def _ hp]
    omega
  rw [Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (q + q)))] at hfac_pos
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hfac_pos
  grind
