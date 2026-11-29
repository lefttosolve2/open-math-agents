import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R3
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R1.H2.R2.H2.R3.H1

Credit: @DPS0340
-/

namespace W18P_Erdos396_R3H2R3H2R3H3R1H2R2H2R3H1

theorem sol : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R3.H1 := by
  intro p m hp
  conv_rhs =>
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' (b := 2 * m + 1) hp (by have := Nat.log_le_self p (m + m); omega)]
  refine Finset.card_le_card fun r hr => ?_
  simp only [Finset.mem_filter, Finset.mem_Ico] at hr ⊢
  omega

end W18P_Erdos396_R3H2R3H2R3H3R1H2R2H2R3H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R3.H1 :=
  W18P_Erdos396_R3H2R3H2R3H3R1H2R2H2R3H1.sol
