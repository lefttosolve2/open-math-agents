import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R2

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R3.H3.R2.H3: hypothesis H3 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R3.H3.R2
-- Credit: @dogaozden

namespace ODStep_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R2_H3

open EuclideanGeometry 
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R2.H3 := by
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R2.H3
  intro n p L hp hn hdvd j hj
  obtain ⟨hj1, hjL⟩ := Finset.mem_Icc.mp hj
  obtain ⟨c, hc⟩ := (pow_dvd_pow p hjL).trans hdvd
  have h2 : 2 ≤ p ^ j := le_trans hp.two_le (by simpa using Nat.pow_le_pow_right hp.pos hj1)
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · simp [h] at hc
    · exact h
  have hm : p ^ j * c = p ^ j * (c - 1) + p ^ j := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  have hn' : n = p ^ j * (c - 1) + (p ^ j - 1) := by omega
  have hr : n % p ^ j = p ^ j - 1 := by
    rw [hn', Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hr]
  omega

end ODStep_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R2_H3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R2.H3 := ODStep_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R2_H3.leaf
