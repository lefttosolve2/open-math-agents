import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R3.H3.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R2.H2.R1.H2.R3.H3.R3
-- Credit: @dogaozden

namespace ODStep_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3_H2

open EuclideanGeometry 
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3.H2 := by
  unfold OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3.H2
  intro m p hm hp hmp
  have key : ∀ k : ℕ, k ≤ 9 → ¬ p ∣ m.descFactorial k := by
    intro k
    induction k with
    | zero =>
      intro _ h
      rw [Nat.descFactorial_zero] at h
      exact hp.one_lt.ne' (Nat.dvd_one.mp h)
    | succ k ih =>
      intro hk h
      rw [Nat.descFactorial_succ] at h
      rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h1
      · have hpos : 0 < m - k := by omega
        have := Nat.le_of_dvd hpos h1
        omega
      · exact ih (by omega) h1
  exact Nat.factorization_eq_zero_of_not_dvd (key 9 le_rfl)

end ODStep_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3_H2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3.H2 := ODStep_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3_H2.leaf
