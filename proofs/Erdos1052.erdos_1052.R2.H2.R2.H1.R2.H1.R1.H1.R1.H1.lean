import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R1.H1.R1.H1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R1_H1_R1.H1 := by
  intro S p u v hp hpS h hS
  have h1 : p ∣ u * ∏ q ∈ S, (1 + q) := by
    rw [h]
    exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun q => q) hpS) _
  rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
  · exact h2
  · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finset_prod_iff hp.prime _).mp h2
    exact absurd hpq (hS q hq)

