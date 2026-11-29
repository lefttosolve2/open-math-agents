import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1_H2_R1_H1_R1
import Mathlib

namespace OMAE396Mod

theorem mod_eq_of_dvd_sub : ∀ n p i : ℕ, i < p → i ≤ n → p ∣ n - i → n % p = i := by
  rintro n p i hip hin ⟨k, hk⟩
  have h : n = p * k + i := by omega
  rw [h, Nat.mul_add_mod, Nat.mod_eq_of_lt hip]

end OMAE396Mod

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1_H2_R1_H1_R1.H1 :=
  OMAE396Mod.mod_eq_of_dvd_sub
