import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2_H1_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R2.H1.R2.H3

Credit: @DPS0340
-/

namespace Proof1052R2H2R3H2R2H2R2H1R2H3

theorem h3 : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2_H1_R2.H3 := by
  intro a ha
  have h2p : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  have hv0 : (1 + 2 ^ a).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd; have : 2 ∣ 1 := (Nat.dvd_add_left h2p).mp hd; omega
  have hodd : Odd (2 ^ a + 1) := (even_two.pow_of_ne_zero (by omega)).add_odd odd_one
  exact ⟨hv0, hodd⟩

end Proof1052R2H2R3H2R2H2R2H1R2H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2_H1_R2.H3 :=
  Proof1052R2H2R3H2R2H2R2H1R2H3.h3
