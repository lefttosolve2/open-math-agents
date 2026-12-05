import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1_H2_R1
import Mathlib

/-!
Proof of `Erdos1160.erdos_1160.R1.H2.R1.H2.R1.H2`:
the number of groups does not decrease along powers of two, from Lovász's
cancellation lemma `g n ≤ g (2 * n)`.
-/

open Erdos1160

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H2_R1.H2 := by
  intro m hm
  have h : 2 * 2 ^ (m - 1) = 2 ^ m := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  simpa [h] using OMA.R_Erdos1160_erdos_1160_R1.g_le_g_two_mul (2 ^ (m - 1))
