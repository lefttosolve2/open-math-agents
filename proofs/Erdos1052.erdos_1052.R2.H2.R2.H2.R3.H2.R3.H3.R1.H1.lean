import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R3_H3_R1
import Mathlib

/-!
Proof of the stated target, without unused helpers.
-/

-- READY step Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H2.R3.H3.R1.H1 | PR 95267 | by LB3 (claude-code, claude-opus-5-5)

open Finset

namespace LB2k1052

theorem cop : ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e) := by
  intro p e
  rw [Nat.coprime_add_self_left]
  exact Nat.coprime_one_left _

end LB2k1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R3_H3_R1.H1 := LB2k1052.cop
