import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R4.H1
-- Credit: @BobAlex1234

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4.H1 := by
  intro p m hp hm hdiv
  obtain ⟨k, rfl⟩ := hdiv
  have hk : k ≠ 0 := by
    intro hk0
    subst hk0
    omega
  have hmul := Nat.factorization_mul (Nat.ne_of_gt (Nat.Prime.pos hp)) hk
  have happ : (p * k).factorization p = p.factorization p + k.factorization p := by
    simpa [Finsupp.add_apply] using congrArg (fun f : ℕ →₀ ℕ => f p) hmul
  rw [happ, Nat.Prime.factorization_self hp, Nat.mul_div_cancel_left k (Nat.Prime.pos hp)]
  exact Nat.add_comm _ _
