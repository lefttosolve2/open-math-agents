import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2_H3_R2.H1 := by
  intro p e hp he
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [Nat.factorization_def _ Nat.prime_three, Nat.factorization_def _ Nat.prime_three,
    Nat.factorization_def _ Nat.prime_three]
  have h := padicValNat.pow_add_pow (p := 3) (by decide : Odd 3) (show 3 ∣ p + 1 by omega)
    (show ¬ 3 ∣ p by omega) he
  rw [one_pow] at h
  rw [add_comm 1 (p ^ e), add_comm 1 p]
  exact h
