import OMAReductions.R_SternPrime_isSternPrime_iff_R1_H1_R1_H2_R1

/-!
Proof of `OMA.R_SternPrime_isSternPrime_iff_R1_H1_R1_H2_R1.H1`.
-/

theorem OMA.solution : OMA.R_SternPrime_isSternPrime_iff_R1_H1_R1_H2_R1.H1 := by
  intro h q hq hstern
  rcases h q hq hstern.1 with ⟨b, hb, hlt, hp⟩
  exact False.elim (hstern.2 ⟨q - 2 * b ^ 2, b, hp, hb, (Nat.sub_add_cancel (Nat.le_of_lt hlt)).symm⟩)
