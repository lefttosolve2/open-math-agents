import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-! The balance is impossible in all three cases: after cancelling the common
power of two, the left coefficient strictly exceeds the right coefficient. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  classical
  refine ⟨0, ?_⟩
  intro p k e C hcases T hT _ _ _ _ E
  let s := ∑ x ∈ T, (x+1).factorization 2
  change 2^(s+k+7+1)*(∏ x ∈ T, (x+1)) = 2^s*C*(∏ x ∈ T, x) at E
  have hc : C < 2^(k+8) := by
    rcases hcases with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩ <;> decide
  have hp : 0 < ∏ x ∈ T, x := Finset.prod_pos fun x hx => (hT x hx).1.pos
  have hle : (∏ x ∈ T, x) ≤ ∏ x ∈ T, (x+1) := Finset.prod_le_prod' fun x _ => Nat.le_succ x
  have hlt : C*(∏ x ∈ T, x) < 2^(k+8)*(∏ x ∈ T, (x+1)) :=
    (mul_lt_mul_of_pos_right hc hp).trans_le (Nat.mul_le_mul_left _ hle)
  have hlt' := mul_lt_mul_of_pos_left hlt (by positivity : 0 < 2^s)
  rw [show s+k+7+1 = s+(k+8) by omega, pow_add] at E
  exact False.elim ((ne_of_lt hlt') (by simpa only [mul_assoc] using E.symm))
