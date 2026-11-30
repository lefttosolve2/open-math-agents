import OMAStatements.S_oeis_a048775

open OMA.S_oeis_a048775 in
theorem OMA.solution : type_of% @OMA.S_oeis_a048775.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (j : ℕ) : 2 * ((2*j+1).choose (j+1) : ℤ) = (j+1).centralBinom := by grind [Nat.centralBinom, Nat.choose_symm_half]
  have r (j : ℕ) : ((j:ℤ)+2) * (2*(j+1)+1).choose (j+1+1) = 2*(2*j+3) * (2*j+1).choose (j+1) := by
    have h := (j+1).succ_mul_centralBinom_succ
    zify at h
    grind
  have r4 := r (k+4)
  have r3 := r (k+3)
  have r2 := r (k+2)
  have r1 := r (k+1)
  simp [a, mul_add, add_assoc] at r1 r2 r3 r4 ⊢
  grind
