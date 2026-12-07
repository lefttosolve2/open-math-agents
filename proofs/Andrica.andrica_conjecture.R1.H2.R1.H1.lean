import OMAReductions.R_Andrica_andrica_conjecture_R1_H2_R1

/-! Search for `p ∈ (x², x(x+1))` coprime to `x!`, checked by the kernel; such `p < (x+1)²` must be prime. -/

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R1_H2_R1.H1 := by
  intro x a b
  have ⟨p, c, e⟩ : ∃ p ∈ Finset.Ioo (x^2) (x*(x+1)), p.Coprime x.factorial := by revert x; decide +kernel
  use p, c
  simp at c
  by_contra h
  nlinarith [Nat.minFac_sq_le_self (by omega) h, (Nat.coprime_factorial_iff (by nlinarith)).1 e]
