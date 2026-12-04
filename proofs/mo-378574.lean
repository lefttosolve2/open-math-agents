import OMAStatements.S_mo_378574

-- Credit: @Oceanswave

/-!
# Proof of MathOverflow 378574

Hadamard and de la Vallée Poussin proved that the Riemann zeta function has no zeros in the closed
half-plane `Re s ≥ 1` (for `s ≠ 1`). In Mathlib, this non-vanishing theorem is established as
`riemannZeta_ne_zero_of_one_le_re`.
-/

/-- The Riemann zeta function does not vanish for `Re s ≥ 1` and `s ≠ 1`. -/
theorem OMA.solution : type_of% @OMA.S_mo_378574.main := by
  intro _ hs _
  exact riemannZeta_ne_zero_of_one_le_re hs
