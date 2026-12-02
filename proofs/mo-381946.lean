import OMAStatements.S_mo_381946

-- Problem: Hilbert basis theorem for ℚ[x₁, …, xₙ] (MathOverflow 381946)
-- Upstream: formal-conjectures statements/mo-381946.lean (declaration OMA.S_mo_381946.main)
-- Credit: @yhay81
-- MvPolynomial (Fin n) ℚ is Noetherian (Mathlib's Hilbert basis theorem), so every ideal is
-- finitely generated.

theorem OMA.solution : type_of% @OMA.S_mo_381946.main := by
  intro n I
  exact IsNoetherian.noetherian I
