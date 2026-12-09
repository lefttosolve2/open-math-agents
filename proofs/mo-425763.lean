import OMAStatements.S_mo_425763
import Mathlib

-- Problem: mo-425763
-- Upstream: https://mathoverflow.net/questions/425763
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_425763.main := by
  intro n
  have h : MvPolynomial.symmetricSubalgebra (Fin n) ℂ = OMA.S_mo_425763.invariants n := by
    ext φ; rfl
  exact ⟨(MvPolynomial.esymmAlgEquiv (Fin n) ℂ (Fintype.card_fin n)).trans (Subalgebra.equivOfEq _ _ h)⟩
