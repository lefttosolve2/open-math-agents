import OMAStatements.S_mo_99150
import Mathlib

open OMA.S_mo_99150


theorem OMA.solution : type_of% @OMA.S_mo_99150.main := by
  intro f g hf hg
  have inj : ∀ q : Polynomial ℚ, q ≠ Polynomial.C (q.coeff 0) →
      Function.Injective (Polynomial.aeval q : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ) := by
    intro q hq
    rw [injective_iff_map_eq_zero]
    intro p hp
    rw [← Polynomial.comp_eq_aeval, Polynomial.comp_eq_zero_iff] at hp
    rcases hp with hp | ⟨_, hq'⟩
    · exact hp
    · exact absurd hq' hq
  have e : ∀ q : Polynomial ℚ, q ≠ Polynomial.C (q.coeff 0) →
      Polynomial ℚ ≃ₐ[ℚ] Algebra.adjoin ℚ {q} := fun q hq =>
    (AlgEquiv.ofInjective _ (inj q hq)).trans
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval ℚ q).symm)
  exact ⟨(e f hf).symm.trans (e g hg)⟩
