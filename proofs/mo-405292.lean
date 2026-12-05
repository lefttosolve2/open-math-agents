import OMAStatements.S_mo_405292
import Mathlib

namespace OMA.P405292
open MvPolynomial

noncomputable def shear (p : ℕ) [Fact p.Prime] (n : ℕ) :
    MvPolynomial (Fin 2) (ZMod p) ≃ₐ[ZMod p] MvPolynomial (Fin 2) (ZMod p) :=
  AlgEquiv.ofAlgHom (aeval ![X 0 + X 1 ^ n, X 1]) (aeval ![X 0 - X 1 ^ n, X 1])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp)

lemma shear_X0 (p : ℕ) [Fact p.Prime] (n : ℕ) :
    shear p n (X 0) = X 0 + X 1 ^ n := by
  simp [shear]

end OMA.P405292

theorem OMA.solution : type_of% @OMA.S_mo_405292.main := by
  intro p _
  refine Infinite.of_injective (OMA.P405292.shear p) ?_
  intro m n h
  have h1 := congrArg (fun e => e (MvPolynomial.X 0)) h
  simp only [OMA.P405292.shear_X0, add_right_inj] at h1
  have h2 := congrArg (fun q => MvPolynomial.totalDegree q) h1
  simpa [MvPolynomial.totalDegree_X_pow] using h2
