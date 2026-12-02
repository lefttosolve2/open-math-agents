import Mathlib

/-!
# All Irreducible Representations of the Symmetric Group are Real

Every irreducible finite-dimensional complex representation of the symmetric group S_n
admits an S_n-invariant symmetric nondegenerate bilinear form.

Source: https://mathoverflow.net/questions/507444
Credit: @thechendev-tech
-/

namespace OMA.S_mo_507444

theorem main :
    ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) [ρ.IsIrreducible],
      ∃ B : LinearMap.BilinForm ℂ V,
        (∀ v w, B v w = B w v) ∧
        (∀ v, (∀ w, B v w = 0) → v = 0) ∧
        (∀ σ : Equiv.Perm (Fin n), ∀ v w, B (ρ σ v) (ρ σ w) = B v w) := by
  sorry

end OMA.S_mo_507444
