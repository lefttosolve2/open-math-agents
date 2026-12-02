import Mathlib

namespace OMA.S_mo_437908

theorem main :
    ∃ (A : Type) (_ : NormedRing A) (_ : NormOneClass A) (_ : CompleteSpace A)
      (_ : NormedAlgebra ℂ A),
      let QG : Set Aˣ := {u : Aˣ | ∀ a : A, ‖((u⁻¹ : Aˣ) : A) * a * (u : A)‖ = ‖a‖}
      ¬ ∃ r : Aˣ → QG, Continuous r ∧ ∀ u : QG, r u.1 = u := by sorry

end OMA.S_mo_437908
