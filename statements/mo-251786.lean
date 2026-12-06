import Mathlib
/-! # Can bulk diagonalization determine the boundary eigenvectors?
https://mathoverflow.net/questions/251786
-/
namespace OMA.S_mo_251786
noncomputable abbrev H := lp (fun _ : ℕ => ℂ) 2
abbrev Op := H →L[ℂ] H
/-- Even for a prescribed nonconstant bulk Hamiltonian, any unit boundary vector
can be made an eigenvector or a noneigenvector by changing only the lift. -/
theorem main : ∀ (T : StarSubalgebra ℂ Op) (j : T →⋆ₐ[ℂ] C(Circle, ℂ)), Function.Surjective j →
    (∀ A : Op, IsCompactOperator A → A ∈ T) →
    (∀ A : T, j A = 0 ↔ IsCompactOperator (A : Op)) →
    ∀ H₀ : T, IsSelfAdjoint H₀ → (∃ x y, j H₀ x ≠ j H₀ y) →
    ∀ v w : H, ‖v‖ = 1 → ‖w‖ = 1 → inner ℂ w v = 0 →
    ∃ A B : T, IsSelfAdjoint A ∧ IsSelfAdjoint B ∧ j A = j H₀ ∧ j B = j H₀ ∧
      (A : Op) v = v ∧ ∀ c : ℂ, (B : Op) v ≠ c • v := by sorry
end OMA.S_mo_251786
