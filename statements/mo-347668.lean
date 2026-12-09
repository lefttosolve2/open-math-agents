import Mathlib

/-- Angular momentum as a moment map for the SO(3) action on T*ℝ³ = ℝ³ × ℝ³.
For ω in so(3) ≅ ℝ³, the Hamiltonian is H_ω(q,p) = ω · (q × p). Its Hamiltonian vector
field is (∂H/∂p, -∂H/∂q). The statement says this equals the infinitesimal rotation
(q,p) ↦ (ω × q, ω × p). -/
theorem main (ω : Fin 3 → ℝ) (q p : Fin 3 → ℝ) (i : Fin 3) :
    deriv (fun t : ℝ => dotProduct ω (crossProduct q (Function.update p i t))) (p i) = crossProduct ω q i ∧
    -deriv (fun t : ℝ => dotProduct ω (crossProduct (Function.update q i t) p)) (q i) = crossProduct ω p i := by
  sorry