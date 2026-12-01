import Mathlib

/-! Source: https://mathoverflow.net/questions/76701 -/

namespace OMA.S_mo_76701

open Matrix

/-- The coefficient vectors of the common eigenvalues of a matrix family. -/
def commonSpectrum {m : ℕ}
    (C : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ) : Set (Fin m → ℝ) :=
  {a | ∃ v : Fin m → ℝ, v ≠ 0 ∧ ∀ y, C y *ᵥ v = (a ⬝ᵥ y) • v}

/-- The common spectrum recovers exactly the columns of the unknown matrix. -/
theorem main : ∀ (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℝ),
    A * B = 1 → B * A = 1 →
    commonSpectrum (fun y => A * diagonal (A.transpose *ᵥ y) * B) =
      Set.range (fun j : Fin m => fun i => A i j) := by sorry

end OMA.S_mo_76701
