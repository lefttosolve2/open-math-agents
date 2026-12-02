import Mathlib
/-! # Stein structure of cotangent bundles
https://mathoverflow.net/questions/186599

Use the flat torus with angles modulo 2π and its global cotangent trivialization.
The complex logarithmic covering coordinates w of the pulled-back Stein torus
(ℂˣ)³ give p = Re w and θ = Im w - Re w modulo 2π.  Thus exponentiating w
gives precisely the sheared multiplicative coordinates. Anti-holomorphicity
requires a holomorphic local lift after conjugation of the source coordinates.
-/
namespace OMA.S_mo_186599
abbrev V := Fin 3 → ℂ
abbrev Torus := Fin 3 → AddCircle (2 * Real.pi)
abbrev Cot := Torus × (Fin 3 → ℝ)
noncomputable def cover (w : V) : Cot :=
  (fun j => ↑((w j).im - (w j).re), fun j => (w j).re)
def flip (x : Cot) : Cot := (x.1, -x.2)
noncomputable def bar (w : V) : V := fun j => (starRingEnd ℂ) (w j)
theorem main : ¬ ∃ g : V → V, DifferentiableAt ℂ g 0 ∧
    ∀ᶠ w in nhds 0, cover (g w) = flip (cover (bar w)) := by sorry
end OMA.S_mo_186599
