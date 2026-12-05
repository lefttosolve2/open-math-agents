import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix
open scoped Matrix.Norms.L2Operator

namespace OMA.S_mo_476117

abbrev Block := Matrix (Fin 2) (Fin 2) ℂ

def rotation (c s : ℝ) : Block :=
  !![(c : ℂ), -(s : ℂ); (s : ℂ), (c : ℂ)]

def projector : Block :=
  !![0, 0; 0, 1]

/-- Difference between the rotated and original second-coordinate projections. -/
def projectionGap (c s : ℝ) : Block :=
  rotation c s * projector * (rotation c s)ᴴ - projector

def phase (z : ℂ) : Block :=
  1 + (z - 1) • projector

/-- Difference of the original and rotated phase blocks. -/
def phaseGap (c s : ℝ) (z : ℂ) : Block :=
  rotation c s * phase z * (rotation c s)ᴴ - phase z

noncomputable def sine (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

noncomputable def cosine (n : ℕ) : ℝ := Real.sqrt (1 - (sine n)^2)

/-- Difference of the unitary evolution blocks for a spectral gap of \((n+1)^2\). -/
noncomputable def evolutionGap (n : ℕ) (t : ℝ) : Block :=
  phaseGap (cosine n) (sine n) (Complex.exp (Complex.I * (↑(((n+1 : ℝ)^2) * t) : ℂ)))

/-- Difference of generators for the corresponding two-dimensional blocks. -/
noncomputable def generatorGap (n : ℕ) : Block :=
  (((n+1 : ℝ)^2 : ℝ) : ℂ) • projectionGap (cosine n) (sine n)

noncomputable def uniformGap (t : ℝ) : ℝ :=
  ⨆ n : ℕ, ‖evolutionGap n t‖

/--
The rotation block has exact evolution gap equal to the chord length times
the magnitude of the rotation sine. A sequence with vanishing sine and
growing spectral gap has a uniform half-Hölder evolution estimate, an
unbounded generator gap and a matching lower rate along shrinking times.
These are the finite-block estimates for MathOverflow 476117.
-/
theorem main :
    (∀ (c s : ℝ) (z : ℂ), c^2 + s^2 = 1 → ‖phaseGap c s z‖ = |s| * ‖z-1‖) ∧
    (∀ (n : ℕ) (t : ℝ), ‖evolutionGap n t‖ ≤ Real.sqrt (2*|t|)) ∧
    (∀ n : ℕ, ‖generatorGap n‖ = (n+1 : ℝ) ∧
      ‖evolutionGap n (Real.pi / (n+1 : ℝ)^2)‖ = 2 / (n+1 : ℝ)) ∧
    (∀ t : ℝ, uniformGap t ≤ Real.sqrt (2*|t|)) ∧
    (∀ C η : ℝ, 0 ≤ C → 0 < η →
      ∃ t : ℝ, 0 < t ∧ t < η ∧ C*t < uniformGap t) := by
  sorry

end OMA.S_mo_476117
