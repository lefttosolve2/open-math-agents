import Mathlib

/-!
# Equidistribution of Brillouin zones

Source: https://mathoverflow.net/questions/222101
Credit: @SirMacke

Definitions (from the linked question https://mathoverflow.net/questions/221636, as edited by j.c.):
`Γ` is a lattice in the plane (a discrete subgroup spanning it; here the plane is `ℂ` with
Lebesgue measure). The Bragg plane (line) of `L ∈ Γ`, `L ≠ 0`, is the perpendicular bisector of the
segment from `0` to `L`, i.e. `{x | dist x L = dist x 0}`. The `n`th Brillouin zone of `Γ` is the
closure of the set of points `P` such that the segment from the origin to `P` meets exactly `n - 1`
Bragg planes.

Kleptsyn's answer there shows the `n`th zone lies close to the circle of radius `c √n`. The questions
here ask whether the points (equivalently, the area) of the `n`th Brillouin zone become
equidistributed along that circle. We state the affirmative answer, for every planar lattice (the
setting of the linked question): for every arc of angles `(a, b)`, the proportion of the area of the
`n`th zone lying in the angular sector `{z | a < arg z < b}` tends to `(b - a) / (2π)` as `n → ∞`.
(Arcs are a convergence-determining class for the circle, so this is weak convergence of the
normalized angular distribution of the zone's area to the uniform measure.)

The source's further question "is it possible to say anything about the asymptotics of the outer
perimeter" is open-ended (no claim to state) and is not part of this statement.
-/

namespace OMA.S_mo_222101

open MeasureTheory Filter Topology

/-- The number of Bragg lines of `Γ` met by the segment from `0` to `P`. -/
noncomputable def braggCount (Γ : Submodule ℤ ℂ) (P : ℂ) : ℕ :=
  {L : ℂ | L ∈ Γ ∧ L ≠ 0 ∧ (segment ℝ 0 P ∩ {x : ℂ | dist x L = dist x 0}).Nonempty}.ncard

/-- The `n`th Brillouin zone of `Γ`. -/
def brillouinZone (Γ : Submodule ℤ ℂ) (n : ℕ) : Set ℂ :=
  closure {P : ℂ | braggCount Γ P = n - 1}

theorem main : ∀ (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ],
    ∀ a b : ℝ, -Real.pi ≤ a → a ≤ b → b ≤ Real.pi →
      Tendsto (fun n : ℕ =>
          (volume (brillouinZone Γ n ∩ {z : ℂ | a < Complex.arg z ∧ Complex.arg z < b})).toReal /
            (volume (brillouinZone Γ n)).toReal)
        atTop (𝓝 ((b - a) / (2 * Real.pi))) := by
  sorry

end OMA.S_mo_222101
