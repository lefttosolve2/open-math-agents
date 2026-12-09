import Mathlib

/-!
Formal statement of the physics problem centered-cocircular-central-configurations-seven-bodies:
Centered co-circular central configurations of seven bodies (Chenciner's question)
https://lefttosolve.com/physics/p/centered-cocircular-central-configurations-seven-bodies

State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @thread3d.

The claim: the regular heptagon with equal masses is the **only** centered co-circular central configuration
of seven bodies. (Seven positive masses at distinct points of the unit circle whose centre of mass is the
centre, satisfying the Newtonian central-configuration equation for some `λ`.)

Conventions (from the problem's statement): `m_1,…,m_7 > 0`; `q_1,…,q_7` distinct points of the unit circle
with `Σ m_i q_i / Σ m_i = 0`; central configuration when there is `λ ∈ ℝ` with
`Σ_{j≠i} m_j (q_j - q_i) / ‖q_j - q_i‖³ = -λ q_i` for `i = 1,…,7`.
-/

namespace OMA.Physics.centered_cocircular_central_configurations_seven_bodies

open scoped BigOperators Real

/-- A point of the plane. -/
abbrev Pt := ℝ × ℝ

/-- The Euclidean norm of a plane vector. -/
noncomputable def nrm (v : Pt) : ℝ := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)

/-- Seven positive masses at distinct points of the unit circle with centre of mass at the origin, forming a
centered co-circular central configuration. -/
noncomputable def IsCenteredCoCircularCC (m : Fin 7 → ℝ) (q : Fin 7 → Pt) : Prop :=
  (∀ i, 0 < m i) ∧
  (∀ i j, i ≠ j → q i ≠ q j) ∧
  (∀ i, nrm (q i) = 1) ∧
  (∑ i, m i • q i = 0) ∧
  (∃ lam : ℝ, ∀ i : Fin 7,
    ∑ j ∈ (Finset.univ.erase i),
        (m j / (nrm (q j - q i)) ^ 3) • (q j - q i) = (-lam) • q i)

/-- The regular heptagon: `q i = (cos(θ + 2πi/7), sin(θ + 2πi/7))`. -/
noncomputable def regularHeptagon (theta : ℝ) (i : Fin 7) : Pt :=
  (Real.cos (theta + 2 * Real.pi * (i.val : ℝ) / 7),
   Real.sin (theta + 2 * Real.pi * (i.val : ℝ) / 7))

/-- **The problem.** Every centered co-circular central configuration of seven bodies is the regular
heptagon with equal masses. -/
theorem main :
    ∀ (m : Fin 7 → ℝ) (q : Fin 7 → Pt),
      IsCenteredCoCircularCC m q →
      ∃ theta : ℝ, (∀ i, q i = regularHeptagon theta i) ∧ (∀ i, m i = m 0) := by
  sorry

end OMA.Physics.centered_cocircular_central_configurations_seven_bodies
