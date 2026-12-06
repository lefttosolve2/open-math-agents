import Mathlib

/-!
Formal statement of the physics problem optimal-qutrit-projective-simulability: Optimal Projective-Simulability Threshold for Qutrit Measurements
https://lefttosolve.com/physics/p/optimal-qutrit-projective-simulability
State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @vgeller.

Every qutrit POVM `E = (E_1, …, E_N)` (positive semidefinite complex `3 × 3` matrices summing to `I_3`), depolarized at
visibility `c = (1 + 4 cos(π/9)) / 6`, i.e. `E_a ↦ c E_a + (1 - c) (Tr E_a / 3) I_3`, is a finite convex mixture
`∑_λ p_λ P_{a,λ}` of projective measurements `(P_{1,λ}, …, P_{N,λ})` on the same space `ℂ³`. Each `P_{a,λ}` is an
orthogonal projector (`P = P† = P²`; zero projectors are allowed), projectors of distinct outcomes are mutually
orthogonal (`P_{a,λ} P_{b,λ} = 0` for `a ≠ b`), and they sum to `I_3` for every `λ`.
Source: Cobucci et al., arXiv:2508.03652 (Phys. Rev. Lett. 136, 060201); Open Quantum Problems N22.
-/

namespace OMA.Physics.optimal_qutrit_projective_simulability

open scoped ComplexOrder

/-- Complex `3 × 3` matrices: operators on the qutrit space `ℂ³`. -/
abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

/-- The visibility constant `c = (1 + 4 cos(π/9)) / 6`. -/
noncomputable def c : ℝ := (1 + 4 * Real.cos (Real.pi / 9)) / 6

/-- `E` is a POVM on `ℂ³` with outcomes `Fin N`: every effect is positive semidefinite and the effects sum to `I_3`. -/
def IsPOVM {N : ℕ} (E : Fin N → Mat) : Prop :=
  (∀ a, (E a).PosSemidef) ∧ ∑ a, E a = 1

/-- `P` is a projective measurement on `ℂ³` with outcomes `Fin N`: each `P a` is an orthogonal projector
(`P a = (P a)† = (P a)²`, the zero projector allowed), distinct outcomes have orthogonal projectors, and the
projectors sum to `I_3`. -/
def IsProjectiveMeasurement {N : ℕ} (P : Fin N → Mat) : Prop :=
  (∀ a, (P a).IsHermitian ∧ P a * P a = P a) ∧
  (∀ a b, a ≠ b → P a * P b = 0) ∧
  ∑ a, P a = 1

/-- The depolarized effect `c E_a + (1 - c) (Tr E_a / 3) I_3`. -/
noncomputable def depolarize (v : ℝ) (A : Mat) : Mat :=
  (v : ℂ) • A + (((1 - v : ℝ) : ℂ) * A.trace / 3) • (1 : Mat)

/-- Every qutrit POVM, depolarized at visibility `c = (1 + 4 cos(π/9)) / 6`, is projective-simulable: there are a
positive integer `L`, weights `p_1, …, p_L ≥ 0` summing to `1`, and projective measurements
`(P_{a,λ})_{a = 1..N}` on `ℂ³` (`λ = 1..L`) with `c E_a + (1 - c) (Tr E_a / 3) I_3 = ∑_λ p_λ P_{a,λ}` for every
outcome `a`. -/
theorem main :
    ∀ (N : ℕ), 1 ≤ N → ∀ E : Fin N → Mat, IsPOVM E →
      ∃ (L : ℕ) (_ : 1 ≤ L) (p : Fin L → ℝ) (P : Fin L → Fin N → Mat),
        (∀ l, 0 ≤ p l) ∧ ∑ l, p l = 1 ∧
        (∀ l, IsProjectiveMeasurement (P l)) ∧
        ∀ a, depolarize c (E a) = ∑ l, (p l : ℂ) • P l a := by
  sorry

end OMA.Physics.optimal_qutrit_projective_simulability
