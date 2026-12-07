import Mathlib

/-!
# Optimal projective-simulability threshold for qutrit measurements

Let `N ≥ 1` and let `E = (E_1, …, E_N)` be a POVM on `ℂ³`: positive semidefinite complex
`3 × 3` matrices with `∑ E_a = I_3`.  Define

`c = (1 + 4 cos(π/9)) / 6`.

The statement asks whether every such POVM becomes projective-simulable at visibility `c`:
there are `L ≥ 1`, weights `p_l ≥ 0` with `∑ p_l = 1`, and matrices `P_{a,l}` with
`P_{a,l} = P_{a,l}† = P_{a,l}²`, `P_{a,l} P_{b,l} = 0` for `a ≠ b`, `∑_a P_{a,l} = I_3`, such that

`c E_a + (1 - c) Tr(E_a)/3 · I_3 = ∑_l p_l P_{a,l}`

for every outcome `a`.  Zero projectors are permitted and all projectors act on the original
three-dimensional space.  This is the universal lower bound in the conjectured optimality of the
Hesse SIC-POVM among all qutrit POVMs (Open Quantum Problems N22).
-/

namespace OMA.Physics.optimal_qutrit_projective_simulability

open Finset

/-- Hermitian positive semidefiniteness of a complex matrix: `M = M†` and
`⟨x| M |x⟩ ≥ 0` for every `x`. -/
def IsPSD {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) : Prop :=
  Matrix.conjTranspose M = M ∧
    ∀ x : ι → ℂ, 0 ≤ (dotProduct (star x) (M.mulVec x)).re

/-- A POVM with outcomes `Fin N`: every effect is positive semidefinite and the effects sum to
the identity. -/
def IsPOVM {N : ℕ} (E : Fin N → Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  (∀ a, IsPSD (E a)) ∧ ∑ a, E a = 1

/-- A projector: `P = P† = P²`. -/
def IsProjector (P : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  Matrix.conjTranspose P = P ∧ P * P = P

/-- The depolarized effect at visibility `v`: `v E + (1 - v) Tr(E)/3 · I_3`. -/
noncomputable def depolarize (v : ℝ) (E : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (v : ℂ) • E + (((1 - v : ℝ) : ℂ) * (Matrix.trace E / 3)) • (1 : Matrix (Fin 3) (Fin 3) ℂ)

/-- The POVM `E` is projective-simulable at visibility `v`: a convex mixture of projective
measurements reproduces its depolarized effects. -/
def IsProjectiveSimulable {N : ℕ} (v : ℝ) (E : Fin N → Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  ∃ (L : ℕ) (_hL : 1 ≤ L) (p : Fin L → ℝ) (P : Fin N → Fin L → Matrix (Fin 3) (Fin 3) ℂ),
    (∀ l, 0 ≤ p l) ∧ (∑ l, p l = 1) ∧
      (∀ a l, IsProjector (P a l)) ∧
      (∀ a b l, a ≠ b → P a l * P b l = 0) ∧
      (∀ l, ∑ a, P a l = 1) ∧
      (∀ a, depolarize v (E a) = ∑ l, (p l : ℂ) • P a l)

/-- The conjectured optimal visibility threshold `c = (1 + 4 cos(π/9)) / 6`. -/
noncomputable def c : ℝ := (1 + 4 * Real.cos (Real.pi / 9)) / 6

/-- The statement: every qutrit POVM is projective-simulable at visibility `c`. -/
def main : Prop :=
  ∀ (N : ℕ) (_hN : 1 ≤ N) (E : Fin N → Matrix (Fin 3) (Fin 3) ℂ),
    IsPOVM E → IsProjectiveSimulable c E

end OMA.Physics.optimal_qutrit_projective_simulability
