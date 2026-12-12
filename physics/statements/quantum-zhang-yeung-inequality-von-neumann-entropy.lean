import Mathlib

/-!
Formal statement of the physics problem quantum-zhang-yeung-inequality-von-neumann-entropy: Does the Zhang-Yeung inequality hold for the von Neumann entropy?
https://lefttosolve.com/physics/p/quantum-zhang-yeung-inequality-von-neumann-entropy
State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @itsreiji.

Modelling choices:
* Four finite-dimensional subsystems `A B C D` (arbitrary types with `Fintype` and
  `DecidableEq`); the joint Hilbert space is indexed by `A × B × C × D`.
* A density matrix `ρ` is a matrix on that space that is positive semidefinite and has
  trace one (`IsDensity`).
* `S X` is the von Neumann entropy of the marginal on the subsystem `X`: the marginal is
  the partial trace over the other factors (`partialTrace`), and its entropy is
  `-∑ eigenvalues λ log λ` over the eigenvalues of the (Hermitian, positive semidefinite)
  marginal, written with `Real.negMulLog` (`Real.negMulLog x = -x * log x`) to avoid the
  `0 * log 0` convention issue: `entropy M = ∑ i, Real.negMulLog (eigenvalues M i)`.
* `I X Y = S X + S Y - S (XY)` and `I X Y | Z = S (XZ) + S (YZ) - S (XYZ) - S Z` are the
  mutual information and the conditional mutual information of the marginals.
* The question: `2 I C D ≤ I A B + I A CD + 3 I C D | A + I C D | B` for every density matrix.
-/

namespace OMA.Physics.quantum_zhang_yeung_inequality_von_neumann_entropy

open scoped BigOperators ComplexOrder
open Matrix

/-- A density matrix: positive semidefinite, trace one. -/
def IsDensity {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The partial trace of a matrix on `A × B` over `B`, a matrix on `A`. -/
noncomputable def partialTrace {A B : Type*} [Fintype A] [Fintype B]
    (M : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  fun a a' => ∑ b, M (a, b) (a', b)

theorem IsDensity.hermitian {n : Type*} [Fintype n] {ρ : Matrix n n ℂ} (h : IsDensity ρ) :
    ρ.IsHermitian := h.1.isHermitian

/-- The von Neumann entropy of a Hermitian matrix: `-∑_i λ_i log λ_i` over its eigenvalues. -/
noncomputable def vnEntropy {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (h : M.IsHermitian) : ℝ :=
  ∑ i, Real.negMulLog (h.eigenvalues i)

/-- The marginal of `ρ` on the outcomes of `sel`: `Tᴴ * ρ * T` with `T p x = [sel p = x]`
(the partial trace over the complement of the selected coordinates). -/
noncomputable def marginal {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (ρ : Matrix (A × B × C × D) (A × B × C × D) ℂ)
    (γ : Type*) [Fintype γ] [DecidableEq γ]
    (sel : A × B × C × D → γ) : Matrix γ γ ℂ :=
  let T : Matrix (A × B × C × D) γ ℂ := fun p x => if sel p = x then (1 : ℂ) else 0
  Tᴴ * ρ * T

theorem marginal.isHermitian {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] (ρ : Matrix (A × B × C × D) (A × B × C × D) ℂ) (hρ : ρ.IsHermitian)
    (γ : Type*) [Fintype γ] [DecidableEq γ] (sel : A × B × C × D → γ) :
    (marginal ρ γ sel).IsHermitian :=
  isHermitian_conjTranspose_mul_mul _ hρ

/-- The entropy `S X` of the marginal of `ρ` on the subsystem `X` (given by a function
`sel : (A × B × C × D) → γ` selecting the coordinates of `γ`). -/
noncomputable def S {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (ρ : Matrix (A × B × C × D) (A × B × C × D) ℂ) (hρ : ρ.IsHermitian)
    (γ : Type*) [Fintype γ] [DecidableEq γ]
    (sel : A × B × C × D → γ) : ℝ :=
  vnEntropy (marginal ρ γ sel) (marginal.isHermitian ρ hρ γ sel)

/-- Mutual information `I(X:Y) = S X + S Y - S XY`. -/
noncomputable def I {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (ρ : Matrix (A × B × C × D) (A × B × C × D) ℂ) (hρ : ρ.IsHermitian)
    (X Y : Type*) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (sX : A × B × C × D → X) (sY : A × B × C × D → Y) : ℝ :=
  S ρ hρ X sX + S ρ hρ Y sY - S ρ hρ (X × Y) (fun p => (sX p, sY p))

/-- Conditional mutual information `I(X:Y|Z) = S XZ + S YZ - S XYZ - S Z`. -/
noncomputable def Icond {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (ρ : Matrix (A × B × C × D) (A × B × C × D) ℂ) (hρ : ρ.IsHermitian)
    (X Y Z : Type*) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z]
    (sX : A × B × C × D → X) (sY : A × B × C × D → Y) (sZ : A × B × C × D → Z) : ℝ :=
  S ρ hρ (X × Z) (fun p => (sX p, sZ p)) + S ρ hρ (Y × Z) (fun p => (sY p, sZ p)) -
    S ρ hρ (X × Y × Z) (fun p => (sX p, sY p, sZ p)) - S ρ hρ Z sZ

/-- The quantum Zhang-Yeung inequality:
`2 I(C:D) ≤ I(A:B) + I(A:CD) + 3 I(C:D|A) + I(C:D|B)`. -/
theorem main (A B C D : Type) [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (ρ : Matrix (A × B × C × D) (A × B × C × D) ℂ) (h : IsDensity ρ) :
    2 * I ρ (IsDensity.hermitian h) C D (fun p => p.2.2.1) (fun p => p.2.2.2) ≤
      I ρ (IsDensity.hermitian h) A B (fun p => p.1) (fun p => p.2.1) +
      I ρ (IsDensity.hermitian h) A (C × D) (fun p => p.1) (fun p => (p.2.2.1, p.2.2.2)) +
      3 * Icond ρ (IsDensity.hermitian h) C D A (fun p => p.2.2.1) (fun p => p.2.2.2) (fun p => p.1) +
      Icond ρ (IsDensity.hermitian h) C D B (fun p => p.2.2.1) (fun p => p.2.2.2) (fun p => p.2.1) := by
  sorry

end OMA.Physics.quantum_zhang_yeung_inequality_von_neumann_entropy
