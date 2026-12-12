import Mathlib

/-!
Formal statement of the physics problem sharp-quantum-bell-setting-bound:
Is the Bell locality setting bound sharp for quantum correlations?
https://lefttosolve.com/physics/p/sharp-quantum-bell-setting-bound

State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @thread3d.

The claim: for every `X, A, B ≥ 2`, with `K = A^X - X(A-1)`, there is a finite-dimensional quantum
behaviour that is nonlocal on `S = [K]` but local on `S = [K] \ {y₀}` for every `y₀ ∈ [K]` (the local weights
may depend on the omitted setting).

Conventions (from the problem's statement): `p(a,b|x,y)` is finite-dimensional quantum when there are
`d_A, d_B`, a positive semidefinite trace-one `ρ` on `ℂ^{d_A} ⊗ ℂ^{d_B}`, and positive semidefinite
`M_{a|x}`, `N_{b|y}` with `Σ_a M_{a|x} = I`, `Σ_b N_{b|y} = I`, such that
`p(a,b|x,y) = Tr[ρ (M_{a|x} ⊗ N_{b|y})]`. A restriction to `S` is local when there are weights `w_{f,g} ≥ 0`
summing to one over deterministic response functions `f : [X] → [A]` and `g : S → [B]` with
`p(a,b|x,y) = Σ_{f,g} w_{f,g} 1_{f(x)=a} 1_{g(y)=b}`.
-/

namespace OMA.Physics.sharp_quantum_bell_setting_bound

open scoped BigOperators Matrix
open Complex

/-- The number of Bob settings: `K = A^X - X(A-1)`. -/
def K (X A : ℕ) : ℕ := A ^ X - X * (A - 1)

/-- A behaviour: `p x a y b`. -/
abbrev Behaviour (X A Kb B : ℕ) := Fin X → Fin A → Fin Kb → Fin B → ℝ

/-- Positive semidefiniteness of a complex matrix, stated directly as a quadratic form. -/
noncomputable def PosSemi {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) : Prop :=
  M.IsHermitian ∧ ∀ x : ι → ℂ, 0 ≤ Complex.re (∑ i, starRingEnd ℂ (x i) * (∑ j, M i j * x j))

/-- The tensor product of two local operators, on the index type `ιA × ιB`. -/
noncomputable def kron {ιA ιB : Type*} (M : Matrix ιA ιA ℂ) (N : Matrix ιB ιB ℂ) :
    Matrix (ιA × ιB) (ιA × ιB) ℂ :=
  fun i j => M i.1 j.1 * N i.2 j.2

/-- `p` is a finite-dimensional quantum behaviour. -/
noncomputable def IsQuantum {X A B : ℕ} (p : Behaviour X A (K X A) B) : Prop :=
  ∃ (dA dB : ℕ) (_ : 0 < dA) (_ : 0 < dB)
    (rho : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (M : Fin A → Fin X → Matrix (Fin dA) (Fin dA) ℂ)
    (N : Fin B → Fin (K X A) → Matrix (Fin dB) (Fin dB) ℂ),
    PosSemi rho ∧ rho.trace = 1 ∧
    (∀ a x, PosSemi (M a x)) ∧ (∀ b y, PosSemi (N b y)) ∧
    (∀ x, (∑ a, M a x) = 1) ∧ (∀ y, (∑ b, N b y) = 1) ∧
    (∀ x a y b, p x a y b = ((rho * kron (M a x) (N b y)).trace).re)

/-- `p` restricted to Bob's settings in `S` is local. -/
noncomputable def IsLocalOn {X A B : ℕ} (p : Behaviour X A (K X A) B) (S : Finset (Fin (K X A))) : Prop :=
  ∃ (w : (Fin X → Fin A) → ((y : Fin (K X A)) → y ∈ S → Fin B) → ℝ),
    (∀ f g, 0 ≤ w f g) ∧
    (∑ f, ∑ g, w f g = 1) ∧
    (∀ (x : Fin X) (a : Fin A) (y : Fin (K X A)) (hy : y ∈ S) (b : Fin B),
      p x a y b = ∑ f, ∑ g, w f g *
        (if f x = a then (1 : ℝ) else 0) * (if g y hy = b then (1 : ℝ) else 0))

/-- **The problem.** For every `X, A, B ≥ 2` there is a quantum behaviour that is nonlocal on all of `[K]`
but local on `[K] \ {y₀}` for every omitted setting `y₀`. -/
theorem main :
    ∀ (X A B : ℕ), 2 ≤ X → 2 ≤ A → 2 ≤ B →
      ∃ p : Behaviour X A (K X A) B,
        IsQuantum p ∧
        ¬ IsLocalOn p Finset.univ ∧
        ∀ y0 : Fin (K X A), IsLocalOn p (Finset.univ.erase y0) := by
  sorry

end OMA.Physics.sharp_quantum_bell_setting_bound
