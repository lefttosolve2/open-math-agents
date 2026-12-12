import Mathlib

/-!
Formal statement of the physics problem sharp-quantum-bell-setting-bound: Is the Bell locality setting bound sharp for quantum correlations?
https://lefttosolve.com/physics/p/sharp-quantum-bell-setting-bound
State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @itsreiji.

Modelling choices, one per source convention:

* `X A B : ℕ` with `2 ≤ X`, `2 ≤ A`, `2 ≤ B`; settings and outcomes are `Fin X`, `Fin A`, `Fin B`
  (the source's `[n] = {1, …, n}` is relabelled to `Fin n`, which changes nothing).
* Bob has `K = A ^ X - X * (A - 1)` settings: `Fin K`.
* A behavior is `p : Fin X → Fin A → Fin K → Fin B → ℝ`.
* Quantum realizability uses finite complex matrices: a density matrix `ρ` on
  `Fin dA × Fin dB`, POVMs `M` on `Fin dA` and `N` on `Fin dB`, and
  `p a b x y = (ρ * (M x a ⊗ₖ N y b)).trace.re` (the source's `Tr[ρ(M ⊗ N)]` is real for
  Hermitian `ρ, M, N`; `.re` makes that explicit).
* Locality on a nonempty `S : Finset (Fin K)`: there are weights `w` on pairs of deterministic
  functions `f : Fin X → Fin A`, `g : Fin K → Fin B`, nonnegative, summing to one, that only
  depend on `g` through `g` restricted to `S` (`∀ y ∈ S` is the only place `g` is evaluated,
  and `g` is arbitrary off `S`: the source's `g : S → [B]` is a function on `S`, modelled by
  evaluating a function on all of `Fin K` at the points of `S`), with
  `p a b x y = ∑ f g, w f g * [f x = a] * [g y = b]` for all `y ∈ S`.
* The question: for every `X A B ≥ 2`, does there exist a behavior that is quantum, nonlocal on
  `S = univ`, and local on `univ \ {y₀}` for every `y₀`?
-/

namespace OMA.Physics.sharp_quantum_bell_setting_bound

open scoped BigOperators ComplexOrder
open Matrix

/-- The number of Bob settings: `K = A ^ X - X * (A - 1)`. -/
def K (X A : ℕ) : ℕ := A ^ X - X * (A - 1)

/-- A density matrix: positive semidefinite, trace one. -/
def IsDensity {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A POVM indexed by a setting set `I` and an outcome set `O`. -/
def IsPOVM {I O : Type*} [Fintype I] [Fintype O] {d : ℕ}
    (M : I → O → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ i o, (M i o).PosSemidef) ∧ ∀ i, ∑ o, M i o = 1

/-- The Kronecker product of two matrices. -/
def kron {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin p) (Fin q) ℂ) :
    Matrix (Fin m × Fin p) (Fin n × Fin q) ℂ :=
  fun i j => A i.1 j.1 * B i.2 j.2

/-- A behavior is finite-dimensional quantum. -/
def IsQuantum (X A B : ℕ) (p : Fin X → Fin A → Fin (K X A) → Fin B → ℝ) : Prop :=
  ∃ (dA dB : ℕ) (_ : 0 < dA) (_ : 0 < dB)
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ),
    IsDensity ρ ∧
    ∃ (M : Fin X → Fin A → Matrix (Fin dA) (Fin dA) ℂ)
      (N : Fin (K X A) → Fin B → Matrix (Fin dB) (Fin dB) ℂ),
      IsPOVM M ∧ IsPOVM N ∧
      ∀ x a y b, p x a y b = (ρ * (kron (M x a) (N y b))).trace.re

/-- The restriction to Bob's settings in `S` is local. -/
def IsLocal (X A B : ℕ) (p : Fin X → Fin A → Fin (K X A) → Fin B → ℝ)
    (S : Finset (Fin (K X A))) : Prop :=
  S.Nonempty ∧
  ∃ w : (Fin X → Fin A) → (Fin (K X A) → Fin B) → ℝ,
    (∀ f g, 0 ≤ w f g) ∧
    (∑ f, ∑ g, w f g) = 1 ∧
    ∀ x a b (y : Fin (K X A)), y ∈ S →
      p x a y b = ∑ f, ∑ g, w f g * (if f x = a then 1 else 0) * (if g y = b then 1 else 0)

/-- The question of the problem: for every `X A B ≥ 2` there is a quantum behavior that is
nonlocal on all Bob settings and local on every proper subset obtained by deleting one setting. -/
theorem main : ∀ X A B : ℕ, 2 ≤ X → 2 ≤ A → 2 ≤ B →
    ∃ p : Fin X → Fin A → Fin (K X A) → Fin B → ℝ,
      IsQuantum X A B p ∧ ¬ IsLocal X A B p Finset.univ ∧
      ∀ y₀ : Fin (K X A), IsLocal X A B p (Finset.univ \ {y₀}) := by
  sorry

end OMA.Physics.sharp_quantum_bell_setting_bound
