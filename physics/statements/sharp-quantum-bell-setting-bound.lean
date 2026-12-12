import Mathlib

/-!
# Sharp quantum Bell-setting bound

Let `X A B ≥ 2` be integers and set `K = A ^ X - X * (A - 1)`. Alice has settings
`x : Fin X` and outcomes `a : Fin A`. Bob has settings `y : Fin K` and outcomes
`b : Fin B`.

A behavior `p a b x y` is finite-dimensional quantum if there are positive
integers `dA dB`, a positive semidefinite trace-one matrix `ρ` on
`ℂ^dA ⊗ ℂ^dB`, and positive semidefinite matrices `M a x` and `N b y` on the
respective local spaces with `∑ a, M a x = 1` for each `x` and
`∑ b, N b y = 1` for each `y`, such that
`p x a y b = Tr[ρ (M x a ⊗ N y b)]`.

For a nonempty `S ⊆ [K]`, the restriction to Bob's settings in `S` is local if
there are weights `w f g ≥ 0` summing to one over all pairs of deterministic
response functions `f : [X] → [A]` and `g : [K] → [B]`, such that
`p x a y b = ∑ f, ∑ g, w f g * [f x = a] * [g y = b]` for every `x a b` and
`y ∈ S`.

Question: for every `X A B ≥ 2`, does there exist a finite-dimensional quantum
behavior that is nonlocal on `S = [K]` and local on `S = [K] \ {y₀}` for every
`y₀ ∈ [K]`?
-/

namespace OMA.Physics.sharp_quantum_bell_setting_bound

open Matrix

variable {dA dB : ℕ}

/-- A matrix over ℂ is positive semidefinite (Hermitian with nonnegative
quadratic form). -/
def IsPSD {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) : Prop :=
  M.conjTranspose = M ∧ ∀ x : ι → ℂ, 0 ≤ (dotProduct (star x) (M.mulVec x)).re

/-- The Kronecker product of two matrices. -/
def kron {dA dB : ℕ} (M : Matrix (Fin dA) (Fin dA) ℂ) (N : Matrix (Fin dB) (Fin dB) ℂ) :
    Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ :=
  fun i j => M i.1 j.1 * N i.2 j.2

/-- A behavior: the conditional probability `p x a y b`. -/
abbrev Behavior (X A K B : ℕ) : Type := Fin X → Fin A → Fin K → Fin B → ℝ

/-- `p` is a finite-dimensional quantum behavior with Alice's settings `X`,
Alice's outcomes `A`, Bob's settings `K` and Bob's outcomes `B`. -/
def IsQuantumBehavior {X A K B : ℕ} (p : Behavior X A K B) : Prop :=
  ∃ (dA dB : ℕ) (_ : 0 < dA) (_ : 0 < dB)
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (M : Fin X → Fin A → Matrix (Fin dA) (Fin dA) ℂ)
    (N : Fin K → Fin B → Matrix (Fin dB) (Fin dB) ℂ),
    IsPSD ρ ∧ Matrix.trace ρ = 1 ∧
      (∀ x a, IsPSD (M x a)) ∧ (∀ x, ∑ a, M x a = 1) ∧
      (∀ y b, IsPSD (N y b)) ∧ (∀ y, ∑ b, N y b = 1) ∧
      ∀ x a y b, p x a y b = (Matrix.trace (ρ * kron (M x a) (N y b))).re

/-- `p` restricted to Bob's settings in `S` is local with deterministic
responses. -/
def LocalOn {X A K B : ℕ} (p : Behavior X A K B) (S : Finset (Fin K)) : Prop :=
  ∃ w : (Fin X → Fin A) → (Fin K → Fin B) → ℝ,
    (∀ f g, 0 ≤ w f g) ∧
    (∑ f, ∑ g, w f g) = 1 ∧
    ∀ (x : Fin X) (a : Fin A) (y : Fin K) (b : Fin B), y ∈ S →
      p x a y b = ∑ f, ∑ g, if f x = a ∧ g y = b then w f g else 0

/-- For every `X A B ≥ 2` there is a quantum behavior that is nonlocal using
all `K = A ^ X - X * (A - 1)` of Bob's settings but becomes local as soon as
any one setting is omitted. -/
def main : Prop :=
  ∀ (X A B : ℕ), 2 ≤ X → 2 ≤ A → 2 ≤ B →
    ∃ p : Behavior X A (A ^ X - X * (A - 1)) B,
      IsQuantumBehavior p ∧ ¬ LocalOn p Finset.univ ∧
      ∀ y0 : Fin (A ^ X - X * (A - 1)), LocalOn p (Finset.univ.erase y0)

end OMA.Physics.sharp_quantum_bell_setting_bound
