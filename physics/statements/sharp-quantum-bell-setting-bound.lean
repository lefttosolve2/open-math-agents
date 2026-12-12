import Mathlib

/-!
Formal statement of the physics problem sharp-quantum-bell-setting-bound: Is the Bell locality setting
bound sharp for quantum correlations?
https://lefttosolve.com/physics/p/sharp-quantum-bell-setting-bound

Fix integers `X, A, B ≥ 2` and set `K = A^X - X(A-1)`: Alice has settings `x : Fin X` and outcomes
`a : Fin A`, Bob has settings `y : Fin K` and outcomes `b : Fin B`. A behaviour is a function
`p a b x y : ℝ` (`Behavior`).

* `PSD ρ` is Hermitian positive semidefiniteness (spelled out because Mathlib's
  `Matrix.PosSemidef` needs a `PartialOrder` on the scalars and `ℂ` has none).
* `kron M N` is the Kronecker product on `ℂ^{dA} ⊗ ℂ^{dB}`, indexed by `Fin dA × Fin dB`.
* `Quantum p` : there are `dA, dB > 0`, a density matrix `ρ` on `ℂ^{dA} ⊗ ℂ^{dB}` and POVMs
  `M a x` (on Alice's space, `∑ a, M a x = 1` for each `x`) and `N b y` (on Bob's,
  `∑ b, N b y = 1` for each `y`), all Hermitian positive semidefinite, with
  `p a b x y = Re Tr (ρ * (M a x ⊗ N b y))` (the trace is real for such data; the real part is taken
  so the equation is between real numbers, as the problem writes it).
* `LocalOn p S` for a nonempty `S : Finset (Fin K)` : there are weights `w f g ≥ 0`, summing to one
  over all pairs of deterministic response functions `f : Fin X → Fin A` and `g : S → Fin B`, whose
  mixture reproduces `p a b x y` for every `x, a, b` and every `y ∈ S`.
* `main` asks the question: for every `X, A, B ≥ 2` there is a quantum behaviour that is nonlocal on
  all of Bob's `K` settings and local on `[K] \ {y₀}` for every single omitted setting `y₀`, the
  weights being allowed to depend on `y₀`. A proof of `main` is the affirmative answer; a proof of
  `¬ main` is the negative answer (some `X, A, B` where no such behaviour exists).
-/

noncomputable section

namespace OMA.Physics.sharp_quantum_bell_setting_bound

open Matrix

/-- Hermitian and positive semidefinite complex matrices. -/
def PSD {n : Type*} [Fintype n] (M : Matrix n n ℂ) : Prop :=
  M.IsHermitian ∧ ∀ x : n → ℂ, 0 ≤ Complex.re (star x ⬝ᵥ (M *ᵥ x))

/-- The Kronecker product of two complex matrices. -/
def kron {m n : Type*} (A : Matrix m m ℂ) (B : Matrix n n ℂ) : Matrix (m × n) (m × n) ℂ :=
  fun i j => A i.1 j.1 * B i.2 j.2

/-- A behaviour `p a b x y`: the probability of outcomes `a`, `b` given settings `x`, `y`, in the
problem's argument order `(a, b, x, y)`. -/
abbrev Behavior (X A K B : ℕ) : Type := Fin A → Fin B → Fin X → Fin K → ℝ

/-- Finite-dimensional quantum realisation of a behaviour. -/
def Quantum {X A K B : ℕ} (p : Behavior X A K B) : Prop :=
  ∃ dA dB : ℕ, 0 < dA ∧ 0 < dB ∧
    ∃ ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ,
      PSD ρ ∧ ρ.trace = 1 ∧
      ∃ M : Fin A → Fin X → Matrix (Fin dA) (Fin dA) ℂ,
        ∃ N : Fin B → Fin K → Matrix (Fin dB) (Fin dB) ℂ,
          (∀ a x, PSD (M a x)) ∧ (∀ b y, PSD (N b y)) ∧
          (∀ x, ∑ a, M a x = 1) ∧ (∀ y, ∑ b, N b y = 1) ∧
          ∀ (a : Fin A) (b : Fin B) (x : Fin X) (y : Fin K),
            p a b x y = Complex.re ((ρ * kron (M a x) (N b y)).trace)

/-- `p` restricted to Bob's settings in `S` is local: a convex mixture of deterministic behaviours
reproduces it there. -/
def LocalOn {X A K B : ℕ} (p : Behavior X A K B) (S : Finset (Fin K)) : Prop :=
  S.Nonempty ∧
    ∃ w : (Fin X → Fin A) → (S → Fin B) → ℝ,
      (∀ f g, 0 ≤ w f g) ∧ (∑ f, ∑ g, w f g = 1) ∧
      ∀ (a : Fin A) (b : Fin B) (x : Fin X) (y : S),
        p a b x y.1 =
          ∑ f, ∑ g, w f g * (if f x = a then 1 else 0) * (if g y = b then 1 else 0)

/-- For every `X, A, B ≥ 2` with `K = A^X - X(A-1)`: a finite-dimensional quantum behaviour that is
nonlocal on all of `[K]` and local on `[K] \ {y₀}` for every single omitted setting `y₀`. -/
theorem main :
    ∀ X A B : ℕ, 2 ≤ X → 2 ≤ A → 2 ≤ B →
      ∃ p : Behavior X A (A ^ X - X * (A - 1)) B,
        Quantum p ∧ ¬ LocalOn p Finset.univ ∧
          ∀ y0 : Fin (A ^ X - X * (A - 1)), LocalOn p (Finset.univ.erase y0) := by
  sorry

end OMA.Physics.sharp_quantum_bell_setting_bound
