import Mathlib

/-!
# Are absolutely PPT two-qutrit states absolutely separable?

Source: https://lefttosolve.com/physics/p/two-qutrit-absolutely-ppt-absolutely-separable
Credit: @theopavlove

The Hilbert space is `ℂ^3 ⊗ ℂ^3`, realised as matrices indexed by `Idx = Fin 3 × Fin 3`
(Alice's qutrit, Bob's qutrit).  A density matrix `ρ` is Hermitian (`ρᴴ = ρ`), positive
semidefinite (`⟨x, ρ x⟩ ≥ 0` for all `x`) and has trace `1`.

`ptranspose` is the partial transpose on Bob's factor,
`(ρ^Γ)_{(a,b),(c,d)} = ρ_{(a,d),(c,b)}`; a state is *PPT* when `ρ^Γ` is positive semidefinite.
(Positivity of the partial transpose on either factor is the same condition: transposing the other
factor gives the transpose of `ρ^Γ`, which is positive semidefinite exactly when `ρ^Γ` is, since
`ρ^Γ` is Hermitian whenever `ρ` is.)

A state is *separable* when it is a convex combination of pure product states `|a⟩⟨a| ⊗ |b⟩⟨b|`
with `|a⟩`, `|b⟩` unit vectors.  Both notions are tested after an arbitrary unitary on
`ℂ^9 = ℂ^3 ⊗ ℂ^3`:

* *absolutely PPT*: `U ρ Uᴴ` is PPT for every unitary `U`;
* *absolutely separable*: `U ρ Uᴴ` is separable for every unitary `U`.

Every absolutely separable state is absolutely PPT (separability implies PPT, and the property is
unitary invariant).  Hildebrand (2007) classified absolute PPT for `3 ⊗ 3` by two explicit
`3 × 3` matrix inequalities in the eigenvalues of `ρ`; that characterisation is a theorem and is
not formalised here, so that the statement below is exactly the question asked: is the converse
implication true as well?  This is open for two qutrits, though it holds for qubit-qudit systems
(Johnston 2013, arXiv:1309.2006).

The statement asserts the universal implication, i.e. the conjecture that no absolutely PPT
two-qutrit state is entangled in any global basis.  Its refutation would be a density matrix
satisfying every hypothesis but not the conclusion (equivalently, a spectrum satisfying
Hildebrand's two conditions together with a unitary whose conjugate is entangled).
-/

noncomputable section

open Matrix

namespace OMA.S_two_qutrit_absolutely_ppt_absolutely_separable

/-- The nine-dimensional index set of `ℂ^3 ⊗ ℂ^3`: the first `Fin 3` is Alice's qutrit, the
second Bob's. -/
abbrev Idx : Type := Fin 3 × Fin 3

/-- Positive semidefinite: `⟨x, M x⟩ = star x ⬝ᵥ (M x)` has nonnegative real part for every `x`. -/
def PosSemi (M : Matrix Idx Idx ℂ) : Prop :=
  ∀ x : Idx → ℂ, 0 ≤ (star x ⬝ᵥ (M.mulVec x)).re

/-- Partial transpose on Bob's factor: `(M^Γ)_{(a,b),(c,d)} = M_{(a,d),(c,b)}`. -/
def ptranspose (M : Matrix Idx Idx ℂ) : Matrix Idx Idx ℂ :=
  fun x y => M (x.1, y.2) (y.1, x.2)

/-- The rank-one matrix `|a⟩⟨a|`, `(a a^†)_{ij} = a_i conj(a_j)`, of a not necessarily
normalised vector `a`. -/
def rankOne (a : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => a i * star (a j)

/-- A unit vector of `ℂ^3`: `∑ i, |a_i|^2 = 1`. -/
def IsUnitVec (a : Fin 3 → ℂ) : Prop :=
  ∑ i, Complex.normSq (a i) = 1

/-- The pure product state `|a⟩⟨a| ⊗ |b⟩⟨b|` on `ℂ^3 ⊗ ℂ^3`. -/
def pureProduct (a b : Fin 3 → ℂ) : Matrix Idx Idx ℂ :=
  kronecker (rankOne a) (rankOne b)

/-- Separable: a convex combination of pure product states. -/
def Separable (ρ : Matrix Idx Idx ℂ) : Prop :=
  ∃ (n : ℕ) (p : Fin n → ℝ) (a b : Fin n → Fin 3 → ℂ),
    (∀ i, 0 ≤ p i) ∧
    (∑ i, p i) = 1 ∧
    (∀ i, IsUnitVec (a i)) ∧
    (∀ i, IsUnitVec (b i)) ∧
    ρ = ∑ i, (p i : ℂ) • pureProduct (a i) (b i)

/-- Is every absolutely PPT state on `ℂ^3 ⊗ ℂ^3` absolutely separable? -/
theorem main :
    ∀ ρ : Matrix Idx Idx ℂ,
      ρ.IsHermitian → PosSemi ρ → ρ.trace = 1 →
      (∀ U : unitary (Matrix Idx Idx ℂ), PosSemi (ptranspose (U.val * ρ * (U.val)ᴴ))) →
      ∀ U : unitary (Matrix Idx Idx ℂ), Separable (U.val * ρ * (U.val)ᴴ) := by
  sorry

end OMA.S_two_qutrit_absolutely_ppt_absolutely_separable
