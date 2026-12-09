import Mathlib

/-!
# Physics problem `three-qubit-magic-purity-threshold`

Sharp purity threshold for three-qubit stabilizer states.

https://lefttosolve.com/physics/p/three-qubit-magic-purity-threshold

Source: Z. Liu, T. Haug, S. Ye, S. Liu, I. Roth, arXiv:2512.16777 (Conjecture 1, `n = 3`).

## The objects

The Hilbert space is `(C^2)^{⊗3} = C^8`, indexed here by `Idx = Fin 2 × Fin 2 × Fin 2` (the three
qubits, one `Fin 2` factor each).

* The one-qubit Pauli matrices are `1`, `X`, `Y`, `Z`; a three-qubit Pauli operator is a tensor
  product `kron3 a b c` of three of them. All of them are hermitian.
* `P` is a rank-one projector onto a pure three-qubit stabilizer state when `P` is a hermitian
  projector of trace `1` and there are three three-qubit Pauli operators `P1`, `P2`, `P3` that
  commute, are independent (only the trivial product `P1^e1 * P2^e2 * P3^e3` is the identity),
  generate no product equal to `-1` (so the generated Pauli subgroup does not contain `-I`), and
  stabilize `P`: `Pi * P = P` for `i = 1, 2, 3`, i.e. the range of `P` is the common `+1`
  eigenspace. Independence and the absence of `-I` make that common `+1` eigenspace
  one-dimensional, so `P` is exactly the rank-one projector onto the unique simultaneous `+1`
  eigenstate, as in the problem.

`STAB_3` is the convex hull of this set `S_3`: a density matrix `rho` lies in `STAB_3` when it is a
finite convex combination `rho = sum i, p i * S i` of such projectors `S i` with weights
`p i >= 0` summing to `1`. Finitely many terms are all that a convex combination ever needs, so no
finiteness of `S_3` has to be formalised here.

## The statement

The problem asks to prove or disprove: every density matrix on `C^8` with
`Tr (rho^2) <= 2/15` lies in `STAB_3` (equivalently, the Hilbert-Schmidt inradius of `STAB_3`
around `I_8 / 8` is `1 / sqrt 120`; the matching upper bound is Theorem 5 of the paper). The
theorem `main` below states the purity formulation, with `Tr (rho^2)` read as the real number
`((rho * rho).trace).re`, the trace of the hermitian matrix `rho * rho`.

The statement is the conjectured lower bound `Tr (rho^2) <= 2/15 => rho in STAB_3` only; a
disproof would be its negation, an explicit density matrix of purity at most `2/15` outside the
stabilizer polytope.
-/

noncomputable section

open Matrix

namespace OMA.Physics.three_qubit_magic_purity_threshold

/-- The one-qubit space `C^2`. -/
abbrev Q : Type := Fin 2

/-- The three-qubit space `C^2 ⊗ C^2 ⊗ C^2`, one `Fin 2` factor per qubit. -/
abbrev Idx : Type := Fin 2 × Fin 2 × Fin 2

/-- The Pauli `X`. -/
def pauliX : Matrix Q Q ℂ := !![0, 1; 1, 0]

/-- The Pauli `Y`. -/
def pauliY : Matrix Q Q ℂ := !![0, -Complex.I; Complex.I, 0]

/-- The Pauli `Z`. -/
def pauliZ : Matrix Q Q ℂ := !![1, 0; 0, -1]

/-- The one-qubit Pauli matrices `1, X, Y, Z`. -/
def IsPauli (A : Matrix Q Q ℂ) : Prop :=
  A = 1 ∨ A = pauliX ∨ A = pauliY ∨ A = pauliZ

/-- The tensor product of three one-qubit matrices, on `C^2 ⊗ C^2 ⊗ C^2`. -/
def kron3 (a b c : Matrix Q Q ℂ) : Matrix Idx Idx ℂ :=
  fun i j => a i.1 j.1 * b i.2.1 j.2.1 * c i.2.2 j.2.2

/-- A three-qubit Pauli operator: a tensor product of three one-qubit Pauli matrices. -/
def IsPauliOp (M : Matrix Idx Idx ℂ) : Prop :=
  ∃ a b c : Matrix Q Q ℂ, IsPauli a ∧ IsPauli b ∧ IsPauli c ∧ M = kron3 a b c

/-- `P` is the rank-one projector onto a pure three-qubit stabilizer state. -/
def IsStabProj (P : Matrix Idx Idx ℂ) : Prop :=
  P.IsHermitian ∧ P * P = P ∧ P.trace = 1 ∧
  ∃ P1 P2 P3 : Matrix Idx Idx ℂ,
    IsPauliOp P1 ∧ IsPauliOp P2 ∧ IsPauliOp P3 ∧
    P1 * P2 = P2 * P1 ∧ P1 * P3 = P3 * P1 ∧ P2 * P3 = P3 * P2 ∧
    (∀ e1 e2 e3 : Fin 2,
      P1 ^ (e1 : ℕ) * P2 ^ (e2 : ℕ) * P3 ^ (e3 : ℕ) = 1 → e1 = 0 ∧ e2 = 0 ∧ e3 = 0) ∧
    (∀ e1 e2 e3 : Fin 2, P1 ^ (e1 : ℕ) * P2 ^ (e2 : ℕ) * P3 ^ (e3 : ℕ) ≠ -(1 : Matrix Idx Idx ℂ)) ∧
    P1 * P = P ∧ P2 * P = P ∧ P3 * P = P

/-- Every three-qubit density matrix of purity at most `2/15` lies in the stabilizer polytope
`STAB_3`, i.e. is a finite convex combination of rank-one projectors onto pure stabilizer
states. -/
theorem main :
    ∀ rho : Matrix Idx Idx ℂ,
      rho.IsHermitian →
      (∀ x : Idx → ℂ, 0 ≤ (dotProduct (star x) (rho.mulVec x)).re) →
      rho.trace = 1 →
      ((rho * rho).trace).re ≤ (2 : ℝ) / 15 →
      ∃ (n : ℕ) (_ : 0 < n) (S : Fin n → Matrix Idx Idx ℂ) (p : Fin n → ℝ),
        (∀ i, IsStabProj (S i)) ∧ (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
        rho = ∑ i, ((p i : ℂ)) • S i := by
  sorry

end OMA.Physics.three_qubit_magic_purity_threshold
