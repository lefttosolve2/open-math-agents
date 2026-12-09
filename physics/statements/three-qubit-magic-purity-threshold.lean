import Mathlib

/-!
Formal statement of the physics problem three-qubit-magic-purity-threshold:
Sharp Purity Threshold for Three-Qubit Stabilizer States
https://lefttosolve.com/physics/p/three-qubit-magic-purity-threshold

State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @thread3d.

The question (Conjecture 1 of Liu, Haug, Ye, Liu and Roth, arXiv:2512.16777, three-qubit case):
does every density matrix `rho` on `(ℂ²)^{⊗3}` with `Tr(rho^2) ≤ 2/15` belong to the stabilizer polytope
`STAB_3 = conv(S_3)`, where `S_3` is the finite set of rank-one projectors onto pure three-qubit
stabilizer states? Explicitly: are there nonnegative reals `p_S` summing to one with `rho = Σ p_S S`?

Conventions (from the problem's statement):
* `H = (ℂ²)^{⊗3} ≅ ℂ^8`, computational product basis indexed by `i ∈ {0,1}^3`.
* A pure stabilizer state is the unique simultaneous `+1` eigenstate of three independent commuting
  Hermitian Pauli operators whose generated group does not contain `-I`.
* `STAB_3 = conv(S_3)`.
-/

namespace OMA.Physics.three_qubit_magic_purity_threshold

open scoped BigOperators Matrix
open Complex

/-- The computational product basis of `(ℂ²)^{⊗3}`. -/
abbrev Basis3 := Fin 3 → Bool

/-- Operators on `H = (ℂ²)^{⊗3}`. -/
abbrev Op := Matrix Basis3 Basis3 ℂ

/-- The four single-qubit Pauli symbols. -/
inductive Pauli where
  | I
  | X
  | Y
  | Z
  deriving DecidableEq

/-- The single-qubit Pauli matrix, with `X|b⟩ = |1-b⟩`, `Y|b⟩ = i(-1)^b|1-b⟩`, `Z|b⟩ = (-1)^b|b⟩`. -/
noncomputable def pauli1 : Pauli → Matrix Bool Bool ℂ
  | .I => fun i j => if i = j then 1 else 0
  | .X => fun i j => if i = !j then 1 else 0
  | .Y => fun i j => if i = !j then (if i then -I else I) else 0
  | .Z => fun i j => if i = j then (if i then -1 else 1) else 0

/-- A Pauli string on three qubits. -/
abbrev PauliString := Fin 3 → Pauli

/-- Positive semidefiniteness, stated directly (avoids the version-dependent `Matrix.PosSemidef`). -/
noncomputable def PosSemi (M : Op) : Prop :=
  M.IsHermitian ∧ ∀ x : Basis3 → ℂ, 0 ≤ Complex.re (∑ i, starRingEnd ℂ (x i) * (∑ j, M i j * x j))

/-- `rho` is a density matrix: Hermitian, positive semidefinite, trace one. -/
def IsDensityMatrix (rho : Op) : Prop :=
  PosSemi rho ∧ rho.trace = 1

/-- The rank-one projector `|ψ⟩⟨ψ|`. -/
noncomputable def proj (ψ : Basis3 → ℂ) : Op := fun i j => ψ i * starRingEnd ℂ (ψ j)

/-- `ψ` is a normalised state. -/
noncomputable def IsUnit (ψ : Basis3 → ℂ) : Prop := ∑ i, ‖ψ i‖ ^ 2 = 1

/-- The matrix of a Pauli string, as the tensor product of its three single-qubit factors. -/
noncomputable def PauliString.matrix (P : PauliString) : Op :=
  fun i j => pauli1 (P 0) (i 0) (j 0) * pauli1 (P 1) (i 1) (j 1) * pauli1 (P 2) (i 2) (j 2)

/-- `ψ` is a pure three-qubit stabilizer state: the unique simultaneous `+1` eigenstate of three
independent commuting Hermitian Pauli operators whose generated group does not contain `-I`.

Independence is stated explicitly over the triple `(P0, P1, P2)`: every nonempty product of a subfamily
(the seven products obtained by including or omitting each generator) is neither the identity nor `-I`.
That is exactly the condition that the three generate a group of order eight not containing `-I`. -/
noncomputable def IsStabilizerState (ψ : Basis3 → ℂ) : Prop :=
  IsUnit ψ ∧
  ∃ P0 P1 P2 : PauliString,
    P0 ≠ P1 ∧ P1 ≠ P2 ∧ P0 ≠ P2 ∧
    (∀ (i j : Fin 3), PauliString.matrix (if i = 0 then P0 else if i = 1 then P1 else P2) *
                        PauliString.matrix (if j = 0 then P0 else if j = 1 then P1 else P2)
                      = PauliString.matrix (if j = 0 then P0 else if j = 1 then P1 else P2) *
                        PauliString.matrix (if i = 0 then P0 else if i = 1 then P1 else P2)) ∧
    (∀ i : Fin 3,
        (PauliString.matrix (if i = 0 then P0 else if i = 1 then P1 else P2)).IsHermitian ∧
        (PauliString.matrix (if i = 0 then P0 else if i = 1 then P1 else P2)).mulVec ψ = ψ) ∧
    (∀ b0 b1 b2 : Bool, ¬ (b0 = false ∧ b1 = false ∧ b2 = false) →
      let M : Op := (if b0 then PauliString.matrix P0 else 1) *
                    (if b1 then PauliString.matrix P1 else 1) *
                    (if b2 then PauliString.matrix P2 else 1)
      M ≠ 1 ∧ M ≠ -1)

/-- Membership in the stabilizer polytope: a finite convex combination of pure stabilizer projectors. -/
noncomputable def InStabPolytope (rho : Op) : Prop :=
  ∃ (n : ℕ) (_ : 0 < n) (w : Fin n → ℝ) (ψ : Fin n → Basis3 → ℂ),
    (∀ k, 0 ≤ w k) ∧
    (∑ k, w k = 1) ∧
    (∀ k, IsStabilizerState (ψ k)) ∧
    rho = ∑ k, (w k : ℂ) • proj (ψ k)

/-- **The problem.** Every three-qubit density matrix of purity `Tr(rho^2) ≤ 2/15` lies in the stabilizer
polytope. -/
theorem main :
    ∀ rho : Op, IsDensityMatrix rho → Complex.re (rho * rho).trace ≤ 2 / 15 →
      InStabPolytope rho := by
  sorry

end OMA.Physics.three_qubit_magic_purity_threshold
