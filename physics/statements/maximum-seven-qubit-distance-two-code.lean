import Mathlib

/-!
Formal statement of the physics problem maximum-seven-qubit-distance-two-code: Maximum dimension of a seven-qubit distance-two code
https://lefttosolve.com/physics/p/maximum-seven-qubit-distance-two-code
State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @theopavlove.

Modelling choices:
* `H = (ℂ²)^{⊗7}` is `Idx → ℂ` with `Idx := Fin 7 → Fin 2`: one bit per qubit, that is the `128`
  computational basis vectors in the order of the tensor product of the single-qubit bases.
  `ip x y = ∑ σ, conj (x σ) * y σ` is the standard inner product, so `P† = P` is the equation
  `ip (P x) y = ip x (P y)` for all `x y`, and `Module.finrank ℂ (LinearMap.range P)` is the rank
  of `P`, that is the dimension of the code `P H`.
* `sigmaX`, `sigmaY`, `sigmaZ` are the three Pauli matrices of the problem, entry by entry; `op M j`
  acts as `M` on qubit `j` and as the identity on the other six. These give the 7 · 3 = 21 operators
  `A_j`, and `Detects` asks for one scalar `c` for each of them.
* `Detects P` is `P A_j P = c_{j,A} P`, the scalars unrestricted complex numbers: the code may be
  impure or nonadditive.

Why `answer` is a placeholder:
* The problem asks which of 24, 25, 26 the maximum rank is. The three-way disjunction is not the
  question: it is Rains's known bound (upper bound 80/3, a code of dimension 24) and is provable
  without answering anything, and "the maximum is 24 or 25 or 26" holds classically whatever the
  value is. Committing to a single value would be a guess. So the maximum is an unknown constant,
  `answer`, as in the mathematics problems that ask for a value, and `main` pins it down: a code of
  that rank exists and no admissible projector has a larger rank. A solution gives `answer`
  explicitly (24, 25 or 26) and proves both halves.
-/

namespace OMA.Physics.maximum_seven_qubit_distance_two_code

open scoped BigOperators
open Matrix

/-- The computational basis of seven qubits: one bit per qubit. -/
abbrev Idx : Type := Fin 7 → Fin 2

/-- `(ℂ²)^{⊗7}`: complex amplitudes on the `128` computational basis vectors. -/
abbrev H : Type := Idx → ℂ

/-- `X = [[0, 1], [1, 0]]`. -/
def sigmaX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- `Y = [[0, -i], [i, 0]]`. -/
def sigmaY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- `Z = [[1, 0], [0, -1]]`. -/
def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The set `{X, Y, Z}` of single-qubit Pauli matrices. -/
inductive Pauli
  | X | Y | Z

/-- The matrix of a Pauli. -/
def Pauli.mat : Pauli → Matrix (Fin 2) (Fin 2) ℂ
  | .X => sigmaX
  | .Y => sigmaY
  | .Z => sigmaZ

/-- The standard inner product on `H`, conjugate-linear in the first argument. -/
noncomputable def ip (x y : H) : ℂ := ∑ σ, starRingEnd ℂ (x σ) * y σ

/-- The operator acting as the matrix `M` on qubit `j` and as the identity on the other six. -/
noncomputable def op (M : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 7) : H →ₗ[ℂ] H :=
  { toFun := fun ψ σ => ∑ τ : Fin 2, M (σ j) τ * ψ (Function.update σ j τ)
    map_add' := by
      intro ψ φ
      funext σ
      simp [mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro c ψ
      funext σ
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
      refine Finset.sum_congr rfl fun τ _ => ?_
      ring }

/-- `P` is an orthogonal projector: `P† = P` and `P² = P`. -/
def IsOrthogonalProjector (P : H →ₗ[ℂ] H) : Prop :=
  (∀ x y : H, ip (P x) y = ip x (P y)) ∧ P.comp P = P

/-- The code `P H` detects every error acting on at most one qubit: for each qubit `j` and each
Pauli `A` there is a scalar `c` with `P A_j P = c P`. -/
def Detects (P : H →ₗ[ℂ] H) : Prop :=
  ∀ (j : Fin 7) (a : Pauli), ∃ c : ℂ, (P.comp (op (Pauli.mat a) j)).comp P = c • P

/-- The value the problem asks for: the maximum rank of an admissible projector. -/
noncomputable def answer : ℕ := sorry

/-- The maximum rank of an orthogonal projector `P` on `(ℂ²)^{⊗7}` such that for every qubit `j` and
every `A ∈ {X, Y, Z}` there is `c : ℂ` with `P A_j P = c P` is `answer`. -/
theorem main :
    (∀ P : H →ₗ[ℂ] H, IsOrthogonalProjector P → Detects P →
        Module.finrank ℂ (LinearMap.range P) ≤ answer) ∧
      (∃ P : H →ₗ[ℂ] H, IsOrthogonalProjector P ∧ Detects P ∧
        Module.finrank ℂ (LinearMap.range P) = answer) := by
  sorry

end OMA.Physics.maximum_seven_qubit_distance_two_code
