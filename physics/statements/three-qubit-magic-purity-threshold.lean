import Mathlib

/-!
# Formal statement: Sharp Purity Threshold for Three-Qubit Stabilizer States

https://lefttosolve.com/physics/p/three-qubit-magic-purity-threshold

This is the three-qubit case of Conjecture 1 of Zhenhuan Liu, Tobias Haug, Qi Ye,
Zi-Wen Liu and Ingo Roth (arXiv:2512.16777). The problem, stated exactly:

Let `H = (ℂ²)^⊗3 ≅ ℂ⁸`. Let `S₃` be the finite set of rank-one projectors onto
pure three-qubit stabilizer states. A pure stabilizer state is the unique
simultaneous `+1` eigenstate of three independent commuting Hermitian Pauli
operators whose generated group does not contain `-I`. The stabilizer polytope
is `STAB₃ = conv(S₃)`. The claim: every density matrix `ρ ∈ M₈(ℂ)` (Hermitian,
positive semidefinite, trace one) with purity `Tr(ρ^2) ≤ 2/15` belongs to
`STAB₃`; equivalently, the Hilbert-Schmidt inradius of `STAB₃` centred at
`I₈/8` is `r₃ = 1/√120`, since `Tr(ρ^2) = 1/8 + ‖ρ - I₈/8‖²` and
`2/15 = 1/8 + 1/120`. The matching upper bound (sharpness of `2/15`) is
Theorem 5 of the same paper. The problem asks to prove or disprove the claim;
`main` below is the claim.

Conventions used here, all faithful to the statement above:

* A three-qubit Pauli string is the tensor product of three one-qubit Pauli
  matrices, written entrywise via the computational-basis bits of `Fin 8`
  (qubit `k` is bit `k` of the index), which is the Kronecker product under
  the identification `(ℂ²)^⊗3 ≅ ℂ⁸`.
* The Hermitian Pauli operators are the signed strings `±(P₀ ⊗ P₁ ⊗ P₂)` with
  `P_k ∈ {I, X, Y, Z}`. The signs matter: `|1⟩` is the `+1` eigenstate of
  `-Z ⊗ I ⊗ I`, so an unsigned enumeration would miss stabilizer states
  (it yields 513 projectors instead of the true count 1080).
* Three Hermitian Pauli operators `g₀, g₁, g₂` are *independent* when no
  non-trivial product of powers is `1`, i.e. `g₀^a₀ g₁^a₁ g₂^a₂ = 1` forces
  `a = 0`; since each generator is an involution and they commute, the eight
  such products are exactly the generated group, so "does not contain `-I`"
  is the clause `g₀^a₀ g₁^a₁ g₂^a₂ ≠ -1` for every sign pattern.
* For such a triple, the joint `+1` eigenspace is one-dimensional, and the
  unique simultaneous `+1` eigenstate, as a rank-one projector, is characterised
  below by: it is a rank-one projector (`P * P = P`, `P† = P`, `Tr P = 1`) fixed
  by all three generators (`gᵢ * P = P`, so its range lies in the joint `+1`
  eigenspace), and no other rank-one projector is fixed by all three.
-/

namespace OMA.Physics.three_qubit_magic_purity_threshold

open Matrix

/-- The four one-qubit Pauli matrices, indexed by `0 = I`, `1 = X`, `2 = Y`, `3 = Z`. -/
def qubitPauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The `k`-th computational-basis bit of the label `x : Fin 8`, for qubit `k : Fin 3`. -/
def bit (x : Fin 8) (k : Fin 3) : Fin 2 :=
  ⟨(x.val / 2 ^ k.val) % 2, Nat.mod_lt _ (by decide)⟩

/-- The three-qubit Pauli string `pauli (v 0) ⊗ pauli (v 1) ⊗ pauli (v 2)`, as an
`8 × 8` matrix on `(ℂ²)^⊗3 ≅ ℂ⁸` (Kronecker product in the computational basis). -/
def pauliString (v : Fin 3 → Fin 4) : Matrix (Fin 8) (Fin 8) ℂ :=
  fun x y => ∏ k : Fin 3, qubitPauli (v k) (bit x k) (bit y k)

/-- A Hermitian Pauli operator on three qubits: a Pauli string, with either sign. -/
def IsHermitianPauli (P : Matrix (Fin 8) (Fin 8) ℂ) : Prop :=
  ∃ v : Fin 3 → Fin 4, P = pauliString v ∨ P = -pauliString v

/-- The product `g 0 ^ (a 0) * g 1 ^ (a 1) * g 2 ^ (a 2)` of powers of three generators.
For commuting involutions these eight products are exactly the generated group. -/
def pauliProd (g : Fin 3 → Matrix (Fin 8) (Fin 8) ℂ) (a : Fin 3 → Fin 2) :
    Matrix (Fin 8) (Fin 8) ℂ :=
  g 0 ^ (a 0 : ℕ) * g 1 ^ (a 1 : ℕ) * g 2 ^ (a 2 : ℕ)

/-- Three independent commuting Hermitian Pauli operators whose generated group
does not contain `-I`: pairwise commuting, no non-trivial product of powers is
`1` (independence), and no product of powers is `-1`. -/
def IsStabilizerTriple (g : Fin 3 → Matrix (Fin 8) (Fin 8) ℂ) : Prop :=
  (∀ i, IsHermitianPauli (g i)) ∧
    (∀ i j, g i * g j = g j * g i) ∧
    (∀ a : Fin 3 → Fin 2, pauliProd g a = 1 → ∀ i, a i = 0) ∧
    (∀ a : Fin 3 → Fin 2, pauliProd g a ≠ -1)

/-- The finite set `S₃` of rank-one projectors onto pure three-qubit stabilizer
states: `P ∈ S₃` exactly when `P` is the unique rank-one projector fixed by three
independent commuting Hermitian Pauli operators whose generated group does not
contain `-I`, i.e. the rank-one projector onto the unique simultaneous `+1`
eigenstate of such a triple. -/
def stabilizerStates : Set (Matrix (Fin 8) (Fin 8) ℂ) :=
  { P | ∃ g : Fin 3 → Matrix (Fin 8) (Fin 8) ℂ,
      IsStabilizerTriple g ∧
        P * P = P ∧
        star P = P ∧
        P.trace = 1 ∧
        (∀ i, g i * P = P) ∧
        (∀ Q : Matrix (Fin 8) (Fin 8) ℂ,
          Q * Q = Q → star Q = Q → Q.trace = 1 → (∀ i, g i * Q = Q) → Q = P) }

/-- The three-qubit stabilizer polytope `STAB₃ = conv(S₃)`. -/
def stabPolytope : Set (Matrix (Fin 8) (Fin 8) ℂ) :=
  convexHull ℝ stabilizerStates

/-- Positive semidefiniteness of a matrix on `ℂ⁸`: every quadratic form `x* M x`
has nonnegative real part. For Hermitian `M` this is the usual `M ⪰ 0`. -/
def IsPSD (M : Matrix (Fin 8) (Fin 8) ℂ) : Prop :=
  ∀ x : Fin 8 → ℂ, 0 ≤ (dotProduct (star x) (M.mulVec x)).re

/-- **The three-qubit case of Conjecture 1 of Liu, Haug, Ye, Liu and Roth
(arXiv:2512.16777).** Every three-qubit density matrix `ρ` (Hermitian, positive
semidefinite, trace one) with purity `Tr(ρ^2) ≤ 2/15` belongs to the stabilizer
polytope `STAB₃`; equivalently, there are nonnegative real coefficients `p_S`,
`S ∈ S₃`, summing to one, with `ρ = Σ p_S S`. The problem asks to prove or
disprove this; the matching upper bound is their Theorem 5. -/
theorem main (ρ : Matrix (Fin 8) (Fin 8) ℂ)
    (hherm : star ρ = ρ)
    (hpsd : IsPSD ρ)
    (htr : ρ.trace = 1)
    (hpurity : ((ρ * ρ).trace).re ≤ (2 : ℝ) / 15) :
    ρ ∈ stabPolytope := by
  sorry

end OMA.Physics.three_qubit_magic_purity_threshold