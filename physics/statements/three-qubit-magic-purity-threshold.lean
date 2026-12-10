import Mathlib

/-!
Formal statement of the physics problem three-qubit-magic-purity-threshold:
Sharp Purity Threshold for Three-Qubit Stabilizer States
https://lefttosolve.com/physics/p/three-qubit-magic-purity-threshold
State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts.

Source: Liu, Haug, Ye, Liu, Roth, arXiv:2512.16777, Conjecture 1, case n = 3 (threshold `1/(d - 1/2) = 2/15`, d = 8).

The problem, as stated in the catalogue: every density matrix `ρ ∈ M_8(ℂ)` (Hermitian, positive semidefinite, trace 1)
with `Tr(ρ²) ≤ 2/15` lies in `STAB_3 = conv(𝒮_3)`, where `𝒮_3` is the set of rank-one projectors onto pure three-qubit
stabilizer states. A pure stabilizer state is the unique simultaneous `+1` eigenstate of three independent commuting
Hermitian Pauli operators whose generated group does not contain `-I`.

Modelling choices:
* `ℂ⁸ = (ℂ²)^{⊗3}` is indexed by bit strings `Fin 3 → Fin 2`; matrices are `Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ`.
* A Hermitian Pauli operator is `s · (σ_{a₀} ⊗ σ_{a₁} ⊗ σ_{a₂})` with sign `s ∈ {+1, -1}` and `a : Fin 3 → Fin 4`
  (`0,1,2,3 ↦ I,X,Y,Z`); entry `(x, y)` is `s · ∏ᵢ σ_{aᵢ}(xᵢ, yᵢ)`. (The Hermitian elements of the Pauli group are
  exactly these: phases `±i` give anti-Hermitian operators.)
* Stabilizer projectors: `ψ ψ†` for a unit vector `ψ` such that there are three pairwise commuting Hermitian Pauli
  operators `g₀, g₁, g₂` with `gᵢ ψ = ψ` and every common `+1` eigenvector of the `gᵢ` is a multiple of `ψ`
  ("unique simultaneous +1 eigenstate"). For commuting Hermitian Paulis, a one-dimensional joint `+1` eigenspace occurs
  exactly when the `gᵢ` are independent and `-I ∉ ⟨g₀,g₁,g₂⟩` (otherwise the joint `+1` eigenspace has dimension
  `0` or `≥ 2`), so this is the catalogue's definition; the uniqueness clause is stated literally.
* `STAB_3` is `convexHull ℝ 𝒮_3` in the real vector space of complex `8 × 8` matrices; since `𝒮_3` is finite this is
  the set of finite convex combinations `∑ p_S S` of the problem.
* Purity is `Re Tr(ρ²)` (`Tr(ρ²)` is real for Hermitian `ρ`).
* `main` is the "prove" direction; a disproof proves `¬ main`, i.e. exhibits a density matrix of purity at most `2/15`
  outside `STAB_3`.
-/

namespace OMA.Physics.three_qubit_magic_purity_threshold

open scoped BigOperators ComplexOrder

/-- Computational basis of three qubits. -/
abbrev Basis3 := Fin 3 → Fin 2

/-- `8 × 8` complex matrices on `(ℂ²)^{⊗3}`. -/
abbrev Mat8 := Matrix Basis3 Basis3 ℂ

/-- Single-qubit `I, X, Y, Z`; entry `(x, y)` is `⟨x|σ|y⟩`. -/
def pauli (a : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match a.val with
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | _ => !![1, 0; 0, -1]

/-- The Hermitian Pauli operator `s · σ_{a 0} ⊗ σ_{a 1} ⊗ σ_{a 2}` with `s = +1` (`neg = false`) or `s = -1`. -/
def hermPauli (neg : Bool) (a : Fin 3 → Fin 4) : Mat8 :=
  fun x y => (if neg then (-1 : ℂ) else 1) * ∏ i : Fin 3, pauli (a i) (x i) (y i)

/-- The set of Hermitian three-qubit Pauli operators. -/
def HermitianPaulis : Set Mat8 := {g | ∃ (neg : Bool) (a : Fin 3 → Fin 4), g = hermPauli neg a}

/-- `𝒮_3`: rank-one projectors `ψ ψ†` onto unit vectors `ψ` that are the unique (up to scalar) simultaneous `+1`
eigenvector of three pairwise commuting Hermitian Pauli operators. -/
def stabilizerProjectors : Set Mat8 :=
  {S | ∃ ψ : Basis3 → ℂ, (∑ x, Complex.normSq (ψ x)) = 1 ∧ S = Matrix.vecMulVec ψ (star ψ) ∧
      ∃ g : Fin 3 → Mat8, (∀ i, g i ∈ HermitianPaulis) ∧ (∀ i j, g i * g j = g j * g i) ∧
        (∀ i, (g i).mulVec ψ = ψ) ∧
        (∀ φ : Basis3 → ℂ, (∀ i, (g i).mulVec φ = φ) → ∃ c : ℂ, φ = c • ψ)}

/-- `STAB_3 = conv(𝒮_3)`. -/
def STAB3 : Set Mat8 := convexHull ℝ stabilizerProjectors

/-- Liu–Haug–Ye–Liu–Roth Conjecture 1 at `n = 3`: every three-qubit density matrix of purity at most `2/15` is a
convex combination of pure stabilizer states. -/
theorem main : ∀ ρ : Mat8, ρ.IsHermitian → ρ.PosSemidef → ρ.trace = 1 →
    (ρ * ρ).trace.re ≤ 2 / 15 → ρ ∈ STAB3 := by
  sorry

end OMA.Physics.three_qubit_magic_purity_threshold
