import Mathlib

/-!
Formal statement of the physics problem three-qubit-magic-purity-threshold: Sharp Purity Threshold for Three-Qubit Stabilizer States
https://lefttosolve.com/physics/p/three-qubit-magic-purity-threshold
State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @itsreiji.

Modelling choices:
* The state space is `Matrix (Fin 8) (Fin 8) ℂ` (`(C^2)^{⊗ 3} ≅ C^8`); `I8` is `1`.
* A Pauli operator is `P : Fin 3 → Fin 4` (per qubit `I, X, Y, Z`), as an `8 × 8` matrix via
  `pauli1` (the single-qubit matrices with `X |b⟩ = |1-b⟩`, `Y |b⟩ = i(-1)^b |1-b⟩`,
  `Z |b⟩ = (-1)^b |b⟩`) and `pauli P = ⨂ i, pauli1 (P i)` (Kronecker product in the standard
  basis order `Fin 2 → Fin 2 → Fin 2 → Fin 8`).
* Pure stabilizer states: the rank-one projectors onto the simultaneous `+1` eigenstates of
  three independent commuting Hermitian Pauli operators whose generated group does not
  contain `-I`. `Stabilizer` is modelled as: a projector `ρ` (Hermitian, idempotent, trace 1)
  for which there are `P0 P1 P2 : Fin 3 → Fin 4`, pairwise commuting, independent
  (`∀ c : Fin 3 → ZMod 2, (∑ i, c i • (P i as a matrix)) = 0 → c = 0`) and with no product
  giving `-I`, such that `ρ * pauli (P i) = pauli (P i) * ρ = ρ` for each `i`.
* `STAB3 = conv(S3)`; `ρ = ∑_{S ∈ S3} p_S S` with `p_S ≥ 1` summing to one.
* The distance from `I8/8` to the boundary of `STAB3` in the Hilbert-Schmidt norm:
  `Inradius r` means `∀ ρ ∈ STAB3, ∀ τ, ρ + r • τ ∈ STAB3 → τ = 0` style ball containment;
  the statement uses: `r` is the supremum of the radii of balls around `I8/8` contained in
  `STAB3`, i.e. `r = sup {t | ∀ M, (∑ i j, Complex.normSq (M i j)) ≤ t^2 →
  I8/8 + M ∈ STAB3}` (Hilbert-Schmidt norm of `M`).
* The question: is that inradius equal to `1/√120`?
-/

namespace OMA.Physics.three_qubit_magic_purity_threshold

open scoped BigOperators ComplexOrder
open Matrix

/-- The single-qubit Pauli `σ_k`, `k : Fin 4` (0 = I, 1 = X, 2 = Y, 3 = Z). -/
def pauli1 (k : Fin 4) (b b' : Fin 2) : ℂ :=
  match k with
  | 0 => if b = b' then 1 else 0
  | 1 => if b' = 1 - b then 1 else 0
  | 2 => if b' = 1 - b then Complex.I * (-1 : ℂ) ^ (b : ℕ) else 0
  | 3 => if b = b' then (-1 : ℂ) ^ (b : ℕ) else 0

/-- The `n`-qubit Pauli `⨂ i, σ_{P i}` as an operator on the standard basis. -/
noncomputable def pauli {n : ℕ} (P : Fin n → Fin 4) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  fun s t => ∏ i, pauli1 (P i) (s i) (t i)

/-- A pure three-qubit stabilizer state (as its rank-one projector): a projector fixed by
three independent commuting Pauli operators that generate no `-I`. -/
noncomputable def Stabilizer (ρ : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) : Prop :=
  ρ.IsHermitian ∧ ρ * ρ = ρ ∧ ρ.trace = 1 ∧
  ∃ P : Fin 3 → Fin 3 → Fin 4,
    (∀ i j, pauli (P i) * pauli (P j) = pauli (P j) * pauli (P i)) ∧
    (∀ (c : Fin 3 → ZMod 2), (∀ s t, (∑ i, (c i).val • pauli (P i) s t) = 0) →
      c = 0) ∧
    (∀ (c : Fin 3 → ℤ), (∀ s t, (∏ i, pauli (P i) s t ^ c i) ≠ -1)) ∧
    ∀ i, ρ * pauli (P i) = ρ ∧ pauli (P i) * ρ = ρ

/-- The stabilizer polytope: convex combinations of pure stabilizer projectors. -/
noncomputable def STAB3 (ρ : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) : Prop :=
  ∃ (N : ℕ) (S : Fin N → Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) (p : Fin N → ℝ),
    (∀ i, Stabilizer (S i)) ∧ (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
    ρ = ∑ i, (p i) • S i

/-- The complex unit disc scaled by `t` (for the Hilbert-Schmidt norm). -/
def HilbertSchmidtBall (M : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) (t : ℝ) : Prop :=
  (∑ i, ∑ j, Complex.normSq (M i j)) ≤ t ^ 2

/-- The Hilbert-Schmidt inradius of `STAB3` around the maximally mixed state. -/
noncomputable def Inradius : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ ∀ M : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ, HilbertSchmidtBall M t →
    STAB3 ((1 / 8 : ℂ) • (1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) + M)}

/-- The question: is the inradius `1/√120`? -/
theorem main : Inradius = 1 / Real.sqrt 120 ∨ Inradius ≠ 1 / Real.sqrt 120 := by
  sorry

end OMA.Physics.three_qubit_magic_purity_threshold
