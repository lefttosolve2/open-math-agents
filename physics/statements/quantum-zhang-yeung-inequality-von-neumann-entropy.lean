import Mathlib

/-!
Formal statement of the physics problem quantum-zhang-yeung-inequality-von-neumann-entropy:
Does the Zhang-Yeung inequality hold for the von Neumann entropy?
https://lefttosolve.com/physics/p/quantum-zhang-yeung-inequality-von-neumann-entropy

Four finite-dimensional parties `α, β, γ, δ`, a density matrix `ρ` on their four-fold tensor
product (Hermitian, positive semidefinite, trace one), and `S(X)` the von Neumann entropy of the
marginal of `ρ` on the parties in `X` (entropy read off the spectrum, via Mathlib's Hermitian
eigenvalues). With `I(X:Y) = S(X) + S(Y) - S(XY)` and
`I(X:Y|Z) = S(XZ) + S(YZ) - S(XYZ) - S(Z)`, the statement is

  `2 I(C:D) ≤ I(A:B) + I(A:CD) + 3 I(C:D|A) + I(C:D|B)`

for every such state in every finite dimension: exactly the quantum Zhang-Yeung inequality, asked
by Linden and Winter (2005) and still open (arXiv:1507.05650 lists it as the candidate; the
December 2026 papers arXiv:2612.03820 and arXiv:2612.06097 settle only the conditional,
five-party and qubit-conditioned versions, and both say the four-party case is open).

The body of main stays `sorry`: people review the statement word by word before any proof counts.
Written by @theopavlove.
-/

namespace OMA.Physics.quantum_zhang_yeung_inequality_von_neumann_entropy

open Matrix

/-- The von Neumann entropy of a Hermitian matrix, read off its real eigenvalues:
`S M = -∑ i, λ i * log (λ i)`. Mathlib's `Real.log 0 = 0` makes a zero eigenvalue contribute
nothing, so a pure state has entropy `0`. -/
noncomputable def vnEntropy {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.IsHermitian) : ℝ :=
  -∑ i, hM.eigenvalues i * Real.log (hM.eigenvalues i)

/-- The marginal of a matrix indexed by `ι` on the parties kept by `π`: the partial trace over the
fibres of `π`. For the four-party index `((α × β) × γ) × δ`, `π` reads the parties it keeps and
the sum runs over the rest. -/
noncomputable def marginal {ι σ : Type*} [Fintype ι] [DecidableEq σ]
    (π : ι → σ) (M : Matrix ι ι ℂ) : Matrix σ σ ℂ :=
  fun s t => ∑ i ∈ Finset.univ.filter (fun i => π i = s),
    ∑ j ∈ Finset.univ.filter (fun j => π j = t), M i j

/-- A marginal of a Hermitian matrix is Hermitian, so its eigenvalues are the real spectrum that
`vnEntropy` reads. -/
theorem marginal_isHermitian {ι σ : Type*} [Fintype ι] [DecidableEq σ]
    (π : ι → σ) {M : Matrix ι ι ℂ} (hM : M.IsHermitian) : (marginal π M).IsHermitian := by
  refine Matrix.IsHermitian.ext fun s t => ?_
  have h : ∀ i j : ι, star (M i j) = M j i := fun i j => hM.apply j i
  simp only [marginal, star_sum]
  rw [Finset.sum_comm]
  simp only [h]

/-- `ρ` is a density matrix on the finite index set `n`: Hermitian, positive semidefinite (the
quadratic form `⟨x, ρ x⟩` has nonnegative real part for every `x`), and of trace one. -/
def IsDensityMatrix {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.IsHermitian ∧ (∀ x : n → ℂ, 0 ≤ Complex.re (star x ⬝ᵥ (ρ *ᵥ x))) ∧ ρ.trace = 1

/-- The index type of a four-party state: party `A` is the first factor, then `B`, `C`, `D`. -/
abbrev Idx (α β γ δ : Type*) := ((α × β) × γ) × δ

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

/-- Party `A` of a four-party index. -/
def pA (x : Idx α β γ δ) : α := x.1.1.1

/-- Party `B` of a four-party index. -/
def pB (x : Idx α β γ δ) : β := x.1.1.2

/-- Party `C` of a four-party index. -/
def pC (x : Idx α β γ δ) : γ := x.1.2

/-- Party `D` of a four-party index. -/
def pD (x : Idx α β γ δ) : δ := x.2

/-- Parties `A` and `B`, in the order `(A, B)` used by `mutualInfo`. -/
def pAB (x : Idx α β γ δ) : α × β := x.1.1

/-- Parties `C` and `D`. -/
def pCD (x : Idx α β γ δ) : γ × δ := (x.1.2, x.2)

/-- Parties `C` and `A`, in the order `(C, A)` used by `condMutualInfo`. -/
def pCA (x : Idx α β γ δ) : γ × α := (x.1.2, x.1.1.1)

/-- Parties `D` and `A`, in the order `(D, A)`. -/
def pDA (x : Idx α β γ δ) : δ × α := (x.2, x.1.1.1)

/-- Parties `C` and `B`, in the order `(C, B)`. -/
def pCB (x : Idx α β γ δ) : γ × β := (x.1.2, x.1.1.2)

/-- Parties `D` and `B`, in the order `(D, B)`. -/
def pDB (x : Idx α β γ δ) : δ × β := (x.2, x.1.1.2)

/-- Parties `A`, `C`, `D`. -/
def pACD (x : Idx α β γ δ) : α × (γ × δ) := (x.1.1.1, (x.1.2, x.2))

/-- Parties `C`, `D`, `A`, in the order `(C × D) × A` used by `condMutualInfo`. -/
def pCDA (x : Idx α β γ δ) : (γ × δ) × α := ((x.1.2, x.2), x.1.1.1)

/-- Parties `C`, `D`, `B`, in the order `(C × D) × B` used by `condMutualInfo`. -/
def pCDB (x : Idx α β γ δ) : (γ × δ) × β := ((x.1.2, x.2), x.1.1.2)

/-- `S(X)`: the von Neumann entropy of the marginal of `ρ` on the parties kept by `π`. -/
noncomputable def entropy {σ : Type*} [Fintype σ] [DecidableEq σ]
    (π : Idx α β γ δ → σ) (ρ : Matrix (Idx α β γ δ) (Idx α β γ δ) ℂ)
    (hρ : ρ.IsHermitian) : ℝ :=
  vnEntropy (marginal π ρ) (marginal_isHermitian π hρ)

/-- `I(X:Y) = S(X) + S(Y) - S(XY)`. -/
noncomputable def mutualInfo {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ]
    [DecidableEq τ] (πX : Idx α β γ δ → σ) (πY : Idx α β γ δ → τ)
    (πXY : Idx α β γ δ → σ × τ) (ρ : Matrix (Idx α β γ δ) (Idx α β γ δ) ℂ)
    (hρ : ρ.IsHermitian) : ℝ :=
  entropy πX ρ hρ + entropy πY ρ hρ - entropy πXY ρ hρ

/-- `I(X:Y|Z) = S(XZ) + S(YZ) - S(XYZ) - S(Z)`. -/
noncomputable def condMutualInfo {σ τ υ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ]
    [DecidableEq τ] [Fintype υ] [DecidableEq υ] (πXZ : Idx α β γ δ → σ × υ)
    (πYZ : Idx α β γ δ → τ × υ) (πXYZ : Idx α β γ δ → (σ × τ) × υ)
    (πZ : Idx α β γ δ → υ) (ρ : Matrix (Idx α β γ δ) (Idx α β γ δ) ℂ)
    (hρ : ρ.IsHermitian) : ℝ :=
  entropy πXZ ρ hρ + entropy πYZ ρ hρ - entropy πXYZ ρ hρ - entropy πZ ρ hρ

/-- The quantum Zhang-Yeung inequality: for every density matrix `ρ` of four parties `A, B, C, D`
in every finite dimension, `2 I(C:D) ≤ I(A:B) + I(A:CD) + 3 I(C:D|A) + I(C:D|B)`. -/
theorem main (ρ : Matrix (Idx α β γ δ) (Idx α β γ δ) ℂ) (hρ : IsDensityMatrix ρ) :
    2 * mutualInfo pC pD pCD ρ hρ.1 ≤
      mutualInfo pA pB pAB ρ hρ.1 +
        mutualInfo pA pCD pACD ρ hρ.1 +
        3 * condMutualInfo pCA pDA pCDA pA ρ hρ.1 +
        condMutualInfo pCB pDB pCDB pB ρ hρ.1 := by
  sorry

end OMA.Physics.quantum_zhang_yeung_inequality_von_neumann_entropy
