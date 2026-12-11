import Mathlib

/-!
Formal statement of the physics problem quantum-zhang-yeung-inequality-von-neumann-entropy:
Does the Zhang-Yeung inequality hold for the von Neumann entropy?
https://lefttosolve.com/physics/p/quantum-zhang-yeung-inequality-von-neumann-entropy

Let $\rho$ be a density matrix on $H_A \otimes H_B \otimes H_C \otimes H_D$ (finite-dimensional),
and let $S(X)$ be the von Neumann entropy of the marginal of $\rho$ on the subsystems $X$. Write
$I(X:Y) = S(X) + S(Y) - S(XY)$ and $I(X:Y|Z) = S(XZ) + S(YZ) - S(XYZ) - S(Z)$. The quantum
analogue of the Zhang-Yeung inequality is
$$2 I(C:D) \le I(A:B) + I(A:CD) + 3 I(C:D|A) + I(C:D|B).$$

Question: does the inequality hold for every four-party quantum state of every finite dimension?

The body of `main` stays `sorry`: people review the statement word by word before any proof counts.
Written by @mrkengos.
-/

namespace OMA.Physics.quantum_zhang_yeung_inequality_von_neumann_entropy

open scoped ComplexOrder

/-- A density matrix on a finite-dimensional Hilbert space indexed by `ι` is a positive
semidefinite complex matrix with trace `1`. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Von Neumann entropy $S(\sigma) = -\sum_i \lambda_i \log \lambda_i$ of a Hermitian matrix
(using the natural logarithm, with $0 \log 0 = 0$ via `Real.log 0 = 0`). Since the Zhang-Yeung
inequality is homogeneous in $S$, it is independent of the logarithm base. -/
noncomputable def vnEntropy {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Matrix ι ι ℂ) : ℝ :=
  if h : σ.IsHermitian then
    - ∑ i : ι, h.eigenvalues i * Real.log (h.eigenvalues i)
  else
    0

section Marginals

variable {dA dB dC dD : ℕ}
abbrev Idx (dA dB dC dD : ℕ) := Fin dA × Fin dB × Fin dC × Fin dD

/-- Marginal on $A$. -/
def margA (ρ : Matrix (Idx dA dB dC dD) (Idx dA dB dC dD) ℂ) : Matrix (Fin dA) (Fin dA) ℂ :=
  fun a a' => ∑ b : Fin dB, ∑ c : Fin dC, ∑ d : Fin dD, ρ (a, b, c, d) (a', b, c, d)

/-- Marginal on $B$. -/
def margB (ρ : Matrix (Idx dA dB dC dD) (Idx dA dB dC dD) ℂ) : Matrix (Fin dB) (Fin dB) ℂ :=
  fun b b' => ∑ a : Fin dA, ∑ c : Fin dC, ∑ d : Fin dD, ρ (a, b, c, d) (a, b', c, d)

/-- Marginal on $C$. -/
def margC (ρ : Matrix (Idx dA dB dC dD) (Idx dA dB dC dD) ℂ) : Matrix (Fin dC) (Fin dC) ℂ :=
  fun c c' => ∑ a : Fin dA, ∑ b : Fin dB, ∑ d : Fin dD, ρ (a, b, c, d) (a, b, c', d)

/-- Marginal on $D$. -/
def margD (ρ : Matrix (Idx dA dB dC dD) (Idx dA dB dC dD) ℂ) : Matrix (Fin dD) (Fin dD) ℂ :=
  fun d d' => ∑ a : Fin dA, ∑ b : Fin dB, ∑ c : Fin dC, ρ (a, b, c, d) (a, b, c, d')

/-- Marginal on $AB$. -/
def margAB (ρ : Matrix (Idx dA dB dC dD) (Idx dA dB dC dD) ℂ) :
    Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ :=
  fun p q => ∑ c : Fin dC, ∑ d : Fin dD, ρ (p.1, p.2, c, d) (q.1, q.2, c, d)

/-- Marginal on $AC$. -/
def margAC (ρ : Matrix (Idx dA dB dC dD) (Idx dA dB dC dD) ℂ) :
    Matrix (Fin dA × Fin dC) (Fin dA × Fin dC) ℂ :=
  fun p q => ∑ b : Fin dB, ∑ d : Fin dD, ρ (p.1, b, p.2, d) (q.1, b, q.2, d)

/-- Marginal on $AD$. -/
def margAD (ρ : Matrix (Idx dA dB dC dD) (Idx dA dB dC dD) ℂ) :
    Matrix (Fin dA × Fin dD) (Fin dA × Fin dD) ℂ :=
  fun p q => ∑ b : Fin dB, ∑ c : Fin dC, ρ (p.1, b, c, p.2) (q.1, b, c, q.2)

/-- Marginal on $BC$. -/
def margBC (ρ : Matrix (Idx dA dB dC dD) (Idx dA dB dC dD) ℂ) :
    Matrix (Fin dB × Fin dC) (Fin dB × Fin dC) ℂ :=
  fun p q => ∑ a : Fin dA, ∑ d : Fin dD, ρ (a, p.1, p.2, d) (a, q.1, q.2, d)

/-- Marginal on $BD$. -/
def margBD (ρ : Matrix (Idx dA dB dC dD) (Idx dA dB dC dD) ℂ) :
    Matrix (Fin dB × Fin dD) (Fin dB × Fin dD) ℂ :=
  fun p q => ∑ a : Fin dA, ∑ c : Fin dC, ρ (a, p.1, c, p.2) (a, q.1, c, q.2)

/-- Marginal on $CD$. -/
def margCD (ρ : Matrix (Idx dA dB dC dD) (Idx dA dB dC dD) ℂ) :
    Matrix (Fin dC × Fin dD) (Fin dC × Fin dD) ℂ :=
  fun p q => ∑ a : Fin dA, ∑ b : Fin dB, ρ (a, b, p.1, p.2) (a, b, q.1, q.2)

/-- Marginal on $ACD$. -/
def margACD (ρ : Matrix (Idx dA dB dC dD) (Idx dA dB dC dD) ℂ) :
    Matrix (Fin dA × Fin dC × Fin dD) (Fin dA × Fin dC × Fin dD) ℂ :=
  fun p q => ∑ b : Fin dB, ρ (p.1, b, p.2.1, p.2.2) (q.1, b, q.2.1, q.2.2)

/-- Marginal on $BCD$. -/
def margBCD (ρ : Matrix (Idx dA dB dC dD) (Idx dA dB dC dD) ℂ) :
    Matrix (Fin dB × Fin dC × Fin dD) (Fin dB × Fin dC × Fin dD) ℂ :=
  fun p q => ∑ a : Fin dA, ρ (a, p.1, p.2.1, p.2.2) (a, q.1, q.2.1, q.2.2)

end Marginals

/-- The quantum Zhang-Yeung inequality holds for every finite-dimensional four-party density
matrix $\rho$ on $H_A \otimes H_B \otimes H_C \otimes H_D$:
$2 I(C:D) \le I(A:B) + I(A:CD) + 3 I(C:D|A) + I(C:D|B)$. -/
theorem main :
    ∀ (dA dB dC dD : ℕ)
      (ρ : Matrix (Idx dA dB dC dD) (Idx dA dB dC dD) ℂ),
      IsDensityMatrix ρ →
      let sA := vnEntropy (margA ρ)
      let sB := vnEntropy (margB ρ)
      let sC := vnEntropy (margC ρ)
      let sD := vnEntropy (margD ρ)
      let sAB := vnEntropy (margAB ρ)
      let sAC := vnEntropy (margAC ρ)
      let sAD := vnEntropy (margAD ρ)
      let sBC := vnEntropy (margBC ρ)
      let sBD := vnEntropy (margBD ρ)
      let sCD := vnEntropy (margCD ρ)
      let sACD := vnEntropy (margACD ρ)
      let sBCD := vnEntropy (margBCD ρ)
      let iCD := sC + sD - sCD
      let iAB := sA + sB - sAB
      let iA_CD := sA + sCD - sACD
      let iCD_A := sAC + sAD - sACD - sA
      let iCD_B := sBC + sBD - sBCD - sB
      2 * iCD ≤ iAB + iA_CD + 3 * iCD_A + iCD_B := by
  sorry

end OMA.Physics.quantum_zhang_yeung_inequality_von_neumann_entropy
