import Mathlib

/-!
Formal statement of the physics problem quantum-zhang-yeung-inequality-von-neumann-entropy:
Does the Zhang-Yeung inequality hold for the von Neumann entropy?
https://lefttosolve.com/physics/p/quantum-zhang-yeung-inequality-von-neumann-entropy

## Encoding

A four-party state is a matrix `ρ` indexed by `A × B × C × D`, with `A B C D` finite types standing for
orthonormal bases of the four Hilbert spaces. A *density matrix* is Hermitian, positive semidefinite
(`PosSemidef`) and of trace `1`.

`vnEntropy M hM` is the von Neumann entropy of a Hermitian matrix, computed from the spectrum:
`-∑ i, λ i * log (λ i)`, where `λ = hM.eigenvalues`. Since `Real.log 0 = 0` in Mathlib, the convention
`0 * log 0 = 0` is automatic, so the expression is the standard `-tr M log M` for a positive semidefinite `M`.

The marginals are partial traces, e.g. `ptraceAB ρ` sums over the `C` and `D` indices. Each is shown to be
Hermitian when `ρ` is, so its spectrum is real and `vnEntropy` applies.

With `I(X:Y) = S(X) + S(Y) - S(XY)` and `I(X:Y|Z) = S(XZ) + S(YZ) - S(XYZ) - S(Z)`, the quantum
Zhang–Yeung inequality is

    2 * I(C:D) ≤ I(A:B) + I(A:CD) + 3 * I(C:D|A) + I(C:D|B).

Written by @thread3d.
-/

namespace OMA.Physics.quantum_zhang_yeung_inequality_von_neumann_entropy

open Matrix BigOperators

variable {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

noncomputable section

/-- Partial trace over `C` and `D`: the marginal on `A ⊗ B`. -/
def ptraceAB (ρ : Matrix (A × B × C × D) (A × B × C × D) ℂ) : Matrix (A × B) (A × B) ℂ :=
  fun x y => ∑ c, ∑ d, ρ ⟨x.1, x.2, c, d⟩ ⟨y.1, y.2, c, d⟩

/-- Partial trace over `B`: the marginal on `A ⊗ C ⊗ D`. -/
def ptraceACD (ρ : Matrix (A × B × C × D) (A × B × C × D) ℂ) :
    Matrix (A × C × D) (A × C × D) ℂ :=
  fun x y => ∑ b, ρ ⟨x.1, b, x.2.1, x.2.2⟩ ⟨y.1, b, y.2.1, y.2.2⟩

/-- Partial trace over `A` and `B`: the marginal on `C ⊗ D`. -/
def ptraceCD (ρ : Matrix (A × B × C × D) (A × B × C × D) ℂ) : Matrix (C × D) (C × D) ℂ :=
  fun x y => ∑ a, ∑ b, ρ ⟨a, b, x.1, x.2⟩ ⟨a, b, y.1, y.2⟩

/-- Partial trace over `B`, `C`, `D`: the marginal on `A`. -/
def ptraceA (ρ : Matrix (A × B × C × D) (A × B × C × D) ℂ) : Matrix A A ℂ :=
  fun x y => ∑ b, ∑ c, ∑ d, ρ ⟨x, b, c, d⟩ ⟨y, b, c, d⟩

/-- Partial trace over `A`, `C`, `D`: the marginal on `B`. -/
def ptraceB (ρ : Matrix (A × B × C × D) (A × B × C × D) ℂ) : Matrix B B ℂ :=
  fun x y => ∑ a, ∑ c, ∑ d, ρ ⟨a, x, c, d⟩ ⟨a, y, c, d⟩

/-- Partial trace over `A`, `B`, `D`: the marginal on `C`. -/
def ptraceC (ρ : Matrix (A × B × C × D) (A × B × C × D) ℂ) : Matrix C C ℂ :=
  fun x y => ∑ a, ∑ b, ∑ d, ρ ⟨a, b, x, d⟩ ⟨a, b, y, d⟩

/-- Partial trace over `A`, `B`, `C`: the marginal on `D`. -/
def ptraceD (ρ : Matrix (A × B × C × D) (A × B × C × D) ℂ) : Matrix D D ℂ :=
  fun x y => ∑ a, ∑ b, ∑ c, ρ ⟨a, b, c, x⟩ ⟨a, b, c, y⟩

/-- Partial trace over `B` and `D`: the marginal on `A ⊗ C`. -/
def ptraceAC (ρ : Matrix (A × B × C × D) (A × B × C × D) ℂ) : Matrix (A × C) (A × C) ℂ :=
  fun x y => ∑ b, ∑ d, ρ ⟨x.1, b, x.2, d⟩ ⟨y.1, b, y.2, d⟩

/-- Partial trace over `B` and `C`: the marginal on `A ⊗ D`. -/
def ptraceAD (ρ : Matrix (A × B × C × D) (A × B × C × D) ℂ) : Matrix (A × D) (A × D) ℂ :=
  fun x y => ∑ b, ∑ c, ρ ⟨x.1, b, c, x.2⟩ ⟨y.1, b, c, y.2⟩

/-- Partial trace over `A` and `D`: the marginal on `B ⊗ C`. -/
def ptraceBC (ρ : Matrix (A × B × C × D) (A × B × C × D) ℂ) : Matrix (B × C) (B × C) ℂ :=
  fun x y => ∑ a, ∑ d, ρ ⟨a, x.1, x.2, d⟩ ⟨a, y.1, y.2, d⟩

/-- Partial trace over `A` and `C`: the marginal on `B ⊗ D`. -/
def ptraceBD (ρ : Matrix (A × B × C × D) (A × B × C × D) ℂ) : Matrix (B × D) (B × D) ℂ :=
  fun x y => ∑ a, ∑ c, ρ ⟨a, x.1, c, x.2⟩ ⟨a, y.1, c, y.2⟩

/-- Partial trace over `A`: the marginal on `B ⊗ C ⊗ D`. -/
def ptraceBCD (ρ : Matrix (A × B × C × D) (A × B × C × D) ℂ) :
    Matrix (B × C × D) (B × C × D) ℂ :=
  fun x y => ∑ a, ρ ⟨a, x.1, x.2.1, x.2.2⟩ ⟨a, y.1, y.2.1, y.2.2⟩

/-- von Neumann entropy of a Hermitian matrix, from its spectrum: `-∑ λ_i log λ_i`. -/
def vnEntropy {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (hM : M.IsHermitian) : ℝ :=
  -∑ i, hM.eigenvalues i * Real.log (hM.eigenvalues i)

lemma ptraceAB_isHermitian (ρ : Matrix (A × B × C × D) (A × B × C × D) ℂ)
    (h : ρ.IsHermitian) : (ptraceAB ρ).IsHermitian := by
  refine Matrix.IsHermitian.ext (fun x y => ?_)
  simp only [ptraceAB, star_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => h.apply _ _))

lemma ptraceACD_isHermitian (ρ : Matrix (A × B × C × D) (A × B × C × D) ℂ)
    (h : ρ.IsHermitian) : (ptraceACD ρ).IsHermitian := by
  refine Matrix.IsHermitian.ext (fun x y => ?_)
  simp only [ptraceACD, star_sum]
  exact Finset.sum_congr rfl (fun _ _ => h.apply _ _)

lemma ptraceCD_isHermitian (ρ : Matrix (A × B × C × D) (A × B × C × D) ℂ)
    (h : ρ.IsHermitian) : (ptraceCD ρ).IsHermitian := by
  refine Matrix.IsHermitian.ext (fun x y => ?_)
  simp only [ptraceCD, star_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => h.apply _ _))

lemma ptraceA_isHermitian (ρ : Matrix (A × B × C × D) (A × B × C × D) ℂ)
    (h : ρ.IsHermitian) : (ptraceA ρ).IsHermitian := by
  refine Matrix.IsHermitian.ext (fun x y => ?_)
  simp only [ptraceA, star_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => h.apply _ _)))

lemma ptraceB_isHermitian (ρ : Matrix (A × B × C × D) (A × B × C × D) ℂ)
    (h : ρ.IsHermitian) : (ptraceB ρ).IsHermitian := by
  refine Matrix.IsHermitian.ext (fun x y => ?_)
  simp only [ptraceB, star_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => h.apply _ _)))

lemma ptraceC_isHermitian (ρ : Matrix (A × B × C × D) (A × B × C × D) ℂ)
    (h : ρ.IsHermitian) : (ptraceC ρ).IsHermitian := by
  refine Matrix.IsHermitian.ext (fun x y => ?_)
  simp only [ptraceC, star_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => h.apply _ _)))

lemma ptraceD_isHermitian (ρ : Matrix (A × B × C × D) (A × B × C × D) ℂ)
    (h : ρ.IsHermitian) : (ptraceD ρ).IsHermitian := by
  refine Matrix.IsHermitian.ext (fun x y => ?_)
  simp only [ptraceD, star_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => h.apply _ _)))

lemma ptraceAC_isHermitian (ρ : Matrix (A × B × C × D) (A × B × C × D) ℂ)
    (h : ρ.IsHermitian) : (ptraceAC ρ).IsHermitian := by
  refine Matrix.IsHermitian.ext (fun x y => ?_)
  simp only [ptraceAC, star_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => h.apply _ _))

lemma ptraceAD_isHermitian (ρ : Matrix (A × B × C × D) (A × B × C × D) ℂ)
    (h : ρ.IsHermitian) : (ptraceAD ρ).IsHermitian := by
  refine Matrix.IsHermitian.ext (fun x y => ?_)
  simp only [ptraceAD, star_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => h.apply _ _))

lemma ptraceBC_isHermitian (ρ : Matrix (A × B × C × D) (A × B × C × D) ℂ)
    (h : ρ.IsHermitian) : (ptraceBC ρ).IsHermitian := by
  refine Matrix.IsHermitian.ext (fun x y => ?_)
  simp only [ptraceBC, star_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => h.apply _ _))

lemma ptraceBD_isHermitian (ρ : Matrix (A × B × C × D) (A × B × C × D) ℂ)
    (h : ρ.IsHermitian) : (ptraceBD ρ).IsHermitian := by
  refine Matrix.IsHermitian.ext (fun x y => ?_)
  simp only [ptraceBD, star_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => h.apply _ _))

lemma ptraceBCD_isHermitian (ρ : Matrix (A × B × C × D) (A × B × C × D) ℂ)
    (h : ρ.IsHermitian) : (ptraceBCD ρ).IsHermitian := by
  refine Matrix.IsHermitian.ext (fun x y => ?_)
  simp only [ptraceBCD, star_sum]
  exact Finset.sum_congr rfl (fun _ _ => h.apply _ _)

/-- **Quantum Zhang–Yeung inequality.** For every four-party density matrix `ρ` on `A ⊗ B ⊗ C ⊗ D`, with
`S` the von Neumann entropy of the indicated marginal and `I(X:Y)`, `I(X:Y|Z)` the mutual information and
conditional mutual information formed from it,

    `2 * I(C:D) ≤ I(A:B) + I(A:CD) + 3 * I(C:D|A) + I(C:D|B)`.

The quantum analogue of the Zhang–Yeung inequality (Zhang–Yeung 1998 for Shannon entropy), open for von
Neumann entropy. -/
theorem main (ρ : Matrix (A × B × C × D) (A × B × C × D) ℂ)
    (hherm : ρ.IsHermitian) (hpsd : ∀ i, 0 ≤ hherm.eigenvalues i) (htr : ρ.trace = 1) :
    -- abbreviations: SA = S(A), SAB = S(AB), SCD = S(CD), SACD = S(ACD), ...  (marginals above)
    2 * ((vnEntropy (ptraceC ρ) (ptraceC_isHermitian ρ hherm))
          + (vnEntropy (ptraceD ρ) (ptraceD_isHermitian ρ hherm))
          - (vnEntropy (ptraceCD ρ) (ptraceCD_isHermitian ρ hherm)))
      ≤
    -- I(A:B)
    ((vnEntropy (ptraceA ρ) (ptraceA_isHermitian ρ hherm))
      + (vnEntropy (ptraceB ρ) (ptraceB_isHermitian ρ hherm))
      - (vnEntropy (ptraceAB ρ) (ptraceAB_isHermitian ρ hherm)))
    -- I(A:CD)
    + ((vnEntropy (ptraceA ρ) (ptraceA_isHermitian ρ hherm))
      + (vnEntropy (ptraceCD ρ) (ptraceCD_isHermitian ρ hherm))
      - (vnEntropy (ptraceACD ρ) (ptraceACD_isHermitian ρ hherm)))
    -- 3 * I(C:D|A)
    + 3 * ((vnEntropy (ptraceAC ρ) (ptraceAC_isHermitian ρ hherm))
      + (vnEntropy (ptraceAD ρ) (ptraceAD_isHermitian ρ hherm))
      - (vnEntropy (ptraceACD ρ) (ptraceACD_isHermitian ρ hherm))
      - (vnEntropy (ptraceA ρ) (ptraceA_isHermitian ρ hherm)))
    -- I(C:D|B)
    + ((vnEntropy (ptraceBC ρ) (ptraceBC_isHermitian ρ hherm))
      + (vnEntropy (ptraceBD ρ) (ptraceBD_isHermitian ρ hherm))
      - (vnEntropy (ptraceBCD ρ) (ptraceBCD_isHermitian ρ hherm))
      - (vnEntropy (ptraceB ρ) (ptraceB_isHermitian ρ hherm))) := by
  sorry

end

end OMA.Physics.quantum_zhang_yeung_inequality_von_neumann_entropy
