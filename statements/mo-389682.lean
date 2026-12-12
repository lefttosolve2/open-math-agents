import Mathlib.Analysis.Matrix.Spectrum

/-!
# A finite-size leading spectral gap law for Bernoulli Gram matrices

Source: https://mathoverflow.net/questions/389682
Credit: user178533 (question), @siddsg7 (finite-size estimate).
Method: a rank-one instance of the Hoffman–Wielandt inequality.
The leading gap interpretation also appears in @accorneroluca's
fixed-aspect-ratio discussion on the project board.

Take spectral gap to mean the largest minus the second largest
eigenvalue, counting multiplicity. The answer on MathOverflow uses
a different convention, the smallest eigenvalue. Here A is uncentered.
For M = m+2 rows, n columns, G = gap(AAᵀ), the estimate is

  E[(G − Mn p²)²] ≤ 2Mn [p(1−p) + (M−1)p²(1−p²)].

This gives a tail bound at every threshold and allows arbitrary aspect
ratios. For instance G/(Mn p²) concentrates at one for fixed p > 0
as n grows, uniformly over M ≥ 2. There is no assertion of a limiting
fluctuation distribution. The law is expressed on a finite sample space
(e.g. all binary matrices). Only joint all-ones probabilities on at most
four distinct entries are needed, so four-wise independence suffices.
-/

namespace OMA.S_mo_389682
open Matrix Finset
noncomputable section
variable {m n : ℕ}

def gap (A : Matrix (Fin (m+2)) (Fin n) ℝ) : ℝ :=
  let h := Matrix.isHermitian_mul_conjTranspose_self A
  h.eigenvalues₀ ⟨0, by simp⟩ - h.eigenvalues₀ ⟨1, by simp⟩

def Claim : Prop :=
  ∀ (m n : ℕ) (Ω : Type) [Fintype Ω] (w : Ω → ℝ)
    (A : Ω → Matrix (Fin (m+2)) (Fin n) ℝ) (p : ℝ),
  0 ≤ p → p ≤ 1 → (∀ ω, 0 ≤ w ω) → (∑ ω, w ω) = 1 →
  (∀ ω i j, A ω i j = 0 ∨ A ω i j = 1) →
  (∀ s : Finset (Fin (m+2) × Fin n), s.card ≤ 4 →
    (∑ ω, w ω * ∏ x ∈ s, A ω x.1 x.2) = p ^ s.card) →
  let M : ℝ := m+2
  let err := fun ω => gap (A ω) - M * n * p^2
  let bound := 2*M*n*(p*(1-p)+(M-1)*p^2*(1-p^2))
  (∑ ω, w ω * (err ω)^2) ≤ bound ∧
  ∀ t : ℝ, 0 < t → t^2 * (∑ ω with t ≤ |err ω|, w ω) ≤ bound
end

theorem main : Claim := by
  sorry
end OMA.S_mo_389682
