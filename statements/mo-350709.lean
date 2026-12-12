import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic

/-!
# Spectral tests for overlaps under hyperplane compression

Source: https://mathoverflow.net/questions/350709
Credit: Dmitry (question), @siddsg7 (resolvent tests). The residual
along the normal was also noted by @manolosake on the problem board.
Background: Denton, Parke, Tao and Zhang, arXiv:1908.03795.

Take ambient dimension n+1, eigenvalues a of the diagonal matrix and
b of the compression to the perpendicular space of the unit normal w.
The coordinates v j i are the requested signed overlaps. Use any
orthonormal compressed eigenbasis. The hypotheses state orthonormality,
completeness with w and P A vⱼ = bⱼ vⱼ, since P vⱼ = vⱼ.

For every real t outside both spectra set fᵢ = 1/(t−aᵢ), gⱼ = 1/(t−bⱼ),
D = ∑ fᵢ − ∑ gⱼ. Two constraints eliminate w completely. First, for
each i the squared overlaps rⱼ = vⱼᵢ² obey a linear equation
  fᵢ² − ∑ gⱼ² rⱼ = (2 fᵢ − D) (fᵢ − ∑ gⱼ rⱼ).
Second, every pair of different rows satisfies a signed cross test.
Both follow from a rank-one resolvent difference. They require no
nonzero gaps between the two spectra and allow multiplicities and
zero eigenvalues. The index order is immaterial.
-/
namespace OMA.S_mo_350709

def Claim : Prop :=
  ∀ (n : ℕ) (a w : Fin (n+1) → ℝ) (b : Fin n → ℝ) (v : Fin n → Fin (n+1) → ℝ),
    (∑ i, w i ^ 2) = 1 →
    (∀ j, ∑ i, w i * v j i = 0) →
    (∀ j l, ∑ k, v j k * v l k = if j = l then 1 else 0) →
    (∀ i k, w i * w k + (∑ j, v j i * v j k) = if i = k then 1 else 0) →
    (∀ j i, a i * v j i - w i * (∑ k, w k * (a k * v j k)) = b j * v j i) →
    ∀ t : ℝ, (∀ i, t ≠ a i) → (∀ j, t ≠ b j) →
    let f := fun i => (t - a i)⁻¹
    let g := fun j => (t - b j)⁻¹
    let D := (∑ i, f i) - ∑ j, g j
    let R := fun i => f i - ∑ j, g j * (v j i)^2
    ∀ i, (f i)^2 - (∑ j, (g j)^2 * (v j i)^2) = (2 * f i - D) * R i ∧
      ∀ k, i ≠ k → (∑ j, g j * v j i * v j k)^2 = R i * R k

theorem main : Claim := by
  sorry
end OMA.S_mo_350709
