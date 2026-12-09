import OMAStatements.S_mo_514052

-- Reduction mo-514052.R1 of A Laplacian interpretation of the Descartes quadratic form
-- Credit: @thomaskuijv
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction mo-514052.R1 of A Laplacian interpretation of the Descartes quadratic form

The target is a conjunction. `H2` is its first conjunct: the curvature vector annihilates the
inverse of the weighted matrix `W i j = (r i ^ 2 + r j ^ 2 - d(i,j) ^ 2) / (2 * r i * r j)` whenever
that matrix is invertible, for arbitrary centre data. `H1` is the second conjunct in curvature
form: four circles that are pairwise externally tangent satisfy `(∑ k) ^ 2 = 2 * ∑ k ^ 2`.

`H1` is the classical Descartes relation, a theorem about the centres; `H2` is linear algebra
about `W`. They are independent, and `conj2_of_H1` below carries `H1` from the sum form to the
matrix form `k ᵀ (L K4 - 2 • 1) k = 0` that the target states.

Why `H2` is the shape it is: `degree W - laplacian W = W`, and `W = Di * Gm * Di` with
`Di = diagonal (r ⁻¹)` and `Gm i j = (r i ^ 2 + r j ^ 2 - d(i,j) ^ 2) / 2`. `Gm` factors as
`Gm = Hm * Ks * Hmᵀ`, where the columns of `Hm` are `x`, `y`, `1` and `|c|^2 - r^2`, and
`Ks = !![1,0,0,0; 0,1,0,0; 0,0,0,-1/2; 0,0,-1/2,0]`. The third column of `Hm` is the all-ones
vector, so `1 = Hm *ᵥ e3`, and `(Ks⁻¹) 2 2 = 0`, hence `1 ᵀ Gm⁻¹ 1 = e3 ᵀ Ks⁻¹ e3 = 0`. Since the
curvature vector is `k = Di *ᵥ 1`, that gives `k ᵀ W⁻¹ k = 1 ᵀ Gm⁻¹ 1 = 0` for arbitrary centres.
-/

open Matrix

namespace OMA.R_mo_514052_R1

open OMA.S_mo_514052

/-- Descartes' quadratic relation in curvature form: four circles that are pairwise externally
tangent satisfy `(∑ k) ^ 2 = 2 * ∑ k ^ 2` for the curvatures `k i = (r i)⁻¹`. -/
def H1 : Prop :=
  ∀ (x y r : Fin 4 → ℝ), (∀ i, 0 < r i) →
    (∀ i j, i ≠ j → (x i - x j) ^ 2 + (y i - y j) ^ 2 = (r i + r j) ^ 2) →
    (∑ i, (r i)⁻¹) ^ 2 = 2 * ∑ i, ((r i)⁻¹) ^ 2

/-- The weighted matrix of the question annihilates the curvature vector through its inverse, for
arbitrary centres, as long as it is invertible. -/
def H2 : Prop :=
  ∀ (x y r : Fin 4 → ℝ), (∀ i, 0 < r i) → (weight x y r).det ≠ 0 →
    dotProduct (curvature r)
      ((degree (weight x y r) - laplacian (weight x y r))⁻¹ *ᵥ curvature r) = 0

lemma conj2_of_H1 (h1 : H1) (x y r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i)
    (htan : ∀ i j, i ≠ j → (x i - x j) ^ 2 + (y i - y j) ^ 2 = (r i + r j) ^ 2) :
    dotProduct (curvature r) ((completeLaplacian - (2 : ℝ) • (1 : Mat)) *ᵥ curvature r)
      = 0 := by
  have hS : (∑ i, (r i)⁻¹) ^ 2 = 2 * ∑ i, ((r i)⁻¹) ^ 2 := h1 x y r hr htan
  have hM : ∀ i j, (completeLaplacian - (2 : ℝ) • (1 : Mat)) i j = if i = j then 1 else -1 := by
    intro i j
    by_cases h : i = j <;>
      simp [completeLaplacian, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, h] <;>
      norm_num
  have hcomp : ∀ i, ((completeLaplacian - (2 : ℝ) • (1 : Mat)) *ᵥ curvature r) i
      = 2 * curvature r i - ∑ j, curvature r j := by
    intro i
    simp only [Matrix.mulVec, dotProduct, hM, curvature]
    fin_cases i <;> simp [Fin.sum_univ_four] <;> ring
  simp only [dotProduct, hcomp, curvature, Fin.sum_univ_four] at hS ⊢
  nlinarith [hS]

theorem main : H1 → H2 → type_of% @OMA.S_mo_514052.main := by
  intro h1 h2 x y r hr
  exact ⟨h2 x y r hr, fun htan => conj2_of_H1 h1 x y r hr htan⟩

end OMA.R_mo_514052_R1
