import OMAReductions.R_mo_193713_R1
import Mathlib

/-! Each term is bounded by `(v i - v j) ^ 2 ≤ 2 * v i ^ 2 + 2 * v j ^ 2` times `L i j ≥ 0`. By symmetry
of `L` the two resulting double sums coincide, and each equals `∑ i, v i ^ 2 * ∑ j, L i j`, which
the row-sum bound controls by `D * ∑ i, v i ^ 2`. -/

theorem OMA.solution : OMA.R_mo_193713_R1.H2 := by
  intro n L D v hL hsym hrow
  have h1 : ∀ i j, L i j * (v i - v j) ^ 2 ≤ 2 * (L i j * v i ^ 2) + 2 * (L i j * v j ^ 2) := by
    intro i j
    nlinarith [mul_nonneg (hL i j) (sq_nonneg (v i + v j))]
  have hS1 : ∑ i, ∑ j, L i j * v i ^ 2 ≤ D * ∑ i, v i ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
  have hS2 : ∑ i, ∑ j, L i j * v j ^ 2 = ∑ i, ∑ j, L i j * v i ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hsym]
  calc ∑ i, ∑ j, L i j * (v i - v j) ^ 2
      ≤ ∑ i, ∑ j, (2 * (L i j * v i ^ 2) + 2 * (L i j * v j ^ 2)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
    _ = 2 * ∑ i, ∑ j, L i j * v i ^ 2 + 2 * ∑ i, ∑ j, L i j * v j ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 4 * D * ∑ i, v i ^ 2 := by
        rw [hS2]
        linarith [hS1]
