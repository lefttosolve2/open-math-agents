import OMAReductions.R_mo_193713_R1
import Mathlib

/-!
# Proof of MathOverflow 193713 reduction step R1.H2

For any symmetric nonnegative weighted adjacency matrix `L : Fin n → Fin n → ℝ`
with row sums bounded by `D`, the weighted graph Laplacian quadratic form
`∑ i j, L i j * (v i - v j)^2` is at most `4 * D * ∑ i, (v i)^2`,
by `(v i - v j)^2 ≤ 2 (v i)^2 + 2 (v j)^2` and symmetry `L i j = L j i`.
-/

theorem OMA.solution : OMA.R_mo_193713_R1.H2 := by
  intro n L D v hnonneg hsymm hdeg
  have hterm : ∀ i j : Fin n, L i j * (v i - v j) ^ 2 ≤
      2 * (L i j * (v i) ^ 2) + 2 * (L j i * (v j) ^ 2) := by
    intro i j
    rw [hsymm j i]
    have hsq : (v i - v j) ^ 2 ≤ 2 * (v i) ^ 2 + 2 * (v j) ^ 2 := by
      nlinarith [sq_nonneg (v i + v j)]
    have hmul := mul_le_mul_of_nonneg_left hsq (hnonneg i j)
    linarith
  have h1 : (∑ i : Fin n, ∑ j : Fin n, L i j * (v i) ^ 2) =
      ∑ i : Fin n, (v i) ^ 2 * (∑ j : Fin n, L i j) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h2 : (∑ i : Fin n, ∑ j : Fin n, L j i * (v j) ^ 2) =
      ∑ j : Fin n, (v j) ^ 2 * (∑ i : Fin n, L j i) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsum1 : (∑ i : Fin n, (v i) ^ 2 * (∑ j : Fin n, L i j)) ≤
      ∑ i : Fin n, (v i) ^ 2 * D := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (hdeg i) (sq_nonneg _)
  have hsum2 : (∑ j : Fin n, (v j) ^ 2 * (∑ i : Fin n, L j i)) ≤
      ∑ j : Fin n, (v j) ^ 2 * D := by
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_left (hdeg j) (sq_nonneg _)
  calc ∑ i : Fin n, ∑ j : Fin n, L i j * (v i - v j) ^ 2
      ≤ ∑ i : Fin n, ∑ j : Fin n, (2 * (L i j * (v i) ^ 2) + 2 * (L j i * (v j) ^ 2)) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        exact hterm i j
    _ = 2 * (∑ i : Fin n, ∑ j : Fin n, L i j * (v i) ^ 2) +
        2 * (∑ i : Fin n, ∑ j : Fin n, L j i * (v j) ^ 2) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 2 * (∑ i : Fin n, (v i) ^ 2 * (∑ j : Fin n, L i j)) +
        2 * (∑ j : Fin n, (v j) ^ 2 * (∑ i : Fin n, L j i)) := by
        rw [h1, h2]
    _ ≤ 2 * (∑ i : Fin n, (v i) ^ 2 * D) + 2 * (∑ j : Fin n, (v j) ^ 2 * D) := by
        linarith
    _ = 4 * D * ∑ i : Fin n, (v i) ^ 2 := by
        simp only [← Finset.sum_mul]
        ring
