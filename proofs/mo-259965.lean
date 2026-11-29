import OMAStatements.S_mo_259965
import Mathlib

open Matrix Finset
open scoped Matrix.Norms.L2Operator

private theorem op_le_frobenius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ≤ Real.sqrt (∑ i, ∑ j, A i j ^ 2) := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  let y : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm (A *ᵥ x)
  change ‖y‖ ≤ Real.sqrt (∑ i, ∑ j, A i j ^ 2) * ‖x‖
  have hy : ‖y‖ ^ 2 ≤ (∑ i, ∑ j, A i j ^ 2) * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq y, EuclideanSpace.norm_sq_eq x, Finset.sum_mul]
    simp only [Real.norm_eq_abs, sq_abs]
    apply sum_le_sum
    intro i _
    exact sum_mul_sq_le_sq_mul_sq univ (A i) (fun j => x j)
  have hn : 0 ≤ (∑ i, ∑ j, A i j ^ 2) := by positivity
  have hp := Real.sq_sqrt hn
  have hprod : 0 ≤ Real.sqrt (∑ i, ∑ j, A i j ^ 2) * ‖x‖ := by positivity
  rw [← hp, ← mul_pow] at hy
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hprod hy

theorem OMA.solution : type_of% @OMA.S_mo_259965.main := by
  intro n N _
  dsimp
  let S : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (N + Nᵀ)
  let T : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (N - Nᵀ)
  change ‖S‖ ≤ ‖N‖ ∧ ‖N‖ ≤ ‖S‖ + Real.sqrt (-(T*T).trace)
  have htr : ‖Nᵀ‖ = ‖N‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose N
  constructor
  · unfold S
    rw [norm_smul]
    calc
      ‖(1/2 : ℝ)‖ * ‖N + Nᵀ‖ ≤ ‖(1/2 : ℝ)‖ * (‖N‖ + ‖Nᵀ‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      _ = ‖N‖ := by rw [htr]; norm_num [Real.norm_eq_abs]; ring
  · have he : N = S + T := by
      ext i j
      simp [S,T]
      ring
    have hskew i j : T j i = -T i j := by
      simp [T]
      ring
    have homega : -(T*T).trace = ∑ i, ∑ j, T i j ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [hskew i j]
      ring
    calc
      ‖N‖ = ‖S+T‖ := congrArg norm he
      _ ≤ ‖S‖ + ‖T‖ := norm_add_le _ _
      _ ≤ _ := by rw [homega]; exact add_le_add_right (op_le_frobenius T) _
