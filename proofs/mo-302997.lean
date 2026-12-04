import OMAStatements.S_mo_302997
import Mathlib

open scoped Matrix.Norms.Frobenius

private lemma stochastic_norm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A ∈ Matrix.rowStochastic ℝ (Fin d)) : ‖A‖ ≤ Real.sqrt d := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, A i j := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have h₀ : 0 ≤ A i j := Matrix.nonneg_of_mem_rowStochastic hA
      have h₁ : A i j ≤ 1 := Matrix.le_one_of_mem_rowStochastic hA
      rw [Real.norm_of_nonneg h₀, Real.rpow_two, pow_two]
      exact mul_le_of_le_one_right h₀ h₁
    _ = _ := by simp [Matrix.sum_row_of_mem_rowStochastic hA]

private lemma telescope {R : Type*} [Ring R] (A B : R) (n : ℕ) :
    A^n - B^n = ∑ i ∈ Finset.range n, A^i * (A-B) * B^(n-(i+1)) := by
  let f (i : ℕ) := A^i * B^(n-i)
  calc
    _ = f n - f 0 := by simp [f]
    _ = -(∑ i ∈ Finset.range n, (f i - f (i+1))) := by
      rw [Finset.sum_range_sub', neg_sub]
    _ = ∑ i ∈ Finset.range n, (f (i+1) - f i) := by
      rw [← Finset.sum_neg_distrib]
      simp only [neg_sub]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have hd : n-i = n-(i+1)+1 := by
        have := Finset.mem_range.mp hi
        omega
      dsimp [f]
      rw [hd, pow_succ A, pow_succ' B]
      noncomm_ring

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_302997.main := by
  intro d n P Δ hP hQ
  let Q := P + Δ
  have hA (k : ℕ) : ‖Q^k‖ ≤ Real.sqrt d := stochastic_norm (pow_mem hQ k)
  have hB (k : ℕ) : ‖P^k‖ ≤ Real.sqrt d := stochastic_norm (pow_mem hP k)
  apply le_min
  · change ‖Q^n - P^n‖ ≤ _
    rw [telescope Q P n, show Q - P = Δ by simp [Q]]
    calc
      _ ≤ ∑ i ∈ Finset.range n, ‖Q^i * Δ * P^(n-(i+1))‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range n, (d : ℝ) * ‖Δ‖ := by
        apply Finset.sum_le_sum
        intro i _
        calc
          _ ≤ ‖Q^i‖ * ‖Δ‖ * ‖P^(n-(i+1))‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ Real.sqrt d * ‖Δ‖ * Real.sqrt d :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hA i) (norm_nonneg Δ))
              (hB _) (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg Δ))
          _ = _ := by
            rw [mul_right_comm, ← pow_two, Real.sq_sqrt (by positivity)]
      _ = _ := by simp [nsmul_eq_mul, mul_assoc]
  · calc
      _ ≤ ‖Q^n‖ + ‖P^n‖ := norm_sub_le _ _
      _ ≤ _ := by linarith [hA n, hB n]
