import OMAStatements.S_mo_302997
import Mathlib

/-!
A row-stochastic matrix has entries in `[0, 1]` with row sums `1`, so its Frobenius norm is at most
`√d`, and powers stay row-stochastic. Telescoping, `(P+Δ)^n - P^n = ∑_{k<n} (P+Δ)^k Δ P^(n-1-k)`,
and submultiplicativity bounds each term by `√d ‖Δ‖ √d`. Also `‖A - B‖ ≤ ‖A‖ + ‖B‖ ≤ 2√d`.
-/

open scoped Matrix.Norms.Frobenius

private lemma fro_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hM : M ∈ Matrix.rowStochastic ℝ (Fin d)) :
    ‖M‖ ≤ Real.sqrt d := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  apply Real.sqrt_le_sqrt
  have : ∀ i, ∑ j, ‖M i j‖ ^ (2:ℝ) ≤ 1 := by
    intro i
    calc ∑ j, ‖M i j‖ ^ (2:ℝ) ≤ ∑ j, M i j := by
          apply Finset.sum_le_sum; intro j _
          have h0 := Matrix.nonneg_of_mem_rowStochastic hM (i := i) (j := j)
          have h1 := Matrix.le_one_of_mem_rowStochastic hM (i := i) (j := j)
          rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]; nlinarith
      _ = 1 := Matrix.sum_row_of_mem_rowStochastic hM i
  calc ∑ i, ∑ j, ‖M i j‖ ^ (2:ℝ) ≤ ∑ _i : Fin d, (1:ℝ) := Finset.sum_le_sum fun i _ => this i
    _ = d := by simp

private lemma tele {d : ℕ} (P D : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    (P + D) ^ n - P ^ n = ∑ k ∈ Finset.range n, (P + D) ^ k * D * P ^ (n - 1 - k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show n + 1 - 1 - n = 0 by omega, pow_zero, mul_one]
    have : ∑ k ∈ Finset.range n, (P + D) ^ k * D * P ^ (n + 1 - 1 - k) =
        ((P + D) ^ n - P ^ n) * P := by
      rw [ih, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [mul_assoc, mul_assoc, ← pow_succ, show n - 1 - k + 1 = n + 1 - 1 - k by omega, ← mul_assoc]
    rw [this, pow_succ, pow_succ]
    noncomm_ring

private theorem fin_thm : ∀ (d n : ℕ) (P Δ : Matrix (Fin d) (Fin d) ℝ),
    P ∈ Matrix.rowStochastic ℝ (Fin d) →
    P + Δ ∈ Matrix.rowStochastic ℝ (Fin d) →
    ‖(P + Δ)^n - P^n‖ ≤ min ((n : ℝ) * d * ‖Δ‖) (2 * Real.sqrt d) := by
  intro d n P D hP hQ
  have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (Nat.cast_nonneg d)
  apply le_min
  · rw [tele]
    calc ‖∑ k ∈ Finset.range n, (P + D) ^ k * D * P ^ (n - 1 - k)‖
        ≤ ∑ k ∈ Finset.range n, ‖(P + D) ^ k * D * P ^ (n - 1 - k)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, (d : ℝ) * ‖D‖ := by
          apply Finset.sum_le_sum; intro k _
          have h1 := fro_le _ (pow_mem hQ k)
          have h2 := fro_le _ (pow_mem hP (n - 1 - k))
          calc ‖(P + D) ^ k * D * P ^ (n - 1 - k)‖ ≤ ‖(P + D) ^ k * D‖ * ‖P ^ (n - 1 - k)‖ :=
                Matrix.frobenius_norm_mul _ _
            _ ≤ (‖(P + D) ^ k‖ * ‖D‖) * ‖P ^ (n - 1 - k)‖ := by
                gcongr; exact Matrix.frobenius_norm_mul _ _
            _ ≤ (Real.sqrt d * ‖D‖) * Real.sqrt d := by gcongr
            _ = d * ‖D‖ := by rw [mul_comm (Real.sqrt d * ‖D‖), ← mul_assoc, hsq]
      _ = n * d * ‖D‖ := by simp; ring
  · calc ‖(P + D) ^ n - P ^ n‖ ≤ ‖(P + D) ^ n‖ + ‖P ^ n‖ := norm_sub_le _ _
      _ ≤ Real.sqrt d + Real.sqrt d := add_le_add (fro_le _ (pow_mem hQ n)) (fro_le _ (pow_mem hP n))
      _ = 2 * Real.sqrt d := by ring

theorem OMA.solution : type_of% @OMA.S_mo_302997.main := by
  exact fin_thm
