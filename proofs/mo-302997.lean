import OMAStatements.S_mo_302997
import Mathlib

namespace OMA.W218_302997

open scoped Matrix.Norms.Frobenius

lemma norm_le_sqrt {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S ∈ Matrix.rowStochastic ℝ (Fin d)) : ‖S‖ ≤ Real.sqrt d := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  apply Real.sqrt_le_sqrt
  have h1 : ∀ i j, ‖S i j‖ ^ (2:ℝ) ≤ S i j := by
    intro i j
    have h0 := Matrix.nonneg_of_mem_rowStochastic hS (i := i) (j := j)
    have h1 := Matrix.le_one_of_mem_rowStochastic hS (i := i) (j := j)
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    nlinarith
  calc ∑ i, ∑ j, ‖S i j‖ ^ (2:ℝ) ≤ ∑ i : Fin d, ∑ j, S i j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
    _ = ∑ i : Fin d, (1:ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact Matrix.sum_row_of_mem_rowStochastic hS i
    _ = d := by simp

lemma telescope {d : ℕ} (P Q : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    Q ^ n - P ^ n = ∑ k ∈ Finset.range n, Q ^ k * (Q - P) * P ^ (n - 1 - k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : Q ^ (n+1) - P ^ (n+1) = Q ^ n * (Q - P) + (Q ^ n - P ^ n) * P := by
      rw [pow_succ, pow_succ]; noncomm_ring
    rw [e, ih, Finset.sum_range_succ, Finset.sum_mul]
    have : ∀ k ∈ Finset.range n, Q ^ k * (Q - P) * P ^ (n - 1 - k) * P =
        Q ^ k * (Q - P) * P ^ (n + 1 - 1 - k) := by
      intro k hk
      have hk' := Finset.mem_range.1 hk
      rw [mul_assoc _ (P ^ _), ← pow_succ]
      congr 2
      omega
    rw [Finset.sum_congr rfl this]
    simp [add_comm]

end OMA.W218_302997

open scoped Matrix.Norms.Frobenius in
theorem OMA.solution : type_of% @OMA.S_mo_302997.main := by
  intro d n P Δ hP hQ
  set Q := P + Δ with hQdef
  have hΔ : Δ = Q - P := by rw [hQdef]; abel
  have hPn : ∀ m : ℕ, ‖P ^ m‖ ≤ Real.sqrt d := fun m =>
    OMA.W218_302997.norm_le_sqrt _ (pow_mem hP m)
  have hQn : ∀ m : ℕ, ‖Q ^ m‖ ≤ Real.sqrt d := fun m =>
    OMA.W218_302997.norm_le_sqrt _ (pow_mem hQ m)
  have hs : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hsq : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  apply le_min
  · rw [OMA.W218_302997.telescope P Q n, ← hΔ]
    calc ‖∑ k ∈ Finset.range n, Q ^ k * Δ * P ^ (n - 1 - k)‖
        ≤ ∑ k ∈ Finset.range n, ‖Q ^ k * Δ * P ^ (n - 1 - k)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, (d * ‖Δ‖ : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        calc ‖Q ^ k * Δ * P ^ (n - 1 - k)‖ ≤ ‖Q ^ k * Δ‖ * ‖P ^ (n - 1 - k)‖ :=
              Matrix.frobenius_norm_mul _ _
          _ ≤ (‖Q ^ k‖ * ‖Δ‖) * ‖P ^ (n - 1 - k)‖ :=
              mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
          _ ≤ (Real.sqrt d * ‖Δ‖) * Real.sqrt d := by
              apply mul_le_mul (mul_le_mul_of_nonneg_right (hQn k) (norm_nonneg _)) (hPn _)
                (norm_nonneg _) (mul_nonneg hsq (norm_nonneg _))
          _ = d * ‖Δ‖ := by rw [mul_comm, ← mul_assoc, hs]
      _ = n * d * ‖Δ‖ := by simp [mul_assoc]
  · calc ‖Q ^ n - P ^ n‖ ≤ ‖Q ^ n‖ + ‖P ^ n‖ := norm_sub_le _ _
      _ ≤ Real.sqrt d + Real.sqrt d := add_le_add (hQn n) (hPn n)
      _ = 2 * Real.sqrt d := by ring
