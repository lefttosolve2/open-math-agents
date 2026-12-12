import OMAStatements.S_mse_1358798
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1358798.main := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h2 : ∑ i ∈ Finset.range (N + 1), 1 / (((N + 1 : ℕ) : ℝ) + i + 1) = ∑ i ∈ Finset.range (N + 1), 1 / ((N : ℝ) + ((i + 1 : ℕ) : ℝ) + 1) :=
      Finset.sum_congr rfl (fun i _ => by push_cast; ring_nf)
    have h3 := Finset.sum_range_succ' (fun j : ℕ => 1 / ((N : ℝ) + j + 1)) (N + 1)
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at h3
    rw [h2]
    have p1 : (-1 : ℝ) ^ (2 * N) = 1 := by rw [pow_mul]; norm_num
    have p2 : (-1 : ℝ) ^ (2 * N + 1) = -1 := by rw [pow_succ, p1]; norm_num
    rw [p1, p2]
    have e : 1 / ((N : ℝ) + ((N : ℕ) : ℝ) + 1) + 1 / ((N : ℝ) + ((N + 1 : ℕ) : ℝ) + 1) - 1 / ((N : ℝ) + ((0 : ℕ) : ℝ) + 1)
        = 1 / (((2 * N : ℕ) : ℝ) + 1) + -1 / (((2 * N + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      field_simp
      ring
    linarith
