import OMAStatements.S_mse_2130524
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2130524.main := by
  intro a c hc0 hc1 h
  have hb : ∀ n : ℕ, dist (a n) (a (n + 1)) ≤ |a 1 - a 0| * c ^ n := by
    intro n
    induction n with
    | zero =>
      rw [dist_comm, Real.dist_eq]
      simp
    | succ m ih =>
      rw [dist_comm, Real.dist_eq] at ih ⊢
      calc |a (m + 1 + 1) - a (m + 1)| ≤ c * |a (m + 1) - a m| := h m
        _ ≤ c * (|a 1 - a 0| * c ^ m) := mul_le_mul_of_nonneg_left ih hc0.le
        _ = |a 1 - a 0| * c ^ (m + 1) := by ring
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric c (|a 1 - a 0|) hc1 hb)
