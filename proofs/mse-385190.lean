import OMAStatements.S_mse_385190
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_385190.main := by
  intro l t hl0 hl1 ht
  have hs : ∑ τ ∈ Finset.Icc 1 t, l ^ (t - τ) = ∑ i ∈ Finset.range t, l ^ i := by
    apply Finset.sum_nbij' (fun τ => t - τ) (fun i => t - i)
    all_goals
      intro a ha
      try simp only [Finset.mem_Icc, Finset.mem_range] at ha ⊢
      try (first | rfl | omega)
  rw [hs, geom_sum_eq hl1.ne]
  have h1 : l ^ t < 1 := pow_lt_one₀ hl0.le hl1 (by omega)
  have h3 : l ^ t - 1 ≠ 0 := (by linarith : l ^ t - 1 < 0).ne
  have h4 : 1 - l ^ t ≠ 0 := (by linarith : 0 < 1 - l ^ t).ne'
  rw [one_div_div, div_eq_div_iff h3 h4]
  ring
