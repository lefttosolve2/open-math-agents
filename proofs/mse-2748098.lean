import OMAStatements.S_mse_2748098
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2748098.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have conv : ∀ (N : ℕ) (f : ℕ → ℕ), ∑ k ∈ Finset.Icc 1 N, f k = ∑ i ∈ Finset.range N, f (i + 1) := by
    intro N f
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
  rw [conv, show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show m + 1 - 1 = m by omega]
  have hr := Finset.sum_range_reflect (fun j => (2 * m + 1).choose j) (m + 1)
  beta_reduce at hr
  rw [← Nat.sum_range_choose_halfway m, ← hr]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  show (2 * m + 1).choose (m + 1 - (i + 1)) = (2 * m + 1).choose (m + 1 - 1 - i)
  congr 1
  omega
