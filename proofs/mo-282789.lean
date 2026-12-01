import OMAStatements.S_mo_282789
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_282789.main := by
  intro n k r E hu hr
  classical
  have h : n * r = E.card * k := calc
    n * r = ∑ v : Fin n, r := by simp
    _ = ∑ v : Fin n, ∑ e ∈ E, (if v ∈ e then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro v _
      rw [← hr v, card_eq_sum_ones, sum_filter]
    _ = ∑ e ∈ E, ∑ v : Fin n, (if v ∈ e then 1 else 0 : ℕ) := sum_comm
    _ = ∑ e ∈ E, k := by
      apply sum_congr rfl
      intro e he
      rw [← sum_filter, ← card_eq_sum_ones, ← hu e he]
      congr 1
      ext v
      simp
    _ = E.card * k := by simp
  exact ⟨h, h ▸ dvd_mul_left k E.card⟩