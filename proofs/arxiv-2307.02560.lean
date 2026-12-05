import OMAStatements.S_arxiv_2307_02560
import Mathlib

open OMA.S_arxiv_2307_02560 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2307_02560.main) := by
  intro h
  have hr : (1 : ℕ) < hilbertRing 1 ((2 : ℕ) : ℤ) - 1 := by decide
  obtain ⟨gamma, -, hl⟩ := h ℂ 1 2 1 (by norm_num) (by norm_num) (by norm_num) hr
  obtain ⟨he, hineq⟩ := hl.1
  have hnn : (0 : ℤ) ≤ ((2 : ℕ) : ℤ) + (gamma : ℤ) := by positivity
  simp only [hilbertRing] at hineq
  rw [if_pos hnn, show (1 - 3 : ℕ) = 0 from rfl, Finset.range_zero, Finset.sum_empty,
    Nat.choose_one_right] at hineq
  omega
