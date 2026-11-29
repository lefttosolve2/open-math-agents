import OMAStatements.S_mo_182446
import Mathlib

open OMA.S_mo_182446

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182446.main) := by
  intro h
  let p : ℕ → ℝ := fun k => if k = 2 then 1 else 0
  have hp1 : ∀ k, 0 ≤ p k ∧ p k ≤ 1 := fun k => by dsimp [p]; split_ifs <;> norm_num
  have hp2 : ∑ k ∈ Finset.range (2 + 1), p k = 1 := by
    simp [Finset.sum_range_succ, p]
  have hp0 : p 0 = 0 := by simp [p]
  have hconv := h 2 p 1 1 1 3 hp1 hp2 hp0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega)
  have hmem1 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hmem2 : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hineq := hconv.2 hmem1 hmem2 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hg (x : ℝ) : g 2 p x = x ^ 2 := by
    simp [g, Finset.sum_range_succ, p]
  have hgd (x : ℝ) : gd 2 p x = 2 * x := by
    simp [gd, Finset.sum_range_succ, p]
  have hf0 : f 2 p 1 1 1 3 0 = 1 / 2 := by
    simp [f, f1, hg, hgd]; norm_num
  have hf14 : f 2 p 1 1 1 3 (1 / 4) = 71 / 128 := by
    simp [f, f1, hg, hgd]; norm_num
  have hf18 : f 2 p 1 1 1 3 (1 / 8) = 541 / 1024 := by
    simp [f, f1, hg, hgd]; norm_num
  have hmid : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 / 4 : ℝ) = 1 / 8 := by norm_num
  rw [hmid, hf18, hf0, hf14] at hineq
  norm_num at hineq
