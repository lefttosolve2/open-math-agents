import OMAStatements.S_mo_225395
import Mathlib

open OMA.S_mo_225395

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225395.main) := by
  intro h
  obtain ⟨N, hN⟩ := h (1 / 2) (1 / 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hm8 : 8 ≤ 2 * N + 8 := by omega
  obtain ⟨T, -, -, hT⟩ := hN (2 * N + 8) (by omega) hm8 ⟨N + 4, by ring⟩
  dsimp only at hT
  obtain ⟨-, hT⟩ := hT
  unfold tailRowsDistinct at hT
  set m : ℕ := 2 * N + 8 with hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hfl : ⌊(1 / (2 * (m : ℝ))) * (m : ℝ)⌋₊ = 0 := by
    rw [Nat.floor_eq_zero]
    rw [show (1 / (2 * (m : ℝ))) * (m : ℝ) = 1 / 2 by field_simp]
    norm_num
  have hβ1 : (0 : ℝ) < 1 / (2 * (m : ℝ)) := by positivity
  have hβ2 : 1 / (2 * (m : ℝ)) < 1 / 2 := by
    have : (1 : ℝ) < m := by
      have : (8 : ℝ) ≤ m := by exact_mod_cast hm8
      linarith
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hpos : 0 < m := by omega
  have key := hT (1 / (2 * (m : ℝ))) hβ1 hβ2 (fun _ => ⟨0, hpos⟩) (fun _ => ⟨0, hpos⟩)
    (fun a _ _ => absurd (lt_of_lt_of_eq a.2 hfl) (Nat.not_lt_zero _))
    (fun a _ _ => absurd (lt_of_lt_of_eq a.2 hfl) (Nat.not_lt_zero _))
    (fun a => absurd (lt_of_lt_of_eq a.2 hfl) (Nat.not_lt_zero _))
    (fun a => absurd (lt_of_lt_of_eq a.2 hfl) (Nat.not_lt_zero _))
  exact key.1 (fun a => absurd (lt_of_lt_of_eq a.2 hfl) (Nat.not_lt_zero _))
