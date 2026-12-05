import OMAStatements.S_mo_83889
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83889.main) := by
  intro h
  have h1 := h 0 0 (by simp)
  have h2 : HasSum (fun n : ℕ => OMA.S_mo_83889.L n 0 * (0 : ℝ) ^ n)
      (OMA.S_mo_83889.L 0 0 * (0 : ℝ) ^ 0) := by
    apply hasSum_single (f := fun n : ℕ => OMA.S_mo_83889.L n 0 * (0 : ℝ) ^ n) 0
    intro n hn
    simp [hn]
  have h3 := h1.unique h2
  simp [OMA.S_mo_83889.L] at h3
  norm_num at h3
