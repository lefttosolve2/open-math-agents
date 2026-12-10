import OMAStatements.S_mo_137237
import Mathlib
open Real

open OMA.S_mo_137237 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137237.main) := by
  intro h
  have hs := h 3 (by norm_num)
  have hq : expAtOrigin (3, 4) ∈ expAtOrigin '' {v : ℝ × ℝ | v.1 = 3} := ⟨(3, 4), rfl, rfl⟩
  rw [hs] at hq
  obtain ⟨_, _, hd⟩ := hq
  have h5 : sqrt ((3:ℝ) ^ 2 + 4 ^ 2) = 5 := by
    rw [show (3:ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num]; exact sqrt_sq (by norm_num)
  have h6 : sqrt ((2 * 3 : ℝ) ^ 2 + 0 ^ 2) = 6 := by
    rw [show (2 * 3 : ℝ) ^ 2 + 0 ^ 2 = 6 ^ 2 by norm_num]; exact sqrt_sq (by norm_num)
  simp only [expAtOrigin, hyperbolicDist, h5, h6] at hd
  have e1 : (1 : ℝ) * cosh 5 - 0 * (sinh 5 / 5 * 3) - 0 * (sinh 5 / 5 * 4)
      = cosh 5 := by ring
  have e2 : cosh 6 * cosh 5 - sinh 6 / 6 * (2 * 3) * (sinh 5 / 5 * 3)
      - sinh 6 / 6 * 0 * (sinh 5 / 5 * 4)
      = cosh 6 * cosh 5 - 3 / 5 * (sinh 6 * sinh 5) := by ring
  rw [e1, e2] at hd
  have c5 : 1 ≤ cosh 5 := one_le_cosh 5
  have s5 : 0 < sinh 5 := sinh_pos_iff.mpr (by norm_num)
  have s6 : 0 < sinh 6 := sinh_pos_iff.mpr (by norm_num)
  have l5 : sinh 5 < cosh 5 := sinh_lt_cosh 5
  have l6 : sinh 6 < cosh 6 := sinh_lt_cosh 6
  have c6 : 5 / 2 < cosh 6 := by
    rw [cosh_eq]
    have := add_one_le_exp (6 : ℝ)
    have := exp_pos (-6 : ℝ)
    linarith
  have hp : sinh 6 * sinh 5 ≤ cosh 6 * cosh 5 :=
    mul_le_mul l6.le l5.le s5.le (by linarith)
  have hy : cosh 5 < cosh 6 * cosh 5 - 3 / 5 * (sinh 6 * sinh 5) := by
    nlinarith
  have := arcosh_injOn (Set.mem_Ici.mpr c5) (Set.mem_Ici.mpr (by linarith)) hd
  linarith
