import OMAStatements.S_mse_3039412
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3039412.main := by
  rintro ⟨L, hL⟩
  have hL1 : Filter.Tendsto (fun n : ℕ => Real.sin ((n : ℝ) + 1)) Filter.atTop (nhds L) := by
    have h := (Filter.tendsto_add_atTop_iff_nat 1).mpr hL
    simpa [Nat.cast_add, Nat.cast_one] using h
  have s1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have s1' : Real.sin 1 ≠ 0 := s1.ne'
  set M := (L - L * Real.cos 1) / Real.sin 1 with hM
  have hcos : Filter.Tendsto (fun n : ℕ => Real.cos (n : ℝ)) Filter.atTop (nhds M) := by
    have h := (hL1.sub (hL.mul_const (Real.cos 1))).div_const (Real.sin 1)
    refine h.congr (fun n => ?_)
    rw [Real.sin_add]
    first | (field_simp; ring) | field_simp
  have hcos1 : Filter.Tendsto (fun n : ℕ => Real.cos ((n : ℝ) + 1)) Filter.atTop (nhds M) := by
    have h := (Filter.tendsto_add_atTop_iff_nat 1).mpr hcos
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hcos1' : Filter.Tendsto (fun n : ℕ => Real.cos ((n : ℝ) + 1)) Filter.atTop
      (nhds (M * Real.cos 1 - L * Real.sin 1)) := by
    have h := (hcos.mul_const (Real.cos 1)).sub (hL.mul_const (Real.sin 1))
    refine h.congr (fun n => ?_)
    rw [Real.cos_add]
  have e1 : M = M * Real.cos 1 - L * Real.sin 1 := tendsto_nhds_unique hcos1 hcos1'
  have hpy : Filter.Tendsto (fun n : ℕ => Real.sin n ^ 2 + Real.cos n ^ 2) Filter.atTop
      (nhds (L ^ 2 + M ^ 2)) := (hL.pow 2).add (hcos.pow 2)
  have hone : Filter.Tendsto (fun n : ℕ => Real.sin n ^ 2 + Real.cos n ^ 2) Filter.atTop (nhds 1) := by
    simp only [Real.sin_sq_add_cos_sq]
    exact tendsto_const_nhds
  have e2 : L ^ 2 + M ^ 2 = 1 := tendsto_nhds_unique hpy hone
  have e3 : M * Real.sin 1 = L - L * Real.cos 1 := by
    rw [hM, div_mul_cancel₀ _ s1']
  have hpos : 0 < (1 - Real.cos 1) ^ 2 + Real.sin 1 ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos s1 2)
  have hL0 : L * ((1 - Real.cos 1) ^ 2 + Real.sin 1 ^ 2) = 0 := by
    linear_combination Real.sin 1 * e1 - (1 - Real.cos 1) * e3
  have hLz : L = 0 := by
    rcases mul_eq_zero.mp hL0 with h | h
    · exact h
    · exact absurd h hpos.ne'
  have hMs : M * Real.sin 1 = 0 := by
    rw [e3, hLz]
    ring
  have hMz : M = 0 := by
    rcases mul_eq_zero.mp hMs with h | h
    · exact h
    · exact absurd h s1'
  rw [hLz, hMz] at e2
  norm_num at e2
