import OMAStatements.S_mo_185349
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_185349.main) := by
  rintro ⟨c, hc, g, hg, h⟩
  have hev := (hg.eventually_gt_atTop (1 / c)).and (Filter.eventually_ge_atTop 1)
  obtain ⟨N, hN, hN1⟩ := hev.exists
  have h1 := h 1 (N : ℤ) (N : ℤ) (by norm_num)
  have hH : OMA.S_mo_185349.H 1 (N : ℤ) (N : ℤ) = N := by
    simp [OMA.S_mo_185349.H] <;> omega
  rw [hH] at h1
  have h2 : c * g N ≤ 1 := by simpa using h1
  have h3 : 1 < c * g N := by
    have := mul_lt_mul_of_pos_left hN hc
    rwa [mul_one_div_cancel hc.ne'] at this
  linarith
