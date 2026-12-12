import OMAStatements.S_mse_4369846
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4369846.main := by
  rintro ⟨s, hub, hlub⟩
  have h1 : (1 : ℚ) ≤ s := hub (show (1 : ℚ) ∈ {x : ℚ | 0 < x ∧ x ^ 2 < 2} from ⟨by norm_num, by norm_num⟩)
  have hs0 : 0 < s := by linarith
  have hne : s ^ 2 ≠ 2 := by
    intro h
    apply irrational_sqrt_two
    refine ⟨s, ?_⟩
    have h2 : ((s : ℝ)) ^ 2 = 2 := by exact_mod_cast h
    rw [← h2, Real.sqrt_sq (by exact_mod_cast hs0.le)]
  have hs2 : 0 < s + 2 := by linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have htmem : (2 * s + 2) / (s + 2) ∈ {x : ℚ | 0 < x ∧ x ^ 2 < 2} := by
      refine ⟨div_pos (by linarith) hs2, ?_⟩
      rw [div_pow, div_lt_iff₀ (by positivity)]
      nlinarith
    have h3 := hub htmem
    rw [div_le_iff₀ hs2] at h3
    nlinarith
  · have htub : (2 * s + 2) / (s + 2) ∈ upperBounds {x : ℚ | 0 < x ∧ x ^ 2 < 2} := by
      rintro x ⟨hx0, hx2⟩
      have htpos : 0 < (2 * s + 2) / (s + 2) := div_pos (by linarith) hs2
      have ht2 : 2 < ((2 * s + 2) / (s + 2)) ^ 2 := by
        rw [div_pow, lt_div_iff₀ (by positivity)]
        nlinarith
      nlinarith [mul_pos hx0 htpos]
    have h3 := hlub htub
    rw [le_div_iff₀ hs2] at h3
    nlinarith
