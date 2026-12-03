import OMAReductions.R_mo_350448_R2
import Mathlib

-- READY step mo-350448.R2.H1 | PR 115957 | by LB3 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_mo_350448_R2.H1 := by
  rintro ⟨a, b, ha, h⟩
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb0 : (0 : ℝ) ≤ b := by positivity
  refine ⟨1 / a, b + 2, by positivity, ?_, ?_⟩
  · have : 1 / (a : ℝ) ≤ 1 := by rw [div_le_one ha0]; exact ha1
    linarith
  · intro G _ _
    obtain ⟨h1, h2⟩ := h G
    have hcard : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    have hs : 0 < Real.sqrt (Fintype.card G) := Real.sqrt_pos.2 hcard
    have hS0 : (0 : ℝ) ≤ (OMA.S_mo_350448.Sid G : ℝ) := by positivity
    have h1r : (Fintype.card G : ℝ) ≤ ((a : ℝ) * (OMA.S_mo_350448.Sid G : ℝ)) ^ 2 := by
      have : (Fintype.card G : ℝ) ≤ (a : ℝ) ^ 2 * (OMA.S_mo_350448.Sid G : ℝ) ^ 2 := by exact_mod_cast h1
      rw [mul_pow]; exact this
    have h2r : (OMA.S_mo_350448.Sid G : ℝ) ^ 2 ≤ ((b : ℝ) * Real.sqrt (Fintype.card G)) ^ 2 := by
      have : (OMA.S_mo_350448.Sid G : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 * (Fintype.card G : ℝ) := by exact_mod_cast h2
      rw [mul_pow, Real.sq_sqrt hcard.le]; exact this
    constructor
    · rw [div_le_div_iff₀ ha0 hs, one_mul]
      have : Real.sqrt (Fintype.card G) ≤ (a : ℝ) * (OMA.S_mo_350448.Sid G : ℝ) := by
        calc Real.sqrt (Fintype.card G) ≤ Real.sqrt (((a : ℝ) * (OMA.S_mo_350448.Sid G : ℝ)) ^ 2) :=
              Real.sqrt_le_sqrt h1r
          _ = (a : ℝ) * (OMA.S_mo_350448.Sid G : ℝ) := Real.sqrt_sq (by positivity)
      linarith
    · rw [div_le_iff₀ hs]
      have : (OMA.S_mo_350448.Sid G : ℝ) ≤ (b : ℝ) * Real.sqrt (Fintype.card G) :=
        (pow_le_pow_iff_left₀ hS0 (by positivity) two_ne_zero).1 h2r
      nlinarith
