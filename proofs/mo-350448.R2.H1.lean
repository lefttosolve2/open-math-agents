import OMAReductions.R_mo_350448_R2
import Mathlib

-- Bridge: |G| <= a^2 S^2 and S^2 <= b^2 |G| give 1/a <= S / sqrt |G| <= b.
theorem OMA.solution : OMA.R_mo_350448_R2.H1 := by
  rintro ⟨a, b, ha, h⟩
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  refine ⟨1 / (a : ℝ), max (b : ℝ) (1 / (a : ℝ)) + 1, by positivity,
    by linarith [le_max_right (b : ℝ) (1 / (a : ℝ))], ?_⟩
  intro G _ _
  obtain ⟨h1, h2⟩ := h G
  have hcard : (0 : ℝ) < ((Fintype.card G : ℕ) : ℝ) := by exact_mod_cast Fintype.card_pos
  set n : ℝ := ((Fintype.card G : ℕ) : ℝ) with hn
  set s : ℝ := (OMA.S_mo_350448.Sid G : ℝ) with hs
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have h1' : n ≤ (a : ℝ) ^ 2 * s ^ 2 := by rw [hn, hs]; exact_mod_cast h1
  have h2' : s ^ 2 ≤ (b : ℝ) ^ 2 * n := by rw [hn, hs]; exact_mod_cast h2
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hcard
  have hsq2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hcard.le
  have hb0 : (0 : ℝ) ≤ b := by positivity
  constructor
  · rw [div_le_div_iff₀ ha' hsq, one_mul]
    have : Real.sqrt n ^ 2 ≤ (s * a) ^ 2 := by rw [hsq2]; nlinarith
    exact abs_le_of_sq_le_sq' this (by positivity) |>.2
  · have hle : s / Real.sqrt n ≤ b := by
      rw [div_le_iff₀ hsq]
      have : s ^ 2 ≤ ((b : ℝ) * Real.sqrt n) ^ 2 := by rw [mul_pow, hsq2]; exact h2'
      exact abs_le_of_sq_le_sq' this (by positivity) |>.2
    linarith [le_max_left (b : ℝ) (1 / (a : ℝ))]
