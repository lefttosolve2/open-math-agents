import OMAReductions.R_Irrational_irrational_e_plus_pi_R1

theorem OMA.solution : OMA.R_Irrational_irrational_e_plus_pi_R1.H1 := by
  intro h ⟨r, hr⟩
  obtain ⟨p, q, hpos, hlt⟩ := h r.den
  have hden : (0 : ℝ) < (r.den : ℝ) := by positivity
  have h1 : (q : ℝ) * (Real.exp 1 + Real.pi) - (p : ℝ) =
      (((q : ℤ) * r.num - p * (r.den : ℤ) : ℤ) : ℝ) / (r.den : ℝ) := by
    rw [← hr]
    have hrq : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
      exact_mod_cast (Rat.num_div_den r).symm
    rw [hrq]
    push_cast
    field_simp
  set m : ℤ := (q : ℤ) * r.num - p * (r.den : ℤ)
  have hm_ne : m ≠ 0 := by
    intro hm0
    rw [h1, hm0, Int.cast_zero, zero_div, abs_zero] at hpos
    exact lt_irrefl 0 hpos
  have hm_ge : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_ne
    exact_mod_cast this
  have hge : ((r.den : ℝ) + 1)⁻¹ < |(q : ℝ) * (Real.exp 1 + Real.pi) - (p : ℝ)| := by
    rw [h1, abs_div, abs_of_pos hden]
    calc
      ((r.den : ℝ) + 1)⁻¹ < (r.den : ℝ)⁻¹ := by
        rw [inv_lt_inv₀ (by positivity) hden]
        linarith
      _ = 1 / (r.den : ℝ) := (one_div _).symm
      _ ≤ |(m : ℝ)| / (r.den : ℝ) := div_le_div_of_nonneg_right hm_ge hden.le
  exact lt_asymm hlt hge
