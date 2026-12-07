import OMAStatements.S_mo_162055

open OMA.S_mo_162055

theorem OMA.solution : type_of% @OMA.S_mo_162055.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz g ⟨ha, hb, hc⟩
    have hn : Complex.normSq (z^3) = 1 := by simp [hz]
    have hi : (z^3)⁻¹ = star (z^3) := by
      apply inv_eq_of_mul_eq_one_right
      change z^3 * (starRingEnd ℂ) (z^3) = 1
      rw [Complex.mul_conj, hn, Complex.ofReal_one]
    refine ⟨ha, ?_, by simpa [action, hn] using hc⟩
    change (z^3)⁻¹ * g 1 0 = star (z^3 * g 0 1)
    rw [hi, hb, star_mul, mul_comm]
  · intro g ⟨ha, hb, hc⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [action, ha, hb, show (-1 : ℂ)^3 = -1 by norm_num]
  · refine ⟨!![0, 1; 1, 0], by simp [p], fun ⟨A, B, hX, hA, hB⟩ => ?_⟩
    have ha := congr_fun₂ (hA 2 two_ne_zero) 0 1
    have hb := congr_fun₂ (hB 2 two_ne_zero) 0 1
    norm_num [action] at ha hb
    simpa [ha, hb] using congr_fun₂ hX 0 1
