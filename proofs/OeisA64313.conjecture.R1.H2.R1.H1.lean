import OMAReductions.R_OeisA64313_conjecture_R1_H2_R1

-- Step OeisA64313.conjecture.R1.H2.R1.H1: hypothesis H1 of reduction OeisA64313.conjecture.R1.H2.R1
-- Credit: @eraZnus
-- H1 := (∀ n k : ℕ, 5 ≤ n →     12 * Real.pi * (k : ℝ) + Real.pi ^ 2 ≤ 3 * (n : ℝ) ^ 2 →     1000 * (n : ℝ) ^ 2 * (12 * Real.pi * (k : ℝ) + Real.pi ^ 2) + 2172 * Real.pi ≤       3000 * (n : ℝ) ^ 4) →   (∀ n : ℕ, 5 ≤ n →     181 / 1000 / (n : ℝ) ^ 2 ≤ Int.fract ((n : ℝ) ^ 2 / (4 * Real.pi) - Real.pi / 12))

/-! Write `x = n^2 / (4π) - π/12`, so `12π x = 3n^2 - π^2 ≥ 0` for `n ≥ 5`, and let `k = ⌊x⌋ ≥ 0`.
From `k ≤ x` we get `12πk + π^2 ≤ 3n^2`, and the hypothesis then says
`1000 n^2 (3n^2 - π^2 - 12πk) ≥ 2172π = 181 * 12π`, i.e. `fract x = x - k ≥ 181 / (1000 n^2)`. -/

theorem OMA.solution : OMA.R_OeisA64313_conjecture_R1_H2_R1.H1 := by
  intro h n hn
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_le_four
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  set x := (n : ℝ) ^ 2 / (4 * Real.pi) - Real.pi / 12 with hx
  have hx12 : x * (12 * Real.pi) = 3 * (n : ℝ) ^ 2 - Real.pi ^ 2 := by
    rw [hx]
    field_simp
    ring
  have hx0 : 0 ≤ x := by
    have h1 : 0 ≤ x * (12 * Real.pi) := by rw [hx12]; nlinarith
    nlinarith
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.2 hx0)
  have hkx : (k : ℝ) ≤ x := by
    have := Int.floor_le x
    rw [hk] at this
    exact_mod_cast this
  have hcond : 12 * Real.pi * (k : ℝ) + Real.pi ^ 2 ≤ 3 * (n : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hkx (by positivity : (0 : ℝ) ≤ 12 * Real.pi)]
  have hH := h n k hn hcond
  have hfr : Int.fract x = x - k := by
    rw [← Int.self_sub_floor, hk]
    norm_cast
  have key : (x - k) * (1000 * (n : ℝ) ^ 2) * (12 * Real.pi) =
      1000 * (n : ℝ) ^ 2 * (3 * (n : ℝ) ^ 2 - Real.pi ^ 2 - 12 * Real.pi * k) := by
    have e : (x - k) * (1000 * (n : ℝ) ^ 2) * (12 * Real.pi) =
        1000 * (n : ℝ) ^ 2 * (x * (12 * Real.pi)) - 1000 * (n : ℝ) ^ 2 * (12 * Real.pi * k) := by
      ring
    rw [e, hx12]
    ring
  have key2 : 181 * (12 * Real.pi) ≤ (x - k) * (1000 * (n : ℝ) ^ 2) * (12 * Real.pi) := by
    rw [key]
    linarith
  rw [hfr, div_div, div_le_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right key2 (by positivity)
