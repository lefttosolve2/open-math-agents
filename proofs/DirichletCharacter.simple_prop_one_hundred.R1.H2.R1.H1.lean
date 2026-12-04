import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R1_H2_R1

/-! Convert the integer proportion estimates to a vanishing relative deficit.
Credit: @brennanmceachran. The reduction is due to @Oceanswave. -/

open Filter ZetaZeros

private theorem vanishing_deficit (A B : ℝ → ℕ)
    (h : ∀ n : ℕ, ∃ t : ℝ, ∀ T ≥ t, n * A T ≤ (n + 1) * B T) :
    ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧
      ∀ T, (1 - o T) * A T ≤ B T := by
  let o := fun T => max 0 ((A T : ℝ) - B T) / A T
  refine ⟨o, Asymptotics.isLittleO_iff.mpr ?_, ?_⟩
  · intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨t, ht⟩ := h n
    filter_upwards [eventually_ge_atTop t] with T hT
    have hnonneg : 0 ≤ o T := div_nonneg (le_max_left ..) (Nat.cast_nonneg _)
    simp only [Real.norm_eq_abs, abs_of_nonneg hnonneg, Pi.one_apply, abs_one, mul_one]
    by_cases hz : A T = 0
    · simpa [o, hz] using hε.le
    have ha : 0 < (A T : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hk : 0 < (n : ℝ) + 1 := by positivity
    have hh : (n : ℝ) * (A T : ℝ) ≤ ((n : ℝ) + 1) * (B T : ℝ) := by exact_mod_cast ht T hT
    apply (div_le_iff₀ ha).mpr
    refine max_le (mul_nonneg hε.le ha.le) (le_trans ?_ (mul_le_mul_of_nonneg_right hn.le ha.le))
    rw [one_div_mul_eq_div]
    exact (le_div_iff₀ hk).mpr (by nlinarith)
  · intro T
    by_cases hz : A T = 0
    · simp [hz]
    have ha : (A T : ℝ) ≠ 0 := by exact_mod_cast hz
    change (1 - max 0 ((A T : ℝ) - B T) / A T) * A T ≤ B T
    rw [sub_mul, one_mul, div_mul_cancel₀ _ ha]
    linarith [le_max_right (0 : ℝ) ((A T : ℝ) - B T)]

theorem OMA.solution : OMA.R_DirichletCharacter_simple_prop_one_hundred_R1_H2_R1.H1 := by
  intro h M _ χ hχ
  obtain ⟨o, ho, hb⟩ := vanishing_deficit
    (fun T => N (DirichletCharacter.LFunction χ) T (2 * T))
    (fun T => Nd (DirichletCharacter.LFunction χ) T (2 * T))
    (fun n => by simpa using h M χ hχ (n + 1) (by omega))
  exact ⟨o, ho, fun T _ => hb T⟩
