import OMAStatements.S_wp_simple_continued_fraction

theorem OMA.solution : type_of% @OMA.S_wp_simple_continued_fraction.main := by
  have hmain : ∀ n : ℕ,
      let p := (OMA.S_wp_simple_continued_fraction.pair n).1
      let q := (OMA.S_wp_simple_continued_fraction.pair n).2
      0 < p ∧ 0 < q ∧
      OMA.S_wp_simple_continued_fraction.convergent n = (p : ℝ) / (q : ℝ) ∧
      p ^ 2 - 2 * q ^ 2 = (-1 : ℤ) ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      simp [OMA.S_wp_simple_continued_fraction.pair, OMA.S_wp_simple_continued_fraction.convergent]
    | succ n ih =>
      rcases ih with ⟨hp, hq, hconv, hpell⟩
      dsimp only [OMA.S_wp_simple_continued_fraction.pair, OMA.S_wp_simple_continued_fraction.convergent] at hp hq hconv hpell ⊢
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [hconv]
        have hq0 : ((OMA.S_wp_simple_continued_fraction.pair n).2 : ℝ) ≠ 0 := by
          exact_mod_cast ne_of_gt hq
        have hpq0 : ((OMA.S_wp_simple_continued_fraction.pair n).1 : ℝ) +
            ((OMA.S_wp_simple_continued_fraction.pair n).2 : ℝ) ≠ 0 := by
          have : (0 : ℝ) < ((OMA.S_wp_simple_continued_fraction.pair n).1 : ℝ) +
              ((OMA.S_wp_simple_continued_fraction.pair n).2 : ℝ) := by exact_mod_cast (by omega : 0 < (OMA.S_wp_simple_continued_fraction.pair n).1 + (OMA.S_wp_simple_continued_fraction.pair n).2)
          exact ne_of_gt this
        push_cast
        field_simp
        ring
      · rw [pow_succ]
        linear_combination -hpell
  intro n
  rcases hmain n with ⟨hp, hq, hconv, hpell⟩
  refine ⟨hp, hq, hconv, hpell, ?_⟩
  set p := (OMA.S_wp_simple_continued_fraction.pair n).1
  set q := (OMA.S_wp_simple_continued_fraction.pair n).2
  rw [hconv]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsum_gt1 : 1 < (p : ℝ) / (q : ℝ) + Real.sqrt 2 := by
    have : 0 < (p : ℝ) / (q : ℝ) := div_pos hp_pos hq_pos
    linarith
  have hdiff_eq : ((p : ℝ) / (q : ℝ) - Real.sqrt 2) * ((p : ℝ) / (q : ℝ) + Real.sqrt 2) =
      ((-1 : ℝ) ^ (n + 1)) / (q : ℝ) ^ 2 := by
    have hpell_r : (p : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2 = (-1 : ℝ) ^ (n + 1) := by exact_mod_cast hpell
    have hq0 : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    field_simp
    linear_combination hpell_r - (q : ℝ) ^ 2 * hs2
  have habs_prod : |(p : ℝ) / (q : ℝ) - Real.sqrt 2| * ((p : ℝ) / (q : ℝ) + Real.sqrt 2) =
      1 / (q : ℝ) ^ 2 := by
    have h := congr_arg abs hdiff_eq
    rw [abs_mul, abs_of_pos (by linarith : 0 < (p : ℝ) / (q : ℝ) + Real.sqrt 2),
      abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity : 0 < (q : ℝ) ^ 2)] at h
    exact h
  have hlt : |(p : ℝ) / (q : ℝ) - Real.sqrt 2| * 1 <
      |(p : ℝ) / (q : ℝ) - Real.sqrt 2| * ((p : ℝ) / (q : ℝ) + Real.sqrt 2) := by
    have hne : |(p : ℝ) / (q : ℝ) - Real.sqrt 2| ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at habs_prod
      have : (0 : ℝ) < 1 / (q : ℝ) ^ 2 := by positivity
      linarith
    exact mul_lt_mul_of_pos_left hsum_gt1 (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne))
  linarith
