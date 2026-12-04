import OMAReductions.R_oeis_a120934_R1

private lemma exp_one_bounds : (5 / 2 : ℝ) < Real.exp 1 ∧ Real.exp 1 < (11 / 4 : ℝ) := by
  constructor
  · linarith [Real.exp_one_gt_d9]
  · linarith [Real.exp_one_lt_d9]

private lemma floor_log_eq (p k : ℕ) (hp : 0 < p)
    (hlo : (11 / 4 : ℝ) ^ k ≤ (p : ℝ))
    (hhi : (p : ℝ) < (5 / 2 : ℝ) ^ (k + 1)) :
    Nat.floor (Real.log (p : ℝ)) = k := by
  have hp' : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have ⟨helo, hehi⟩ := exp_one_bounds
  have hexp_le : Real.exp (k : ℝ) ≤ (p : ℝ) := by
    have h1 : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
      have := Real.exp_nat_mul 1 k
      simp only [mul_one] at this
      exact this
    rw [h1]
    have h2 : (Real.exp 1) ^ k ≤ (11 / 4 : ℝ) ^ k :=
      pow_le_pow_left₀ (Real.exp_nonneg 1) hehi.le k
    linarith
  have hexp_lt : (p : ℝ) < Real.exp ((k : ℝ) + 1) := by
    have h1 : Real.exp ((k : ℝ) + 1) = (Real.exp 1) ^ (k + 1) := by
      have := Real.exp_nat_mul 1 (k + 1)
      simp only [Nat.cast_add, Nat.cast_one, mul_one] at this
      exact this
    rw [h1]
    have h2 : (5 / 2 : ℝ) ^ (k + 1) < (Real.exp 1) ^ (k + 1) :=
      pow_lt_pow_left₀ helo (by norm_num) (Nat.succ_ne_zero k)
    linarith
  rw [Nat.floor_eq_iff (Real.log_nonneg (by exact_mod_cast hp))]
  exact ⟨(Real.le_log_iff_exp_le hp').mpr hexp_le, (Real.log_lt_iff_lt_exp hp').mpr hexp_lt⟩

theorem OMA.solution : OMA.R_oeis_a120934_R1.H1 := by
  intro n h1 h3
  have hn : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hn with rfl | rfl | rfl
  · refine ⟨2, by norm_num, ?_⟩
    unfold OMA.S_oeis_a120934.primesInLogInterval
    rw [floor_log_eq 2 0 (by norm_num) (by norm_num) (by norm_num)]
    decide
  · refine ⟨11, by norm_num, ?_⟩
    unfold OMA.S_oeis_a120934.primesInLogInterval
    rw [floor_log_eq 11 2 (by norm_num) (by norm_num) (by norm_num)]
    decide
  · refine ⟨457, by norm_num, ?_⟩
    unfold OMA.S_oeis_a120934.primesInLogInterval
    rw [floor_log_eq 457 6 (by norm_num) (by norm_num) (by norm_num)]
    have hset : (Finset.Icc 457 (457 + 6)).filter Nat.Prime = {457, 461, 463} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hx1, hx2⟩, hp⟩
        have hx : x = 457 ∨ x = 458 ∨ x = 459 ∨ x = 460 ∨ x = 461 ∨ x = 462 ∨ x = 463 := by omega
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · norm_num at hp
        · norm_num at hp
        · norm_num at hp
        · exact Or.inr (Or.inl rfl)
        · norm_num at hp
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl) <;> exact ⟨by omega, by norm_num⟩
    rw [hset]
    decide
