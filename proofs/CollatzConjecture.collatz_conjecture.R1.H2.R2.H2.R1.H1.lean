import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R1

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R1.H1 := by
  intro bs D C hlen hpos hD hdvd
  rcases bs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · simp at hlen
  · simp at hlen
  · have ha : 1 ≤ a := hpos a (by simp)
    have hb : 1 ≤ b := hpos b (by simp)
    have hD_eq : D = (2 : ℤ) ^ (a + b + 1) - 27 := by
      dsimp only [D]
      simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
        add_zero, zero_add]
      norm_num
    have hC_eq : C = 9 + 3 * (2 : ℤ) ^ a + (2 : ℤ) ^ (a + b) := by
      dsimp only [C]
      simp only [List.cons_append, List.nil_append, List.foldr_cons, List.foldr_nil]
      rw [pow_add]
      ring
    rw [hD_eq] at hD
    rw [hD_eq, hC_eq] at hdvd
    by_cases hb1 : b = 1
    · subst hb1
      have hdvd171 : (2 : ℤ) ^ (a + 1 + 1) - 27 ∣ 171 := by
        rcases hdvd with ⟨k, hk⟩
        refine ⟨4 * k - 5, ?_⟩
        have h2a : (2 : ℤ) ^ (a + 1 + 1) = 4 * (2 : ℤ) ^ a := by rw [pow_succ, pow_succ]; ring
        have h2a1 : (2 : ℤ) ^ (a + 1) = 2 * (2 : ℤ) ^ a := by rw [pow_succ]; ring
        linear_combination 4 * hk + 5 * h2a - 4 * h2a1
      have hle : (2 : ℤ) ^ (a + 1 + 1) - 27 ≤ 171 := Int.le_of_dvd (by norm_num) hdvd171
      have ha_lt : a < 6 := by
        by_contra hge
        have hpow : (256 : ℤ) ≤ (2 : ℤ) ^ (a + 1 + 1) := by
          have : (2 : ℤ) ^ (8 : ℕ) ≤ (2 : ℤ) ^ (a + 1 + 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          norm_num at this
          exact this
        linarith
      interval_cases a <;> (first | (norm_num at hD; done) | (norm_num at hdvd; done))
    · have hb2 : 2 ≤ b := by omega
      have hdvd_lin : (2 : ℤ) ^ (a + b + 1) - 27 ∣ 45 + 6 * (2 : ℤ) ^ a := by
        rcases hdvd with ⟨k, hk⟩
        refine ⟨2 * k - 1, ?_⟩
        have h2ab : (2 : ℤ) ^ (a + b + 1) = 2 * (2 : ℤ) ^ (a + b) := by rw [pow_succ]; ring
        linear_combination 2 * hk + h2ab
      have hpos_lin : (0 : ℤ) < 45 + 6 * (2 : ℤ) ^ a := by positivity
      have hle : (2 : ℤ) ^ (a + b + 1) - 27 ≤ 45 + 6 * (2 : ℤ) ^ a :=
        Int.le_of_dvd hpos_lin hdvd_lin
      have hprod : (2 : ℤ) ^ (a + 1) * ((2 : ℤ) ^ b - 3) ≤ 72 := by
        have h1 : (2 : ℤ) ^ (a + b + 1) = (2 : ℤ) ^ (a + 1) * (2 : ℤ) ^ b := by
          rw [← pow_add]; congr 1; omega
        have h2 : (2 : ℤ) ^ (a + 1) = 2 * (2 : ℤ) ^ a := by rw [pow_succ]; ring
        linarith
      have h2b_ge4 : (4 : ℤ) ≤ (2 : ℤ) ^ b := by
        have : (2 : ℤ) ^ (2 : ℕ) ≤ (2 : ℤ) ^ b := pow_le_pow_right₀ (by norm_num) hb2
        norm_num at this
        exact this
      have h2a1_le : (2 : ℤ) ^ (a + 1) ≤ 72 := by nlinarith
      have ha_lt : a < 6 := by
        by_contra hge
        have : (128 : ℤ) ≤ (2 : ℤ) ^ (a + 1) := by
          have h := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (show 7 ≤ a + 1 by omega)
          norm_num at h
          exact h
        linarith
      have h2a1_ge4 : (4 : ℤ) ≤ (2 : ℤ) ^ (a + 1) := by
        have h := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (show 2 ≤ a + 1 by omega)
        norm_num at h
        exact h
      have h2b_le : (2 : ℤ) ^ b - 3 ≤ 18 := by nlinarith
      have hb_lt : b < 5 := by
        by_contra hge
        have : (32 : ℤ) ≤ (2 : ℤ) ^ b := by
          have h := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (show 5 ≤ b by omega)
          norm_num at h
          exact h
        linarith
      interval_cases a <;> interval_cases b <;> (first | (norm_num at hD; done) | (norm_num at hdvd; done))
  · simp at hlen
