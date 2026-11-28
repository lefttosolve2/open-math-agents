import OMAStatements.S_mo_385910

open Polynomial Finset

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_385910.main) := by
  rintro ⟨f, hf⟩
  set N : ℕ := f 4
  set x : ℝ := 14 * ((N : ℝ) + 1) ^ 3
  have hx_pos : 0 < x := by positivity
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx_ne
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx_ne
  set P : Polynomial ℝ :=
    C (4 / x ^ 3) * X ^ 4 - C (10 / x ^ 2) * X ^ 3 + C (7 / x) * X ^ 2
  have hP_le : P.natDegree ≤ 4 := by
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
    · exact (natDegree_C_mul_X_pow_le _ _).trans (by norm_num)
    · exact (natDegree_C_mul_X_pow_le _ _).trans (by norm_num)
    · exact (natDegree_C_mul_X_pow_le _ _).trans (by norm_num)
  have hP_c4 : P.coeff 4 = 4 / x ^ 3 := by
    simp [P]
  have hP_ge : 4 ≤ P.natDegree := by
    apply le_natDegree_of_ne_zero
    rw [hP_c4]
    positivity
  have hdeg : P.natDegree = 4 := le_antisymm hP_le hP_ge
  have hP_eval : ∀ t : ℝ, P.eval t = 4 / x ^ 3 * t ^ 4 - 10 / x ^ 2 * t ^ 3 + 7 / x * t ^ 2 := by
    intro t
    simp [P]
  have hdP : P.derivative = C (16 / x ^ 3) * X ^ 3 - C (30 / x ^ 2) * X ^ 2 + C (14 / x) * X := by
    simp only [P, derivative_add, derivative_sub, derivative_C_mul_X_pow]
    ext n
    simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X]
    rcases n with _ | _ | _ | _ <;> simp <;> ring
  have hdP_eval : ∀ t : ℝ, P.derivative.eval t = 16 / x ^ 3 * t ^ 3 - 30 / x ^ 2 * t ^ 2 + 14 / x * t := by
    intro t
    rw [hdP]
    simp
  have hddP : P.derivative.derivative = C (48 / x ^ 3) * X ^ 2 - C (60 / x ^ 2) * X + C (14 / x) := by
    rw [hdP]
    simp only [derivative_add, derivative_sub, derivative_C_mul_X_pow, derivative_C_mul_X]
    ext n
    simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    rcases n with _ | _ | _ | _ <;> simp <;> ring
  have hddP_eval : ∀ t : ℝ, P.derivative.derivative.eval t = 48 / x ^ 3 * t ^ 2 - 60 / x ^ 2 * t + 14 / x := by
    intro t
    rw [hddP]
    simp
  have hPx : P.eval x = x := by
    rw [hP_eval]
    have h4 : 4 / x ^ 3 * x ^ 4 = 4 * x := by
      calc 4 / x ^ 3 * x ^ 4 = 4 * x * (x ^ 3 / x ^ 3) := by ring
        _ = 4 * x := by rw [div_self hx3, mul_one]
    have h3 : 10 / x ^ 2 * x ^ 3 = 10 * x := by
      calc 10 / x ^ 2 * x ^ 3 = 10 * x * (x ^ 2 / x ^ 2) := by ring
        _ = 10 * x := by rw [div_self hx2, mul_one]
    have h2 : 7 / x * x ^ 2 = 7 * x := by
      calc 7 / x * x ^ 2 = 7 * x * (x / x) := by ring
        _ = 7 * x := by rw [div_self hx_ne, mul_one]
    rw [h4, h3, h2]
    ring
  have hdPx : P.derivative.eval x = 0 := by
    rw [hdP_eval]
    have h3 : 16 / x ^ 3 * x ^ 3 = 16 := by
      calc 16 / x ^ 3 * x ^ 3 = 16 * (x ^ 3 / x ^ 3) := by ring
        _ = 16 := by rw [div_self hx3, mul_one]
    have h2 : 30 / x ^ 2 * x ^ 2 = 30 := by
      calc 30 / x ^ 2 * x ^ 2 = 30 * (x ^ 2 / x ^ 2) := by ring
        _ = 30 := by rw [div_self hx2, mul_one]
    have h1 : 14 / x * x = 14 := by
      calc 14 / x * x = 14 * (x / x) := by ring
        _ = 14 := by rw [div_self hx_ne, mul_one]
    rw [h3, h2, h1]
    norm_num
  have hddPx : P.derivative.derivative.eval x = 2 / x := by
    rw [hddP_eval]
    have h2 : 48 / x ^ 3 * x ^ 2 = 48 / x := by
      calc 48 / x ^ 3 * x ^ 2 = (48 / x) * (x ^ 2 / x ^ 2) := by ring
        _ = 48 / x := by rw [div_self hx2, mul_one]
    have h1 : 60 / x ^ 2 * x = 60 / x := by
      calc 60 / x ^ 2 * x = (60 / x) * (x / x) := by ring
        _ = 60 / x := by rw [div_self hx_ne, mul_one]
    rw [h2, h1]
    ring
  have h_lhs : P.eval x * P.derivative.derivative.eval x = 2 := by
    rw [hPx, hddPx]
    calc x * (2 / x) = 2 * (x / x) := by ring
      _ = 2 := by rw [div_self hx_ne, mul_one]
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := le_add_of_nonneg_left hN0
  have hN1_sq : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := one_le_pow₀ hN1
  have hNx : (N : ℝ) + 1 ≤ x := by
    calc (N : ℝ) + 1 = 1 * ((N : ℝ) + 1) := (one_mul _).symm
      _ ≤ 14 * (((N : ℝ) + 1) ^ 2 * ((N : ℝ) + 1)) := by
        apply mul_le_mul (by norm_num) _ (by positivity) (by norm_num)
        exact le_mul_of_one_le_left (by positivity) hN1_sq
      _ = x := by dsimp [x]; ring
  have h_term : ∀ i ∈ range (N + 1), (P.eval (i : ℝ)) ^ 2 ≤ (7 * (N : ℝ) ^ 2 / x) ^ 2 := by
    intro i hi
    rw [mem_range] at hi
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hiN : (i : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp hi
    have hix : (i : ℝ) ≤ x := hiN.trans ((le_add_of_nonneg_right zero_le_one).trans hNx)
    set u : ℝ := (i : ℝ) / x
    have hu0 : 0 ≤ u := div_nonneg hi0 hx_pos.le
    have hu1 : u ≤ 1 := (div_le_one hx_pos).mpr hix
    have hPi_eq : P.eval (i : ℝ) = (i : ℝ) ^ 2 / x * (4 * u ^ 2 - 10 * u + 7) := by
      rw [hP_eval]
      dsimp [u]
      ring
    have hq_nonneg : 0 ≤ 4 * u ^ 2 - 10 * u + 7 := by
      have hq : 4 * u ^ 2 - 10 * u + 7 = (2 * u - 5 / 2) ^ 2 + 3 / 4 := by ring
      rw [hq]
      positivity
    have hq_le : 4 * u ^ 2 - 10 * u + 7 ≤ 7 := by
      have hq : 4 * u ^ 2 - 10 * u + 7 = 7 - u * (10 - 4 * u) := by ring
      rw [hq]
      have h10 : 0 ≤ 10 - 4 * u := by
        have h4u : 4 * u ≤ 4 := by
          calc 4 * u ≤ 4 * 1 := mul_le_mul_of_nonneg_left hu1 (by norm_num)
            _ = 4 := mul_one 4
        exact sub_nonneg.mpr (h4u.trans (by norm_num))
      exact sub_le_self 7 (mul_nonneg hu0 h10)
    have hPi_nonneg : 0 ≤ P.eval (i : ℝ) := by
      rw [hPi_eq]
      positivity
    have hPi_le : P.eval (i : ℝ) ≤ 7 * (N : ℝ) ^ 2 / x := by
      rw [hPi_eq]
      have h1 : (i : ℝ) ^ 2 / x ≤ (N : ℝ) ^ 2 / x :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hi0 hiN 2) hx_pos.le
      calc (i : ℝ) ^ 2 / x * (4 * u ^ 2 - 10 * u + 7)
          ≤ (N : ℝ) ^ 2 / x * 7 := mul_le_mul h1 hq_le hq_nonneg (by positivity)
        _ = 7 * (N : ℝ) ^ 2 / x := by ring
    exact pow_le_pow_left₀ hPi_nonneg hPi_le 2
  have h_sum : ∑ i ∈ range (N + 1), (P.eval (i : ℝ)) ^ 2 ≤ 1 / 4 := by
    calc
      ∑ i ∈ range (N + 1), (P.eval (i : ℝ)) ^ 2
        ≤ ∑ _i ∈ range (N + 1), (7 * (N : ℝ) ^ 2 / x) ^ 2 := sum_le_sum h_term
      _ = ((N : ℝ) + 1) * (7 * (N : ℝ) ^ 2 / x) ^ 2 := by
        simp [sum_const, card_range, nsmul_eq_mul]
      _ ≤ 1 / 4 := by
        rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        have hpow4 : (N : ℝ) ^ 4 ≤ ((N : ℝ) + 1) ^ 4 :=
          pow_le_pow_left₀ hN0 (le_add_of_nonneg_right zero_le_one) 4
        have hpow5 : ((N : ℝ) + 1) ^ 4 ≤ ((N : ℝ) + 1) ^ 5 := by
          calc ((N : ℝ) + 1) ^ 4 = ((N : ℝ) + 1) ^ 4 * 1 := (mul_one _).symm
            _ ≤ ((N : ℝ) + 1) ^ 4 * ((N : ℝ) + 1) := mul_le_mul_of_nonneg_left hN1 (by positivity)
            _ = ((N : ℝ) + 1) ^ 5 := (pow_succ _ 4).symm
        calc ((N : ℝ) + 1) * (7 * (N : ℝ) ^ 2) ^ 2 * 4
            = ((N : ℝ) + 1) * (N : ℝ) ^ 4 * 196 := by ring
          _ ≤ ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ 5 * 196 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hpow4.trans hpow5) (by positivity)) (by norm_num)
          _ = 1 * x ^ 2 := by dsimp [x]; ring
  have h_spec := hf P x
  rw [hdeg] at h_spec
  change P.eval x * P.derivative.derivative.eval x ≤
      (1 + (P.derivative.eval x) ^ 2 + ∑ i ∈ range (N + 1), (P.eval (i : ℝ)) ^ 2) ^ 2 at h_spec
  rw [h_lhs, hdPx] at h_spec
  have h_sum_nonneg : 0 ≤ ∑ i ∈ range (N + 1), (P.eval (i : ℝ)) ^ 2 :=
    sum_nonneg (fun i _ => sq_nonneg _)
  have h_rhs_le : (1 + (0 : ℝ) ^ 2 + ∑ i ∈ range (N + 1), (P.eval (i : ℝ)) ^ 2) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    calc 1 + (0 : ℝ) ^ 2 + ∑ i ∈ range (N + 1), (P.eval (i : ℝ)) ^ 2
        ≤ 1 + (0 : ℝ) ^ 2 + 1 / 4 := add_le_add (le_refl _) h_sum
      _ = 5 / 4 := by norm_num
  have h_contr : (2 : ℝ) ≤ (5 / 4 : ℝ) ^ 2 := h_spec.trans h_rhs_le
  norm_num at h_contr
