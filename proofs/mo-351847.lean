import OMAStatements.S_mo_351847

open OMA.S_mo_351847

private lemma quad_ineq {d : ℕ} (x₁ x₂ x₃ x₄ : EuclideanSpace ℝ (Fin d)) :
    dist x₁ x₃ ^ 2 + dist x₂ x₄ ^ 2 ≤
      dist x₁ x₂ ^ 2 + dist x₂ x₃ ^ 2 + dist x₃ x₄ ^ 2 + dist x₄ x₁ ^ 2 := by
  have h1 : dist x₁ x₃ ^ 2 = ‖(x₁ - x₂) + (x₂ - x₃)‖ ^ 2 := by
    rw [dist_eq_norm]
    congr 2
    abel
  have h2 : dist x₂ x₄ ^ 2 = ‖(x₂ - x₃) + (x₃ - x₄)‖ ^ 2 := by
    rw [dist_eq_norm]
    congr 2
    abel
  have h3 : dist x₄ x₁ ^ 2 = ‖(x₁ - x₂) + (x₂ - x₃) + (x₃ - x₄)‖ ^ 2 := by
    rw [dist_eq_norm, ← norm_neg (x₄ - x₁)]
    congr 2
    abel
  rw [h1, h2, h3, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  set a := x₁ - x₂
  set b := x₂ - x₃
  set c := x₃ - x₄
  have hid :
      ‖a + b‖ ^ 2 + ‖b + c‖ ^ 2 + ‖a + c‖ ^ 2 =
        ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖a + b + c‖ ^ 2 := by
    simp only [norm_add_sq_real, inner_add_left]
    ring
  have hnonneg : 0 ≤ ‖a + c‖ ^ 2 := sq_nonneg _
  linarith

private lemma rad_12 : rad 12 = 6 := by
  unfold rad
  have h : (12 : ℕ) = 2 ^ 2 * 3 := by norm_num
  rw [h, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_pow 2 (by norm_num),
    Nat.Prime.primeFactors Nat.prime_two,
    Nat.Prime.primeFactors Nat.prime_three]
  decide

private lemma rad_72 : rad 72 = 6 := by
  unfold rad
  have h : (72 : ℕ) = 2 ^ 3 * 3 ^ 2 := by norm_num
  rw [h, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_pow 3 (by norm_num),
    Nat.primeFactors_pow 2 (by norm_num),
    Nat.Prime.primeFactors Nat.prime_two,
    Nat.Prime.primeFactors Nat.prime_three]
  decide

private lemma rad_600 : rad 600 = 30 := by
  unfold rad
  have h : (600 : ℕ) = 2 ^ 3 * 3 * 5 ^ 2 := by norm_num
  rw [h, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_pow 2 (by norm_num),
    Nat.primeFactors_pow 5 (by norm_num),
    Nat.Prime.primeFactors Nat.prime_two,
    Nat.Prime.primeFactors Nat.prime_three,
    Nat.Prime.primeFactors (by decide : Nat.Prime 5)]
  decide

private lemma rad_264 : rad 264 = 66 := by
  unfold rad
  have h : (264 : ℕ) = 2 ^ 3 * 3 * 11 := by norm_num
  rw [h, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_pow 2 (by norm_num),
    Nat.Prime.primeFactors Nat.prime_two,
    Nat.Prime.primeFactors Nat.prime_three,
    Nat.Prime.primeFactors (by decide : Nat.Prime 11)]
  decide

private lemma rpow_one_plus_eps_mul {x ε : ℝ} (hx : 0 < x) :
    2 / (K ε * (2 / x) ^ (1 + ε)) = x ^ (1 + ε) := by
  unfold K
  have hx2 : 0 < 2 / x := div_pos (by norm_num) hx
  rw [Real.div_rpow (by norm_num) hx.le, one_div]
  have h2 : (2 : ℝ) ^ (1 + ε) = 2 * (2 : ℝ) ^ ε := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
  rw [h2]
  have h2eps : (2 : ℝ) ^ ε ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) ε).ne'
  have hxeps : x ^ (1 + ε) ≠ 0 := (Real.rpow_pos_of_pos hx (1 + ε)).ne'
  field_simp

private lemma D_eq {ε : ℝ} (a b : ℕ) (r : ℕ)
    (hr : rad (a * b * (a + b) / Nat.gcd a b ^ 3) = r) (hrpos : 0 < r) :
    D ε a b = 1 - ((2 : ℝ) / r) ^ (1 + ε) := by
  unfold D K
  rw [hr]
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hrpos
  have h2 : (2 : ℝ) ^ (1 + ε) = 2 * (2 : ℝ) ^ ε := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
  rw [Real.div_rpow (by norm_num) hr'.le, h2]
  have h2eps : (2 : ℝ) ^ ε ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) ε).ne'
  have hrpow : (r : ℝ) ^ (1 + ε) ≠ 0 := (Real.rpow_pos_of_pos hr' (1 + ε)).ne'
  field_simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_351847.main) := by
  intro h
  obtain ⟨d, φ, hφ⟩ := h (1 / 200 : ℝ) (by norm_num) 24
  let x1 : {a : ℕ // 1 ≤ a ∧ a ≤ 24} := ⟨1, by decide⟩
  let x3 : {a : ℕ // 1 ≤ a ∧ a ≤ 24} := ⟨3, by decide⟩
  let x8 : {a : ℕ // 1 ≤ a ∧ a ≤ 24} := ⟨8, by decide⟩
  let x24 : {a : ℕ // 1 ≤ a ∧ a ≤ 24} := ⟨24, by decide⟩
  have hq := quad_ineq (φ x1) (φ x3) (φ x24) (φ x8)
  rw [hφ x1 x24, hφ x3 x8, hφ x1 x3, hφ x3 x24, hφ x24 x8, hφ x8 x1] at hq
  have hd13 : D (1 / 200 : ℝ) 1 3 = 1 - (1 / 3 : ℝ) ^ (1 + 1 / 200 : ℝ) := by
    rw [D_eq 1 3 6 (by convert rad_12 using 2; decide) (by norm_num)]
    norm_num
  have hd324 : D (1 / 200 : ℝ) 3 24 = 1 - (1 / 3 : ℝ) ^ (1 + 1 / 200 : ℝ) := by
    rw [D_eq 3 24 6 (by convert rad_72 using 2; decide) (by norm_num)]
    norm_num
  have hd248 : D (1 / 200 : ℝ) 24 8 = 1 - (1 / 3 : ℝ) ^ (1 + 1 / 200 : ℝ) := by
    rw [D_eq 24 8 6 (by convert rad_12 using 2; decide) (by norm_num)]
    norm_num
  have hd81 : D (1 / 200 : ℝ) 8 1 = 1 - (1 / 3 : ℝ) ^ (1 + 1 / 200 : ℝ) := by
    rw [D_eq 8 1 6 (by convert rad_72 using 2; decide) (by norm_num)]
    norm_num
  have hd124 : D (1 / 200 : ℝ) 1 24 = 1 - (1 / 15 : ℝ) ^ (1 + 1 / 200 : ℝ) := by
    rw [D_eq 1 24 30 (by convert rad_600 using 2; decide) (by norm_num)]
    norm_num
  have hd38 : D (1 / 200 : ℝ) 3 8 = 1 - (1 / 33 : ℝ) ^ (1 + 1 / 200 : ℝ) := by
    rw [D_eq 3 8 66 (by convert rad_264 using 2; decide) (by norm_num)]
    norm_num
  change D (1 / 200) 1 24 ^ 2 + D (1 / 200) 3 8 ^ 2 ≤
    D (1 / 200) 1 3 ^ 2 + D (1 / 200) 3 24 ^ 2 + D (1 / 200) 24 8 ^ 2 + D (1 / 200) 8 1 ^ 2 at hq
  rw [hd13, hd324, hd248, hd81, hd124, hd38] at hq
  have h200 : (99 / 100 : ℝ) ^ (200 : ℕ) ≤ ((1 / 3 : ℝ) ^ (1 / 200 : ℝ)) ^ (200 : ℕ) := by
    have hrhs : ((1 / 3 : ℝ) ^ (1 / 200 : ℝ)) ^ (200 : ℕ) = 1 / 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hrhs]
    norm_num
  have h3_frac : (99 / 100 : ℝ) ≤ (1 / 3 : ℝ) ^ (1 / 200 : ℝ) :=
    le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg (by norm_num) _) h200
  have h3_lb : (33 / 100 : ℝ) ≤ (1 / 3 : ℝ) ^ (1 + 1 / 200 : ℝ) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
    linarith
  have hs_ub : 1 - (1 / 3 : ℝ) ^ (1 + 1 / 200 : ℝ) ≤ 67 / 100 := by linarith
  have hs_nn : 0 ≤ 1 - (1 / 3 : ℝ) ^ (1 + 1 / 200 : ℝ) := by
    have : (1 / 3 : ℝ) ^ (1 + 1 / 200 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    linarith
  have h15_ub : (1 / 15 : ℝ) ^ (1 + 1 / 200 : ℝ) ≤ 1 / 15 := by
    calc (1 / 15 : ℝ) ^ (1 + 1 / 200 : ℝ) ≤ (1 / 15 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      _ = 1 / 15 := Real.rpow_one _
  have h33_ub : (1 / 33 : ℝ) ^ (1 + 1 / 200 : ℝ) ≤ 1 / 33 := by
    calc (1 / 33 : ℝ) ^ (1 + 1 / 200 : ℝ) ≤ (1 / 33 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      _ = 1 / 33 := Real.rpow_one _
  have hd124_lb : (14 / 15 : ℝ) ≤ 1 - (1 / 15 : ℝ) ^ (1 + 1 / 200 : ℝ) := by linarith
  have hd38_lb : (32 / 33 : ℝ) ≤ 1 - (1 / 33 : ℝ) ^ (1 + 1 / 200 : ℝ) := by linarith
  have hsq_s : (1 - (1 / 3 : ℝ) ^ (1 + 1 / 200 : ℝ)) ^ 2 ≤ (67 / 100 : ℝ) ^ 2 := by nlinarith
  have hsq_124 : (14 / 15 : ℝ) ^ 2 ≤ (1 - (1 / 15 : ℝ) ^ (1 + 1 / 200 : ℝ)) ^ 2 := by nlinarith
  have hsq_38 : (32 / 33 : ℝ) ^ 2 ≤ (1 - (1 / 33 : ℝ) ^ (1 + 1 / 200 : ℝ)) ^ 2 := by nlinarith
  linarith
