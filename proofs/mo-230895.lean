import OMAStatements.S_mo_230895

open Polynomial Matrix

private lemma strictMono_one (i : Fin 3) : StrictMono (![i] : Fin 1 → Fin 3) := by
  intro a b hab
  fin_cases a; fin_cases b
  exact absurd hab (lt_irrefl _)

private lemma strictMono_two {i j : Fin 3} (hij : i < j) :
    StrictMono (![i, j] : Fin 2 → Fin 3) := by
  intro a b hab
  fin_cases a <;> fin_cases b
  · exact absurd hab (lt_irrefl _)
  · exact hij
  · exact absurd hab (by decide)
  · exact absurd hab (lt_irrefl _)

private lemma charpoly_fin3_eq (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.charpoly =
      X ^ 3 - C (A 0 0 + A 1 1 + A 2 2) * X ^ 2 +
      C ((A 0 0 * A 1 1 - A 0 1 * A 1 0) +
         (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
         (A 1 1 * A 2 2 - A 1 2 * A 2 1)) * X -
      C A.det := by
  rw [Matrix.charpoly, Matrix.det_fin_three, Matrix.det_fin_three]
  simp [Matrix.charmatrix, Fin.isValue, map_add, map_sub, map_mul]
  ring

private lemma target_poly_eq :
    (X - C (5 / 2 : ℝ)) * (X - C 2) * (X - C (1 / 5)) =
      X ^ 3 - C (47 / 10 : ℝ) * X ^ 2 + C (59 / 10 : ℝ) * X - C 1 := by
  have h1 : (47 / 10 : ℝ) = 5 / 2 + 2 + 1 / 5 := by norm_num
  have h2 : (59 / 10 : ℝ) = (5 / 2) * 2 + (5 / 2) * (1 / 5) + 2 * (1 / 5) := by norm_num
  have h3 : (1 : ℝ) = (5 / 2) * 2 * (1 / 5) := by norm_num
  rw [h1, h2, h3]
  simp only [map_add, map_mul]
  ring

private lemma cubic_coeff_two (c₂ c₁ c₀ : ℝ) :
    (X ^ 3 - C c₂ * X ^ 2 + C c₁ * X - C c₀).coeff 2 = -c₂ := by
  simp [coeff_X_pow]

private lemma cubic_coeff_one (c₂ c₁ c₀ : ℝ) :
    (X ^ 3 - C c₂ * X ^ 2 + C c₁ * X - C c₀).coeff 1 = c₁ := by
  simp [coeff_X_pow, coeff_C]

private lemma four_var_contradiction {a y s Q : ℝ}
    (ha1 : 1 < a) (hy_lb : 1 < a * y) (hs0 : 0 < s) (hQ0 : 0 < Q)
    (hys : 1 < y + s) (hsum_lt : a + y + s + Q < 47 / 10)
    (hsQ : a - 1 < a * s * Q)
    (hmaster : (a - 5 / 2) * (a - 2) * (a - 1 / 5) + a * s * (a - Q) < 0) : False := by
  have ha0 : 0 < a := by linarith
  rcases le_or_gt a (19 / 10) with ha_le | ha_gt
  · rcases le_or_gt Q a with hQa | hQa
    · have hp : 0 < (a - 5 / 2) * (a - 2) * (a - 1 / 5) := by
        have h1 : 0 < (5 / 2 - a) * (2 - a) := mul_pos (by linarith) (by linarith)
        have h2 : 0 < a - 1 / 5 := by linarith
        nlinarith
      have hterm : 0 ≤ a * s * (a - Q) := mul_nonneg (by positivity) (by linarith)
      linarith
    · have haSQ : a * (s + (Q - a)) < (47 / 10) * a - 2 * a ^ 2 - 1 := by nlinarith
      have hSQ_pos : 0 < a * (s + (Q - a)) := mul_pos ha0 (by linarith)
      have hsq_le : (a * (s + (Q - a))) ^ 2 < ((47 / 10) * a - 2 * a ^ 2 - 1) ^ 2 :=
        sq_lt_sq' (by linarith) haSQ
      have hamgm : 4 * a ^ 2 * s * (Q - a) ≤ (a * (s + (Q - a))) ^ 2 := by
        have : 0 ≤ (a * s - a * (Q - a)) ^ 2 := sq_nonneg _
        nlinarith
      have hP1_pos : 0 < 4 * a * ((a - 5 / 2) * (a - 2) * (a - 1 / 5)) -
          ((47 / 10) * a - 2 * a ^ 2 - 1) ^ 2 := by
        have hquad : 4 * a * ((a - 5 / 2) * (a - 2) * (a - 1 / 5)) -
            ((47 / 10) * a - 2 * a ^ 2 - 1) ^ 2 =
            -(249 / 100) * a ^ 2 + (27 / 5) * a - 1 := by ring
        rw [hquad]
        nlinarith [mul_nonneg (show 0 ≤ a - 1 by linarith) (show 0 ≤ 19 / 10 - a by linarith)]
      have h4a : 4 * a * ((a - 5 / 2) * (a - 2) * (a - 1 / 5) + a * s * (a - Q)) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) hmaster
      nlinarith
  · have hQ_ub : Q < 37 / 10 - a := by linarith
    have h37a : 0 < 37 / 10 - a := by linarith
    have haQ_lb : 2 * a - 37 / 10 < a - Q := by linarith
    have haQ_pos : 0 < 2 * a - 37 / 10 := by linarith
    have has_lb : a - 1 < a * s * (37 / 10 - a) := by
      have : a * s * Q < a * s * (37 / 10 - a) := mul_lt_mul_of_pos_left hQ_ub (by positivity)
      linarith
    have hprod_lb : (a - 1) * (2 * a - 37 / 10) < a * s * (a - Q) * (37 / 10 - a) := by
      have h1 : (a - 1) * (2 * a - 37 / 10) < (a * s * (37 / 10 - a)) * (2 * a - 37 / 10) :=
        mul_lt_mul_of_pos_right has_lb haQ_pos
      have h2 : (a * s * (37 / 10 - a)) * (2 * a - 37 / 10) <
          (a * s * (37 / 10 - a)) * (a - Q) :=
        mul_lt_mul_of_pos_left haQ_lb (by positivity)
      linarith
    have hP2_neg :
        (a - 5 / 2) * (a - 2) * (a - 1 / 5) * (37 / 10 - a) + (a - 1) * (2 * a - 37 / 10) < 0 := by
      have hmul := mul_neg_of_neg_of_pos hmaster h37a
      linarith
    rcases le_or_gt a 2 with h2 | h2
    · have hp : 0 ≤ (a - 5 / 2) * (a - 2) * (a - 1 / 5) * (37 / 10 - a) := by
        have h1 : 0 ≤ (5 / 2 - a) * (2 - a) := mul_nonneg (by linarith) (by linarith)
        have h2' : 0 ≤ (a - 1 / 5) * (37 / 10 - a) := mul_nonneg (by linarith) (by linarith)
        nlinarith
      have hq : 0 < (a - 1) * (2 * a - 37 / 10) := mul_pos (by linarith) haQ_pos
      linarith
    · rcases le_or_gt (5 / 2) a with h52 | h52
      · have hp : 0 ≤ (a - 5 / 2) * (a - 2) * (a - 1 / 5) * (37 / 10 - a) := by
          have h1 : 0 ≤ (a - 5 / 2) * (a - 2) := mul_nonneg (by linarith) (by linarith)
          have h2' : 0 ≤ (a - 1 / 5) * (37 / 10 - a) := mul_nonneg (by linarith) (by linarith)
          nlinarith
        have hq : 0 < (a - 1) * (2 * a - 37 / 10) := mul_pos (by linarith) haQ_pos
        linarith
      · have hmid1 : -(1 / 16 : ℝ) ≤ (a - 5 / 2) * (a - 2) := by
          have : 0 ≤ (a - 9 / 4) ^ 2 := sq_nonneg (a - 9 / 4)
          linarith [show (a - 5 / 2) * (a - 2) = (a - 9 / 4) ^ 2 - 1 / 16 by ring]
        have hmid2 : (a - 1 / 5) * (37 / 10 - a) ≤ (23 / 10) * (17 / 10) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
        have hnn : 0 ≤ (a - 1 / 5) * (37 / 10 - a) := mul_nonneg (by linarith) (by linarith)
        have hmid3 : -(1 / 16 : ℝ) * ((23 / 10) * (17 / 10)) ≤
            (a - 5 / 2) * (a - 2) * (a - 1 / 5) * (37 / 10 - a) := by
          calc -(1 / 16 : ℝ) * ((23 / 10) * (17 / 10))
              ≤ -(1 / 16 : ℝ) * ((a - 1 / 5) * (37 / 10 - a)) :=
                mul_le_mul_of_nonpos_left hmid2 (by norm_num)
            _ ≤ ((a - 5 / 2) * (a - 2)) * ((a - 1 / 5) * (37 / 10 - a)) :=
                mul_le_mul_of_nonneg_right hmid1 hnn
            _ = (a - 5 / 2) * (a - 2) * (a - 1 / 5) * (37 / 10 - a) := by ring
        have hlin : (3 / 10 : ℝ) ≤ (a - 1) * (2 * a - 37 / 10) := by
          have := mul_le_mul (show (1 : ℝ) ≤ a - 1 by linarith)
            (show (3 / 10 : ℝ) ≤ 2 * a - 37 / 10 by linarith) (by norm_num) (by linarith)
          linarith
        linarith [hP2_neg, hmid3, hlin]

private lemma algebraic_contradiction {a b c d e f g h k : ℝ}
    (hb0 : 0 < b) (hc0 : 0 < c) (hd0 : 0 < d) (hg0 : 0 < g)
    (ha1 : 1 < a) (he1 : 1 < e)
    (hM01 : 1 < a * e - b * d) (hM02 : 1 < a * k - c * g) (hM12 : 1 < e * k - f * h)
    (hm3 : 0 < b * f - c * e) (hm2 : 0 < a * h - b * g)
    (hdet : a * e * k - a * f * h - e * c * g - k * b * d + b * f * g + c * d * h = 1)
    (htr : a + e + k = 47 / 10)
    (he2 : (a * e - b * d) + (a * k - c * g) + (e * k - f * h) = 59 / 10) : False := by
  have ha0 : 0 < a := by linarith
  have hkey_id :
      b * d * (a * k - c * g) +
        a * (a * e * k - a * f * h - e * c * g - k * b * d + b * f * g + c * d * h) -
        a ^ 2 * (e * k - f * h) =
      a * g * (b * f - c * e) + c * d * (a * h - b * g) := by ring
  have hkey_pos : 0 < a * g * (b * f - c * e) + c * d * (a * h - b * g) := by positivity
  have hM12_sq : a ^ 2 * (e * k - f * h) < b * d * (a * k - c * g) + a := by
    rw [hdet, mul_one] at hkey_id
    linarith
  let y := (a * e - b * d) / a
  let s := b * d / a
  let Q := (a * k - c * g) / a
  have hs0 : 0 < s := by positivity
  have hQ0 : 0 < Q := by positivity
  have hys_eq : y + s = e := by
    dsimp only [y, s]
    field_simp [ha0.ne']
    ring
  have hay : a * y = a * e - b * d := mul_div_cancel₀ _ ha0.ne'
  have haQ : a * Q = a * k - c * g := mul_div_cancel₀ _ ha0.ne'
  have hsum_lt : a + y + s + Q < 47 / 10 := by
    have hcg : 0 < c * g / a := by positivity
    have hQeq : Q = k - c * g / a := by
      dsimp only [Q]
      field_simp [ha0.ne']
    linarith
  have hM12_lt : e * k - f * h < s * Q + 1 / a := by
    have hsq_eq : a ^ 2 * (s * Q + 1 / a) = b * d * (a * k - c * g) + a := by
      dsimp only [s, Q]
      field_simp [ha0.ne']
    nlinarith [sq_pos_of_pos ha0]
  have hsQ : a - 1 < a * s * Q := by
    have : 1 < s * Q + 1 / a := lt_trans hM12 hM12_lt
    have hmul := mul_lt_mul_of_pos_left this ha0
    have heq : a * (s * Q + 1 / a) = a * s * Q + 1 := by field_simp [ha0.ne']
    linarith
  have hmaster : (a - 5 / 2) * (a - 2) * (a - 1 / 5) + a * s * (a - Q) < 0 := by
    have h1 : 59 / 10 < a * y + a * Q + s * Q + 1 / a := by linarith
    have h2 : a * y < a * (47 / 10 - a - s - Q) :=
      mul_lt_mul_of_pos_left (by linarith) ha0
    have h3 : 59 / 10 < (47 / 10) * a - a ^ 2 + 1 / a - s * (a - Q) := by nlinarith
    have h4 := mul_lt_mul_of_pos_left h3 ha0
    have h5 : a * ((47 / 10) * a - a ^ 2 + 1 / a - s * (a - Q)) =
        (47 / 10) * a ^ 2 - a ^ 3 + 1 - a * s * (a - Q) := by
      field_simp [ha0.ne']
    have hfac : a ^ 3 - (47 / 10) * a ^ 2 + (59 / 10) * a - 1 =
        (a - 5 / 2) * (a - 2) * (a - 1 / 5) := by ring
    linarith
  exact four_var_contradiction ha1 (by linarith) hs0 hQ0 (by linarith) hsum_lt hsQ hmaster

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_230895.main) := by
  intro hmain
  obtain ⟨A, ⟨hSTP, hpm, hdet⟩, hcp⟩ :=
    hmain (5 / 2) 2 (1 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [charpoly_fin3_eq A, target_poly_eq] at hcp
  have htr : A 0 0 + A 1 1 + A 2 2 = 47 / 10 := by
    have := congrArg (fun p : Polynomial ℝ => p.coeff 2) hcp
    rw [cubic_coeff_two, cubic_coeff_two] at this
    linarith
  have he2 :
      (A 0 0 * A 1 1 - A 0 1 * A 1 0) +
      (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
      (A 1 1 * A 2 2 - A 1 2 * A 2 1) = 59 / 10 := by
    have := congrArg (fun p : Polynomial ℝ => p.coeff 1) hcp
    rw [cubic_coeff_one, cubic_coeff_one] at this
    exact this
  have hentry : ∀ i j : Fin 3, 0 < A i j := fun i j => by
    have h := hSTP 1 ![i] ![j] (strictMono_one i) (strictMono_one j)
    rw [Matrix.det_fin_one] at h
    exact h
  have ha1 : 1 < A 0 0 := by
    have h := hpm 1 ![0] (by omega) (by omega) (strictMono_one 0)
    rw [Matrix.det_fin_one] at h
    exact h
  have he1 : 1 < A 1 1 := by
    have h := hpm 1 ![1] (by omega) (by omega) (strictMono_one 1)
    rw [Matrix.det_fin_one] at h
    exact h
  have hM01 : 1 < A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
    have h := hpm 2 ![0, 1] (by omega) (by omega) (strictMono_two (by decide))
    rw [Matrix.det_fin_two] at h
    exact h
  have hM02 : 1 < A 0 0 * A 2 2 - A 0 2 * A 2 0 := by
    have h := hpm 2 ![0, 2] (by omega) (by omega) (strictMono_two (by decide))
    rw [Matrix.det_fin_two] at h
    exact h
  have hM12 : 1 < A 1 1 * A 2 2 - A 1 2 * A 2 1 := by
    have h := hpm 2 ![1, 2] (by omega) (by omega) (strictMono_two (by decide))
    rw [Matrix.det_fin_two] at h
    exact h
  have hm3 : 0 < A 0 1 * A 1 2 - A 0 2 * A 1 1 := by
    have h := hSTP 2 ![0, 1] ![1, 2] (strictMono_two (by decide)) (strictMono_two (by decide))
    rw [Matrix.det_fin_two] at h
    exact h
  have hm2 : 0 < A 0 0 * A 2 1 - A 0 1 * A 2 0 := by
    have h := hSTP 2 ![0, 2] ![0, 1] (strictMono_two (by decide)) (strictMono_two (by decide))
    rw [Matrix.det_fin_two] at h
    exact h
  have hdet_exp :
      A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 1 1 * A 0 2 * A 2 0 -
      A 2 2 * A 0 1 * A 1 0 + A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 = 1 := by
    rw [Matrix.det_fin_three] at hdet
    linarith
  exact algebraic_contradiction
    (hentry 0 1) (hentry 0 2) (hentry 1 0) (hentry 2 0)
    ha1 he1 hM01 hM02 hM12 hm3 hm2 hdet_exp htr he2
