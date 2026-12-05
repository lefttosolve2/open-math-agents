import OMAStatements.S_mo_242401
import Mathlib

namespace Mo242401Aux

open OMA.S_mo_242401

private lemma det_bound_aux (x1 x2 y1 y2 : ℝ) :
    |x1 * y2 - x2 * y1| ≤ 2 * max |x1| |x2| * max |y1| |y2| := by
  have hx1 : |x1| ≤ max |x1| |x2| := le_max_left _ _
  have hx2 : |x2| ≤ max |x1| |x2| := le_max_right _ _
  have hy1 : |y1| ≤ max |y1| |y2| := le_max_left _ _
  have hy2 : |y2| ≤ max |y1| |y2| := le_max_right _ _
  have h1 : |x1 * y2| ≤ max |x1| |x2| * max |y1| |y2| := by
    rw [abs_mul]
    exact mul_le_mul hx1 hy2 (abs_nonneg _) (le_trans (abs_nonneg _) hx1)
  have h2 : |x2 * y1| ≤ max |x1| |x2| * max |y1| |y2| := by
    rw [abs_mul]
    exact mul_le_mul hx2 hy1 (abs_nonneg _) (le_trans (abs_nonneg _) hx2)
  have htri : |x1 * y2 - x2 * y1| ≤ |x1 * y2| + |x2 * y1| := abs_sub _ _
  linarith

private lemma disc_three (ε : ℝ) :
    binaryDiscriminant (1 : ℂ) ![0, 1, (ε : ℂ)] = (ε : ℂ) ^ 2 * (1 - (ε : ℂ)) ^ 2 := by
  unfold binaryDiscriminant
  rw [one_pow, one_mul, Fin.prod_univ_three]
  have hf0 : Finset.univ.filter (fun j : Fin 3 => (0 : Fin 3) < j) = {1, 2} := by decide
  have hf1 : Finset.univ.filter (fun j : Fin 3 => (1 : Fin 3) < j) = {2} := by decide
  have hf2 : Finset.univ.filter (fun j : Fin 3 => (2 : Fin 3) < j) = ∅ := by decide
  rw [hf0, hf1, hf2]
  simp only [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2), Finset.prod_singleton,
    Finset.prod_empty, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma mahler_ge_quarter {ε : ℝ} (hε : ε ≤ 1 / 2)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (hdet : A.det = 1 ∨ A.det = -1) :
    (1 : ℝ) / 4 ≤ mahlerTransform (1 : ℂ) ![0, 1, (ε : ℂ)] A := by
  unfold mahlerTransform
  rw [norm_one, one_mul, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, sub_zero,
    one_mul]
  set a : ℝ := (A 0 0 : ℝ)
  set b : ℝ := (A 0 1 : ℝ)
  set c : ℝ := (A 1 0 : ℝ)
  set d : ℝ := (A 1 1 : ℝ)
  have hn_a : ‖((A 0 0 : ℤ) : ℂ)‖ = |a| := by
    rw [show ((A 0 0 : ℤ) : ℂ) = (a : ℂ) by simp [a], Complex.norm_real, Real.norm_eq_abs]
  have hn_b : ‖((A 0 1 : ℤ) : ℂ)‖ = |b| := by
    rw [show ((A 0 1 : ℤ) : ℂ) = (b : ℂ) by simp [b], Complex.norm_real, Real.norm_eq_abs]
  have hn_ac : ‖((A 0 0 : ℤ) : ℂ) - ((A 1 0 : ℤ) : ℂ)‖ = |a - c| := by
    rw [show ((A 0 0 : ℤ) : ℂ) - ((A 1 0 : ℤ) : ℂ) = ((a - c : ℝ) : ℂ) by simp [a, c],
      Complex.norm_real, Real.norm_eq_abs]
  have hn_bd : ‖((A 0 1 : ℤ) : ℂ) - ((A 1 1 : ℤ) : ℂ)‖ = |b - d| := by
    rw [show ((A 0 1 : ℤ) : ℂ) - ((A 1 1 : ℤ) : ℂ) = ((b - d : ℝ) : ℂ) by simp [b, d],
      Complex.norm_real, Real.norm_eq_abs]
  have hn_aec : ‖((A 0 0 : ℤ) : ℂ) - (ε : ℂ) * ((A 1 0 : ℤ) : ℂ)‖ = |a - ε * c| := by
    rw [show ((A 0 0 : ℤ) : ℂ) - (ε : ℂ) * ((A 1 0 : ℤ) : ℂ) = ((a - ε * c : ℝ) : ℂ) by
      simp [a, c], Complex.norm_real, Real.norm_eq_abs]
  have hn_bed : ‖((A 0 1 : ℤ) : ℂ) - (ε : ℂ) * ((A 1 1 : ℤ) : ℂ)‖ = |b - ε * d| := by
    rw [show ((A 0 1 : ℤ) : ℂ) - (ε : ℂ) * ((A 1 1 : ℤ) : ℂ) = ((b - ε * d : ℝ) : ℂ) by
      simp [b, d], Complex.norm_real, Real.norm_eq_abs]
  rw [hn_a, hn_b, hn_ac, hn_bd, hn_aec, hn_bed]
  have hdet_int : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 ∨ A 0 0 * A 1 1 - A 0 1 * A 1 0 = -1 := by
    simpa [Matrix.det_fin_two] using hdet
  have hab_ge : (1 : ℝ) ≤ max |a| |b| := by
    by_cases ha0 : A 0 0 = 0
    · have hb0 : A 0 1 ≠ 0 := by
        intro hb0
        rw [ha0, hb0] at hdet_int
        omega
      have hb1 : (1 : ℤ) ≤ |A 0 1| := Int.one_le_abs hb0
      have hb1' : (1 : ℝ) ≤ |b| := by
        have : ((1 : ℤ) : ℝ) ≤ ((|A 0 1| : ℤ) : ℝ) := Int.cast_le.mpr hb1
        simpa [b, Int.cast_abs] using this
      exact le_trans hb1' (le_max_right _ _)
    · have ha1 : (1 : ℤ) ≤ |A 0 0| := Int.one_le_abs ha0
      have ha1' : (1 : ℝ) ≤ |a| := by
        have : ((1 : ℤ) : ℝ) ≤ ((|A 0 0| : ℤ) : ℝ) := Int.cast_le.mpr ha1
        simpa [a, Int.cast_abs] using this
      exact le_trans ha1' (le_max_left _ _)
  have hdet_real : |a * d - b * c| = 1 := by
    rcases hdet_int with h1 | h1
    · have h2 : a * d - b * c = 1 := by
        have := congrArg (Int.cast (R := ℝ)) h1
        simpa [a, b, c, d] using this
      rw [h2, abs_one]
    · have h2 : a * d - b * c = -1 := by
        have := congrArg (Int.cast (R := ℝ)) h1
        simpa [a, b, c, d] using this
      rw [h2, abs_neg, abs_one]
  have hident : (a - c) * (b - ε * d) - (b - d) * (a - ε * c) = (1 - ε) * (a * d - b * c) := by
    ring
  have hprod_ge : (1 : ℝ) / 4 ≤ max |a - c| |b - d| * max |a - ε * c| |b - ε * d| := by
    have h1 := det_bound_aux (a - c) (b - d) (a - ε * c) (b - ε * d)
    rw [hident, abs_mul, hdet_real, mul_one, abs_of_nonneg (by linarith)] at h1
    linarith
  have hnn : 0 ≤ max |a - c| |b - d| * max |a - ε * c| |b - ε * d| :=
    mul_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))
      (le_trans (abs_nonneg _) (le_max_left _ _))
  calc (1 : ℝ) / 4 = 1 * (1 / 4) := by ring
    _ ≤ max |a| |b| * (max |a - c| |b - d| * max |a - ε * c| |b - ε * d|) :=
      mul_le_mul hab_ge hprod_ge (by norm_num) (by linarith)
    _ = max |a| |b| * max |a - c| |b - d| * max |a - ε * c| |b - ε * d| := by ring

end Mo242401Aux

open OMA.S_mo_242401 Mo242401Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_242401.main) := by
  intro h
  obtain ⟨c₀, c₁, hc₀, hc₁, hbound⟩ := h 3 (by norm_num)
  set B : ℝ := c₀ * ((1 : ℝ) / 4) ^ c₁
  have hB : 0 < B := mul_pos hc₀ (Real.rpow_pos_of_pos (by norm_num) c₁)
  set ε : ℝ := min ((1 : ℝ) / 4) (Real.sqrt B / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le_q : ε ≤ 1 / 4 := min_le_left _ _
  have hε_le_half : ε ≤ 1 / 2 := by linarith
  have hε_le_sq : ε ≤ Real.sqrt B / 2 := min_le_right _ _
  set α : Fin 3 → ℂ := ![0, 1, (ε : ℂ)]
  have hdisc_ne : binaryDiscriminant (1 : ℂ) α ≠ 0 := by
    rw [disc_three]
    apply mul_ne_zero
    · exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt hε_pos))
    · apply pow_ne_zero 2
      have h1 : (1 : ℂ) - (ε : ℂ) = ((1 - ε : ℝ) : ℂ) := by simp
      rw [h1]
      exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hmin_ge : (1 : ℝ) / 4 ≤ minMahler (1 : ℂ) α := by
    unfold minMahler
    apply le_csInf
    · exact ⟨mahlerTransform (1 : ℂ) α 1, 1, Or.inl Matrix.det_one, rfl⟩
    · rintro r ⟨A, hdet, rfl⟩
      exact mahler_ge_quarter hε_le_half A hdet
  have hpow_le : ((1 : ℝ) / 4) ^ c₁ ≤ (minMahler (1 : ℂ) α) ^ c₁ :=
    Real.rpow_le_rpow (by norm_num) hmin_ge (le_of_lt hc₁)
  have hB_le : B ≤ ‖binaryDiscriminant (1 : ℂ) α‖ :=
    le_trans (mul_le_mul_of_nonneg_left hpow_le (le_of_lt hc₀)) (hbound 1 α hdisc_ne)
  have hdisc_norm : ‖binaryDiscriminant (1 : ℂ) α‖ = ε ^ 2 * (1 - ε) ^ 2 := by
    rw [disc_three, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hε_pos, show (1 : ℂ) - (ε : ℂ) = ((1 - ε : ℝ) : ℂ) by simp,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hε_sq_lt : ε ^ 2 < B := by
    have h1 : ε ^ 2 ≤ (Real.sqrt B / 2) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hε_pos) hε_le_sq 2
    have h2 : (Real.sqrt B / 2) ^ 2 = B / 4 := by
      rw [div_pow, Real.sq_sqrt (le_of_lt hB)]
      norm_num
    linarith
  have h1m_le : (1 - ε) ^ 2 ≤ 1 := by nlinarith
  have hnorm_lt : ‖binaryDiscriminant (1 : ℂ) α‖ < B := by
    rw [hdisc_norm]
    nlinarith [sq_nonneg ε]
  linarith
