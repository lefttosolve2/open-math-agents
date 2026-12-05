import OMAStatements.S_mo_223775

namespace OMA.P_mo_223775

open OMA.S_mo_223775

private lemma hadamard_three (u v w : Fin 3 → ℝ) :
    |Matrix.det (Matrix.of ![u, v, w])| ≤ len u * len v * len w := by
  have hsq : (Matrix.det (Matrix.of ![u, v, w])) ^ 2 ≤
      (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) *
        (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    set c0 := v 1 * w 2 - v 2 * w 1
    set c1 := v 2 * w 0 - v 0 * w 2
    set c2 := v 0 * w 1 - v 1 * w 0
    have hid :
        (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) *
          (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) -
        (u 0 * v 1 * w 2 - u 0 * v 2 * w 1 - u 1 * v 0 * w 2 + u 1 * v 2 * w 0 +
          u 2 * v 0 * w 1 - u 2 * v 1 * w 0) ^ 2 =
        (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (v 0 * w 0 + v 1 * w 1 + v 2 * w 2) ^ 2 +
        (u 0 * c1 - u 1 * c0) ^ 2 + (u 0 * c2 - u 2 * c0) ^ 2 + (u 1 * c2 - u 2 * c1) ^ 2 := by
      dsimp only [c0, c1, c2]
      ring
    have hnn : 0 ≤ (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (v 0 * w 0 + v 1 * w 1 + v 2 * w 2) ^ 2 +
        (u 0 * c1 - u 1 * c0) ^ 2 + (u 0 * c2 - u 2 * c0) ^ 2 + (u 1 * c2 - u 2 * c1) ^ 2 := by
      positivity
    linarith
  have hlen_sq : (len u * len v * len w) ^ 2 =
      (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) *
        (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by
    unfold len
    have hu : 0 ≤ u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by positivity
    have hv : 0 ≤ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by positivity
    have hw : 0 ≤ w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by positivity
    calc
      (Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) *
          Real.sqrt (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) ^ 2
          = (Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2)) ^ 2 *
            (Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) ^ 2 *
            (Real.sqrt (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sq_sqrt hw]
  have hnn : 0 ≤ len u * len v * len w := by
    unfold len; positivity
  rw [← hlen_sq] at hsq
  exact abs_le_of_sq_le_sq hsq hnn

private lemma amgm_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) : a * b * c ≤ 1 / 27 := by
  have hid : (a + b + c) ^ 3 - 27 * (a * b * c) =
      (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 +
      3 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by ring
  have hnn : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 +
      3 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by positivity
  rw [hsum] at hid hnn
  linarith

theorem solution :
    (∀ A B C D : Fin 3 → ℝ, len (B - A) + len (C - B) + len (D - C) = 1 →
      |Matrix.det (Matrix.of ![B - A, C - A, D - A])| / 6 ≤ 1 / 162) ∧
    (∃ A B C D : Fin 3 → ℝ, len (B - A) + len (C - B) + len (D - C) = 1 ∧
      |Matrix.det (Matrix.of ![B - A, C - A, D - A])| / 6 = 1 / 162) ∧
    (∀ O A B C : Fin 3 → ℝ, len (A - O) + len (B - O) + len (C - O) = 1 →
      |Matrix.det (Matrix.of ![A - O, B - O, C - O])| / 6 ≤ 1 / 162) ∧
    (∃ O A B C : Fin 3 → ℝ, len (A - O) + len (B - O) + len (C - O) = 1 ∧
      |Matrix.det (Matrix.of ![A - O, B - O, C - O])| / 6 = 1 / 162) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B C D hsum
    have hdet : Matrix.det (Matrix.of ![B - A, C - A, D - A]) =
        Matrix.det (Matrix.of ![B - A, C - B, D - C]) := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.sub_apply]
      ring
    rw [hdet]
    have h1 := hadamard_three (B - A) (C - B) (D - C)
    have h2 := amgm_three (a := len (B - A)) (b := len (C - B)) (c := len (D - C))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hsum
    linarith
  · refine ⟨![0, 0, 0], ![1 / 3, 0, 0], ![1 / 3, 1 / 3, 0], ![1 / 3, 1 / 3, 1 / 3], ?_, ?_⟩
    · simp only [len, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      norm_num
    · simp only [Matrix.det_fin_three, Matrix.of_apply, Pi.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      norm_num
  · intro O A B C hsum
    have h1 := hadamard_three (A - O) (B - O) (C - O)
    have h2 := amgm_three (a := len (A - O)) (b := len (B - O)) (c := len (C - O))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hsum
    linarith
  · refine ⟨![0, 0, 0], ![1 / 3, 0, 0], ![0, 1 / 3, 0], ![0, 0, 1 / 3], ?_, ?_⟩
    · simp only [len, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      norm_num
    · simp only [Matrix.det_fin_three, Matrix.of_apply, Pi.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      norm_num

end OMA.P_mo_223775

theorem OMA.solution : type_of% @OMA.S_mo_223775.main := OMA.P_mo_223775.solution
