import OMAStatements.S_mo_204138
import Mathlib

open OMA.S_mo_204138

theorem OMA.solution : type_of% @OMA.S_mo_204138.main := by
  intro ε hε1 hε2
  have h3 : 0 < 3 * ε - 1 := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (1 + ε) / (3 * ε - 1) := ⟨_, rfl⟩
  have hMr : M ε = r ^ 2 := by rw [hr]; rfl
  have hrel : r * (3 * ε - 1) = 1 + ε := by rw [hr]; exact div_mul_cancel₀ _ h3.ne'
  have hr1 : 1 < r := by rw [hr, lt_div_iff₀ h3]; linarith
  have hr3 : r ≤ 3 := by rw [hr, div_le_iff₀ h3]; linarith
  rw [hMr]
  have hM1 : 1 < r ^ 2 := by nlinarith
  have hM0 : 0 < r ^ 2 := by linarith
  refine ⟨fun n S0 S1 f _ _ h0 h1 _ => ?_, fun n S0 S1 f _ _ h0 h1 => ?_⟩
  · have hpos : 0 < 1 - 1 / r ^ 2 := by
      rw [sub_pos, div_lt_one hM0]; exact hM1
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos hε2
    have hd : ε ^ (2 * k) < 1 - 1 / r ^ 2 :=
      lt_of_le_of_lt (pow_le_pow_of_le_one (by linarith) hε2.le (by omega)) hk
    refine ⟨k, Polynomial.C (r ^ 2) * (1 - (1 - Polynomial.X) ^ (2 * k)), hd, ?_, ?_, ?_, ?_⟩
    · compute_degree!
    · simp
    · intro v hv
      simp [h0 v hv]
    · intro v hv
      obtain ⟨hl, hu⟩ := h1 v hv
      set y := evalVertex f v
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hsq : (1 - y) ^ 2 ≤ ε ^ 2 := by nlinarith
      have ht0 : 0 ≤ (1 - y) ^ (2 * k) := by rw [pow_mul]; positivity
      have ht : (1 - y) ^ (2 * k) ≤ ε ^ (2 * k) := by
        rw [pow_mul, pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) hsq k
      constructor
      · have h4 : 1 / r ^ 2 < 1 - (1 - y) ^ (2 * k) := by linarith
        calc (1 : ℝ) = r ^ 2 * (1 / r ^ 2) := by field_simp
          _ ≤ r ^ 2 * (1 - (1 - y) ^ (2 * k)) := by gcongr
      · nlinarith
  · have e1 : (1 - ε) * (3 * r - 1) = 2 * r - 2 := by linear_combination (-1 : ℝ) * hrel
    have e2 : (1 + ε) * (3 * r - 1) = 4 * r := by linear_combination hrel
    have poly : (2 * r - 2) * (1 + r ^ 2) ^ 2 ≤ 16 * r ^ 3 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hr1.le) (sub_nonneg.2 hr3),
        mul_nonneg (mul_nonneg (sub_nonneg.2 hr1.le) (sub_nonneg.2 hr3)) (sub_nonneg.2 hr1.le),
        mul_nonneg (mul_nonneg (sub_nonneg.2 hr1.le) (sub_nonneg.2 hr3)) (sq_nonneg r),
        mul_nonneg (mul_nonneg (sub_nonneg.2 hr1.le) (sub_nonneg.2 hr3)) (pow_nonneg (by linarith : (0:ℝ) ≤ r) 3)]
    have key : (1 - ε) * (1 + r ^ 2) ^ 2 ≤ 4 * r ^ 2 * (1 + ε) := by
      have h3r : 0 < 3 * r - 1 := by linarith
      refine le_of_mul_le_mul_right ?_ h3r
      have l : (1 - ε) * (1 + r ^ 2) ^ 2 * (3 * r - 1) = (2 * r - 2) * (1 + r ^ 2) ^ 2 := by
        linear_combination (1 + r ^ 2) ^ 2 * e1
      have rr : 4 * r ^ 2 * (1 + ε) * (3 * r - 1) = 16 * r ^ 3 := by
        linear_combination 4 * r ^ 2 * e2
      rw [l, rr]; exact poly
    have hk0 : 0 ≤ (1 - ε) / r ^ 2 := div_nonneg (by linarith) hM0.le
    have hkM : (1 - ε) / r ^ 2 * r ^ 2 = 1 - ε := div_mul_cancel₀ _ hM0.ne'
    refine ⟨Polynomial.C ((1 - ε) / r ^ 2) * Polynomial.X *
      (Polynomial.C (1 + r ^ 2) - Polynomial.X), ?_, ?_, ?_, ?_⟩
    · compute_degree!
    · simp
    · intro v hv
      simp [h0 v hv]
    · intro v hv
      obtain ⟨hl, hu⟩ := h1 v hv
      set y := evalVertex f v
      set k := (1 - ε) / r ^ 2
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
      constructor
      · nlinarith [mul_nonneg (mul_nonneg hk0 (sub_nonneg.2 hl)) (sub_nonneg.2 hu)]
      · have hy : y * (1 + r ^ 2 - y) ≤ (1 + r ^ 2) ^ 2 / 4 := by
          nlinarith [sq_nonneg (y - (1 + r ^ 2) / 2)]
        have hb : k * ((1 + r ^ 2) ^ 2 / 4) ≤ 1 + ε := by
          rw [show k * ((1 + r ^ 2) ^ 2 / 4) = (1 - ε) * (1 + r ^ 2) ^ 2 / (4 * r ^ 2) by
            simp only [k]; field_simp]
          rw [div_le_iff₀ (by positivity)]; linarith
        calc k * y * (1 + r ^ 2 - y) = k * (y * (1 + r ^ 2 - y)) := by ring
          _ ≤ k * ((1 + r ^ 2) ^ 2 / 4) := by gcongr
          _ ≤ 1 + ε := hb
