import OMAStatements.S_mo_431581

namespace WahbaCounterexample

open Matrix BigOperators OMA.S_mo_431581

def v : Fin 3 → Fin 3 → ℝ := ![![4, 3, 0], ![3, 4, 0], ![1, 2, 3]]

def u : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

lemma u_unit (k : Fin 3) : dotProduct (u k) (u k) = 1 := by
  fin_cases k <;> norm_num [u, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

lemma rotation_zero (θ : ℝ) :
    axisRotate (u 0) θ (v 0) = ![4, 3 * Real.cos θ, 3 * Real.sin θ] := by
  funext i
  fin_cases i <;> norm_num [axisRotate, cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, u, v] <;> ring

lemma rotation_one (θ : ℝ) :
    axisRotate (u 1) θ (v 1) = ![3 * Real.cos θ, 4, -(3 * Real.sin θ)] := by
  funext i
  fin_cases i <;> norm_num [axisRotate, cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, u, v] <;> ring

lemma preserves_dot (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1)
    (p q : Fin 3 → ℝ) : dotProduct (R.mulVec p) (R.mulVec q) = dotProduct p q := by
  have h : R.mulVec p = Matrix.vecMul p R.transpose := by
    rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  rw [h, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]

lemma closest {a b c d : ℝ} (hp : a ^ 2 + b ^ 2 = 9) (hq : c ^ 2 + d ^ 2 = 9)
    (hd : 4 * c + 4 * a + b * d = 24) : a = 3 ∧ b = 0 ∧ c = 3 ∧ d = 0 := by
  have h : (4 / 3) * ((a - 3) ^ 2 + (c - 3) ^ 2) +
      (b - d) ^ 2 + (b ^ 2 + d ^ 2) / 3 = 0 := by
    linear_combination (4 / 3) * hp + (4 / 3) * hq - 2 * hd
  have hb : b = 0 := by
    nlinarith [sq_nonneg (a - 3), sq_nonneg (c - 3), sq_nonneg (b - d), sq_nonneg b, sq_nonneg d]
  have hd' : d = 0 := by
    nlinarith [sq_nonneg (a - 3), sq_nonneg (c - 3), sq_nonneg (b - d), sq_nonneg b, sq_nonneg d]
  have ha : a = 3 := by
    nlinarith [sq_nonneg (a - 3), sq_nonneg (c - 3), sq_nonneg (b - d), sq_nonneg b, sq_nonneg d]
  have hc : c = 3 := by
    nlinarith [sq_nonneg (a - 3), sq_nonneg (c - 3), sq_nonneg (b - d), sq_nonneg b, sq_nonneg d]
  exact ⟨ha, hb, hc, hd'⟩

lemma eq_one_of_fixes (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1)
    (hdet : R.det = 1) (h0 : R.mulVec (v 0) = v 0) (h1 : R.mulVec (v 1) = v 1) : R = 1 := by
  have hcols (i : Fin 3) : R i 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 0 ∧
      R i 1 = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 1 := by
    have h0i := congrFun h0 i
    have h1i := congrFun h1 i
    fin_cases i <;>
      norm_num [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Matrix.one_apply] at * <;>
      constructor <;> linarith
  have h02 : R 0 2 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 2) hR
    norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, (hcols 0).1, (hcols 1).1,
      (hcols 2).1, Matrix.one_apply, Fin.ext_iff] at h
    exact h
  have h12 : R 1 2 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 2) hR
    norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, (hcols 0).2, (hcols 1).2,
      (hcols 2).2, Matrix.one_apply, Fin.ext_iff] at h
    exact h
  have h22 : R 2 2 = 1 := by
    simpa [Matrix.det_fin_three, (hcols 0).1, (hcols 0).2, (hcols 1).1,
      (hcols 1).2, (hcols 2).1, (hcols 2).2, Matrix.one_apply] using hdet
  ext i j
  fin_cases j
  · exact (hcols i).1
  · exact (hcols i).2
  · fin_cases i
    · exact h02
    · exact h12
    · exact h22

end WahbaCounterexample

open Matrix BigOperators OMA.S_mo_431581 WahbaCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_431581.main) := by
  intro claim
  obtain ⟨R, θ, hR, hdet, hne, _, hj⟩ := claim v u u_unit
  have hfit (k : Fin 3) : R.mulVec (axisRotate (u k) (θ k) (v k)) = v k := by
    have hk := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hj k (Finset.mem_univ k)
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hk i (Finset.mem_univ i)
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hi)).symm
  have hd := preserves_dot R hR (axisRotate (u 0) (θ 0) (v 0)) (axisRotate (u 1) (θ 1) (v 1))
  rw [hfit 0, hfit 1, rotation_zero, rotation_one] at hd
  have hp : (3 * Real.cos (θ 0)) ^ 2 + (3 * Real.sin (θ 0)) ^ 2 = 9 := by
    nlinarith [Real.sin_sq_add_cos_sq (θ 0)]
  have hq : (3 * Real.cos (θ 1)) ^ 2 + (-(3 * Real.sin (θ 1))) ^ 2 = 9 := by
    nlinarith [Real.sin_sq_add_cos_sq (θ 1)]
  have hd' : 4 * (3 * Real.cos (θ 1)) + 4 * (3 * Real.cos (θ 0)) +
      (3 * Real.sin (θ 0)) * (-(3 * Real.sin (θ 1))) = 24 := by
    norm_num [v, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hd
    linear_combination -hd
  obtain ⟨ha, hb, hc, hd⟩ := closest hp hq hd'
  have hw0 : axisRotate (u 0) (θ 0) (v 0) = v 0 := by rw [rotation_zero, ha, hb]; rfl
  have hw1 : axisRotate (u 1) (θ 1) (v 1) = v 1 := by rw [rotation_one, hc, hd]; rfl
  apply hne (eq_one_of_fixes R hR hdet ?_ ?_)
  · simpa only [hw0] using hfit 0
  · simpa only [hw1] using hfit 1
