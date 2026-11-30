import OMAStatements.S_mo_416182
import Mathlib

open OMA.S_mo_416182 in
theorem OMA.solution : type_of% @OMA.S_mo_416182.main := by
  intro N hN
  have hdet : ∀ u : Mat ℤ, (toReal u).det = ((u.det : ℤ) : ℝ) := by
    intro u
    simp [toReal, Matrix.det_fin_two]
  have hneg : ∀ u : Mat ℤ, toReal (-u) = -toReal u := by
    intro u; ext i j; simp [toReal]
  refine ⟨?_, ?_⟩
  · intro a b ha hb
    constructor
    · rintro ⟨u, h1, h2, h3⟩
      exact ⟨1, u, one_ne_zero, Or.inl h1, h2, by rw [h3]; simp⟩
    · rintro ⟨t, u, ht, hu, h2, h3⟩
      have hd : b.det = t ^ 2 * ((u.det : ℤ) : ℝ) * a.det := by
        rw [h3, Matrix.det_smul, Matrix.det_mul, hdet]; simp [pow_two]; ring
      rw [hb, ha] at hd
      have ht2 : 0 < t ^ 2 := by positivity
      rcases hu with hu | hu
      · rw [hu] at hd
        simp at hd
        have : t = 1 ∨ t = -1 := by
          have : (t - 1) * (t + 1) = 0 := by nlinarith
          rcases mul_eq_zero.mp this with h | h
          · left; linarith
          · right; linarith
        rcases this with rfl | rfl
        · exact ⟨u, hu, h2, by rw [h3]; simp⟩
        · refine ⟨-u, ?_, ?_, ?_⟩
          · rw [Matrix.det_neg]; simp [hu]
          · simpa using h2
          · rw [h3, hneg]; simp
      · rw [hu] at hd
        simp at hd
        linarith
  · intro b hb
    have hbd : |b.det| ≠ 0 := abs_ne_zero.mpr hb
    have hs : 0 < Real.sqrt |b.det| := Real.sqrt_pos.mpr (abs_pos.mpr hb)
    have hss : Real.sqrt |b.det| * Real.sqrt |b.det| = |b.det| := Real.mul_self_sqrt (abs_nonneg _)
    set s := Real.sqrt |b.det| with hsdef
    rcases lt_or_gt_of_ne hb with hneg' | hpos
    · let u : Mat ℤ := !![1, 0; 0, -1]
      refine ⟨s⁻¹ • (toReal u * b), ?_, s, u, hs.ne', Or.inr (by simp [u, Matrix.det_fin_two]), by simp [u], ?_⟩
      · rw [Matrix.det_smul, Matrix.det_mul, hdet]
        simp [u, Matrix.det_fin_two]
        rw [abs_of_neg hneg', Matrix.det_fin_two] at hss
        field_simp
        nlinarith
      · have : toReal u * toReal u = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [u, toReal, Matrix.mul_apply, Fin.sum_univ_two]
        rw [Matrix.mul_smul, ← Matrix.mul_assoc, this, smul_smul]
        simp [mul_inv_cancel₀ hs.ne']
    · let u : Mat ℤ := 1
      refine ⟨s⁻¹ • (toReal u * b), ?_, s, u, hs.ne', Or.inl (by simp [u]), by simp [u], ?_⟩
      · rw [Matrix.det_smul, Matrix.det_mul, hdet]
        simp [u, Matrix.det_fin_two]
        rw [abs_of_pos hpos] at hss
        field_simp
        rw [Matrix.det_fin_two] at hss
        nlinarith
      · have : toReal u = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [u, toReal]
        rw [this]; simp [smul_smul, mul_inv_cancel₀ hs.ne']
