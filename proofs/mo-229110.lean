import OMAStatements.S_mo_229110

open OMA.S_mo_229110

namespace OMA.Mo229110

noncomputable def rotate (a : ℂ) (x : C3) : C3 :=
  fun i => if i = 0 then a * x i else x i

lemma conj_phase (a : ℂ) (h : Complex.normSq a = 1) :
    (starRingEnd ℂ) a * a = 1 := by
  rw [Complex.normSq_apply] at h
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im] <;>
    linarith

noncomputable def phaseEquiv (a : ℂ) (h : Complex.normSq a = 1) : C3 ≃ₗ[ℝ] C3 where
  toFun := rotate a
  invFun := rotate ((starRingEnd ℂ) a)
  left_inv x := by
    funext i
    by_cases hi : i = 0
    · simp [rotate, hi, ← mul_assoc, conj_phase a h]
    · simp [rotate, hi]
  right_inv x := by
    funext i
    by_cases hi : i = 0
    · have ha : a * (starRingEnd ℂ) a = 1 := (mul_comm _ _).trans (conj_phase a h)
      simp [rotate, hi, ← mul_assoc, ha]
    · simp [rotate, hi]
  map_add' x y := by
    funext i
    by_cases hi : i = 0 <;> simp [rotate, hi, mul_add]
  map_smul' r x := by
    funext i
    by_cases hi : i = 0 <;>
      simp [rotate, hi, Algebra.smul_def, mul_left_comm]

lemma metric_rotate (a : ℂ) (h : Complex.normSq a = 1) (x y : C3) :
    metric (rotate a x) (rotate a y) = metric x y := by
  unfold metric
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h0 : i = 0
  · have ha : a * (starRingEnd ℂ) a = 1 := (mul_comm _ _).trans (conj_phase a h)
    simp only [rotate, h0, if_pos, map_mul]
    rw [mul_mul_mul_comm a, ha, one_mul]
  · simp [rotate, h0]

lemma kahler_rotate (a : ℂ) (h : Complex.normSq a = 1) (x y : C3) :
    kahler (rotate a x) (rotate a y) = kahler x y := by
  unfold kahler
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h0 : i = 0
  · simp only [rotate, h0, if_pos, map_mul]
    rw [mul_mul_mul_comm ((starRingEnd ℂ) a), conj_phase a h, one_mul]
  · simp [rotate, h0]

lemma volume_rotate (a : ℂ) (x y z : C3) :
    volume (rotate a x) (rotate a y) (rotate a z) = a * volume x y z := by
  simp [volume, Matrix.det_fin_three, Matrix.of_apply, rotate, show (2 : Fin 3) ≠ 0 by decide]
  ring

noncomputable def coordEquiv : (C3 × ℝ) ≃ₗ[ℝ] R7 where
  toFun := coords
  invFun v := (![⟨v 0, v 1⟩, ⟨v 2, v 3⟩, ⟨v 4, v 5⟩], v 6)
  left_inv v := by
    rcases v with ⟨z, t⟩
    apply Prod.ext
    · funext i
      fin_cases i <;> rfl
    · rfl
  right_inv v := by
    funext i
    fin_cases i <;> rfl
  map_add' x y := by
    funext i
    fin_cases i <;> rfl
  map_smul' r x := by
    funext i
    fin_cases i
    · change (r • x.1 0).re = r * (x.1 0).re
      simp
    · change (r • x.1 0).im = r * (x.1 0).im
      simp
    · change (r • x.1 1).re = r * (x.1 1).re
      simp
    · change (r • x.1 1).im = r * (x.1 1).im
      simp
    · change (r • x.1 2).re = r * (x.1 2).re
      simp
    · change (r • x.1 2).im = r * (x.1 2).im
      simp
    · rfl

@[local simp] lemma coord_zero (u : C3 × ℝ) : coords u 0 = (u.1 0).re := rfl
@[local simp] lemma coord_one (u : C3 × ℝ) : coords u 1 = (u.1 0).im := rfl
@[local simp] lemma coord_two (u : C3 × ℝ) : coords u 2 = (u.1 1).re := rfl
@[local simp] lemma coord_three (u : C3 × ℝ) : coords u 3 = (u.1 1).im := rfl
@[local simp] lemma coord_four (u : C3 × ℝ) : coords u 4 = (u.1 2).re := rfl
@[local simp] lemma coord_five (u : C3 × ℝ) : coords u 5 = (u.1 2).im := rfl
@[local simp] lemma coord_six (u : C3 × ℝ) : coords u 6 = u.2 := rfl

set_option maxHeartbeats 1000000 in
lemma positive_coords (u v w : C3 × ℝ) :
    kahler u.1 v.1 * w.2 + kahler v.1 w.1 * u.2 + kahler w.1 u.1 * v.2 +
      (volume u.1 v.1 w.1).re = positive (coords u) (coords v) (coords w) := by
  simp [kahler, Fin.sum_univ_three, volume, Matrix.det_fin_three, Matrix.of_apply,
    positive, wedge3, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.sub_re]
  ring

end OMA.Mo229110

open OMA.Mo229110

theorem OMA.solution : type_of% @OMA.S_mo_229110.main := by
  intro M V _ _ g ω Ω hex phase hphase p
  obtain ⟨e, hg, hω, hΩ⟩ := hex p
  let f := e.trans (phaseEquiv phase hphase)
  have hfg (x y : V p) : g p x y = metric (f x) (f y) := by
    rw [hg]
    exact (metric_rotate phase hphase (e x) (e y)).symm
  have hfω (x y : V p) : ω p x y = kahler (f x) (f y) := by
    rw [hω]
    exact (kahler_rotate phase hphase (e x) (e y)).symm
  have hfΩ (x y z : V p) : phase * Ω p x y z = volume (f x) (f y) (f z) := by
    rw [hΩ]
    exact (volume_rotate phase (e x) (e y) (e z)).symm
  refine ⟨⟨f, hfg, hfω, hfΩ⟩,
    ⟨(f.prodCongr (LinearEquiv.refl ℝ ℝ)).trans coordEquiv, ?_⟩⟩
  intro u v w
  rw [hfω, hfω, hfω, hfΩ]
  exact positive_coords (f u.1, u.2) (f v.1, v.2) (f w.1, w.2)
