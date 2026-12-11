import OMAReductions.R_mo_441947_R2

/- Credit: @bigdegenenergy -/

open Set Polynomial
open scoped Interval Polynomial
open OMA.S_mo_441947 (shoulder)

private lemma quadratic_profile {p : ℝ[X]} {L U : ℝ}
    (hd : p.natDegree = 2) (hLU : L < U) (hL : p.eval L = 0) (hU : p.eval U = 0) :
    ∃ k : ℝ, ∀ x : ℝ, p.eval x = k * (x - L) * (U - x) := by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (show p.IsRoot L from hL)
  have hq0 : q ≠ 0 := by
    intro e
    simp [hq, e] at hd
  have hdq : q.natDegree = 1 := by
    rw [hq, natDegree_mul (X_sub_C_ne_zero L) hq0, natDegree_X_sub_C] at hd
    omega
  have hqU : q.eval U = 0 := by
    rw [hq, eval_mul, eval_sub, eval_X, eval_C] at hU
    exact (mul_eq_zero.mp hU).resolve_left (sub_ne_zero.mpr hLU.ne')
  obtain ⟨c, hc⟩ := dvd_iff_isRoot.mpr (show q.IsRoot U from hqU)
  have hc0 : c ≠ 0 := by
    intro e
    exact hq0 (by simp [hc, e])
  rw [hc, natDegree_mul (X_sub_C_ne_zero U) hc0, natDegree_X_sub_C] at hdq
  obtain ⟨b, hb⟩ := natDegree_eq_zero.mp (show c.natDegree = 0 by omega)
  refine ⟨-b, fun x => ?_⟩
  rw [hq, hc, ← hb]
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  ring

private lemma quadratic_area (k L U : ℝ) :
    (∫ x in L..U, k * (x - L) * (U - x)) = k * (U - L)^3 / 6 := by
  calc
    (∫ x in L..U, k * (x - L) * (U - x)) =
        ∫ x in L..U, (k * (U - L)) * (x - L) - k * (x - L)^2 := by
      apply intervalIntegral.integral_congr
      intro x _
      ring
    _ = ∫ y in (0 : ℝ)..(U - L), (k * (U - L)) * y - k * y^2 := by
      simpa only [sub_self] using
        (intervalIntegral.integral_comp_sub_right
          (a := L) (b := U) (fun y : ℝ => (k * (U - L)) * y - k * y^2) L)
    _ = _ := by
      have hlin : (∫ y in (0 : ℝ)..(U - L), (k * (U - L)) * y) =
          (k * (U - L)) * (((U - L)^2 - 0^2) / 2) := by
        rw [intervalIntegral.integral_const_mul _ (fun y : ℝ => y), integral_id]
      rw [intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), hlin]
      simp only [intervalIntegral.integral_const_mul, integral_pow]
      norm_num
      ring

theorem OMA.solution : OMA.R_mo_441947_R2.H1 := by
  unfold OMA.R_mo_441947_R2.H1
  constructor
  · let p : ℝ[X] := ((X - C (-1)) * (X - C 1)) * C (-1)
    have hEval (x : ℝ) : p.eval x = 1 - x^2 := by
      simp only [p, eval_mul, eval_sub, eval_X, eval_C]
      ring
    have hd : p.natDegree = 2 := by
      dsimp only [p]
      rw [natDegree_mul (mul_ne_zero (X_sub_C_ne_zero (-1)) (X_sub_C_ne_zero 1))
        (C_ne_zero.mpr (by norm_num)),
        natDegree_mul (X_sub_C_ne_zero (-1)) (X_sub_C_ne_zero 1)]
      simp only [natDegree_X_sub_C, natDegree_C, Nat.reduceAdd]
    have hEdge (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : shoulder 1 s ≤ 1 - s^2 := by
      have h : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
      simp [shoulder, max_eq_right h]
      nlinarith only [mul_nonneg hs.1 h]
    refine ⟨p, 0, -1, 1, hd, ((Splits.X_sub_C _).mul (Splits.X_sub_C _)).mul (Splits.C _),
      ⟨by norm_num, by norm_num⟩, le_rfl, le_rfl, by norm_num [hEval], by norm_num [hEval],
      ?_, by norm_num [hEval], ?_, ?_, ?_⟩
    · intro x hx
      rw [hEval, show 1 - x^2 = (x - (-1)) * (1 - x) by ring]
      exact mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
    · intro s hs
      simpa [hEval] using hEdge s (by simpa using hs)
    · intro s hs
      simpa [hEval] using hEdge s (by simpa using hs)
    · have hArea : (∫ x in (-1 : ℝ)..1, p.eval x) = 4 / 3 := by
        convert quadratic_area 1 (-1) 1 using 1
        · apply intervalIntegral.integral_congr
          intro x _
          change p.eval x = _
          rw [hEval]
          ring
        · norm_num
      rw [hArea]
      norm_num
  · intro r hr
    obtain ⟨p, a, L, U, hd, _, ha, hL, hU, hrootL, hrootU, _, hpeak, _, _, rfl⟩ := hr
    have hwidth : 2 ≤ U - L := by linarith
    obtain ⟨k, hk⟩ := quadratic_profile hd (by linarith) hrootL hrootU
    rw [hk] at hpeak
    have hkpos : 0 < k := by
      by_contra! h
      have hprod := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr (hL.trans ha.1)))
        (sub_nonneg.mpr (ha.2.trans hU))
      linarith
    have hsq : 4 ≤ k * (U - L)^2 := by
      nlinarith only [hpeak, mul_nonneg hkpos.le (sq_nonneg (2*a - L - U))]
    have harea : (4 : ℝ) / 3 ≤ ∫ x in L..U, p.eval x := by
      simp_rw [hk]
      rw [quadratic_area]
      have hmul := mul_le_mul_of_nonneg_right hsq (show 0 ≤ U - L by linarith)
      nlinarith only [hmul, hwidth]
    apply (div_le_iff₀ (show 0 < ∫ x in L..U, p.eval x by linarith)).mpr
    linarith
