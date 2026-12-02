import OMAStatements.S_mo_497414
import Mathlib

open scoped RealInnerProductSpace

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_497414.main := by
  intro n p₁ p₂ p₃ hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃
  let a := ‖p₁ - p₂‖
  let b := ‖p₁ - p₃‖
  let c := ‖p₂ - p₃‖
  let r := Real.sqrt 3
  have hr : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr₂ : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha : 0 < a := norm_pos_iff.mpr (sub_ne_zero.mpr h₁₂)
  have hb : 0 < b := norm_pos_iff.mpr (sub_ne_zero.mpr h₁₃)
  have hc : 0 < c := norm_pos_iff.mpr (sub_ne_zero.mpr h₂₃)
  have hnorm : a ^ 2 + b ^ 2 + c ^ 2 + ‖p₁ + p₂ + p₃‖ ^ 2 = 9 := by
    dsimp [a, b, c]
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, norm_add_sq_real,
      norm_add_sq_real, inner_add_left, hp₁, hp₂, hp₃]
    ring
  have hdist : a + b + c ≤ 3 * r := by
    have hsq : (a + b + c) ^ 2 ≤ (3 * r) ^ 2 := by
      nlinarith only [hnorm, hr₂, sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (b-c),
        sq_nonneg ‖p₁ + p₂ + p₃‖]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  let error (u : ℝ) := (u - r) ^ 2 / (3 * u)
  have tangent (u : ℝ) (hu : 0 < u) : 1 / u = (2 * r - u) / 3 + error u := by
    dsimp [error]
    field_simp [hu.ne']
    nlinarith only [hr₂, congrArg (fun s => s * u) hr₂]
  have residual (u : ℝ) (hu : 0 < u) : 0 ≤ error u := by
    dsimp [error]
    positivity
  have hta := tangent a ha
  have htb := tangent b hb
  have htc := tangent c hc
  have hnon₁ := residual a ha
  have hnon₂ := residual b hb
  have hnon₃ := residual c hc
  change r ≤ 1/a + 1/b + 1/c ∧
    (1/a + 1/b + 1/c = r ↔ p₁ + p₂ + p₃ = 0)
  refine ⟨by linarith only [hta, htb, htc, hdist, hnon₁, hnon₂, hnon₃], ?_⟩
  constructor
  · intro h
    have hzero (u : ℝ) (hu : 0 < u) (hz : error u = 0) : u = r := by
      have hz' : (u-r)^2 = 0 :=
        (div_eq_zero_iff.mp hz).resolve_right (by positivity)
      nlinarith only [hz']
    have ha' := hzero a ha (by linarith only [h, hta, htb, htc, hdist, hnon₁, hnon₂, hnon₃])
    have hb' := hzero b hb (by linarith only [h, hta, htb, htc, hdist, hnon₁, hnon₂, hnon₃])
    have hc' := hzero c hc (by linarith only [h, hta, htb, htc, hdist, hnon₁, hnon₂, hnon₃])
    rw [ha', hb', hc', hr₂] at hnorm
    exact norm_eq_zero.mp (by nlinarith only [hnorm, norm_nonneg (p₁+p₂+p₃)])
  · intro h
    have side (x y z : EuclideanSpace ℝ (Fin (n+1))) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
        (hz : ‖z‖ = 1) (hxyz : x + y + z = 0) : ‖x-y‖ = r := by
      have hxy : x + y = -z := by
        calc
          _ = x + y + z - z := by abel
          _ = _ := by rw [hxyz]; simp
      have hsum := norm_add_sq_real x y
      rw [hxy, norm_neg, hx, hy, hz] at hsum
      have hd : ‖x-y‖ ^ 2 = 3 := by
        rw [norm_sub_sq_real, hx, hy]
        linarith
      calc
        _ = Real.sqrt (‖x-y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ = r := congrArg Real.sqrt hd
    have ha' : a = r := side p₁ p₂ p₃ hp₁ hp₂ hp₃ h
    have hb' : b = r := side p₁ p₃ p₂ hp₁ hp₃ hp₂ (by rwa [add_right_comm])
    have hc' : c = r := side p₂ p₃ p₁ hp₂ hp₃ hp₁ (by rwa [add_comm (p₂ + p₃), ← add_assoc])
    rw [ha', hb', hc']
    field_simp [hr.ne']
    nlinarith only [hr₂]
