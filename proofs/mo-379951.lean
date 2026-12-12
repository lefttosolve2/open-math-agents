import OMAStatements.S_mo_379951
import Mathlib

-- Disproof of mo-379951 (as formalized)
-- Credit: @shingokmg
-- Method: translate a fixed smooth bump far from the origin. ‖u'‖₂ and ‖u‖₂ are translation
-- invariant while ‖x u‖₂ grows linearly in the shift, so no constant C can work.

namespace OMA.P_mo_379951

open MeasureTheory

theorem disproof_aux :
    ¬ ∃ C : ℝ, ∀ u : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
      Real.sqrt (∫ x : ℝ, (deriv u x) ^ 2) * Real.sqrt (∫ x : ℝ, (x * u x) ^ 2) ≤
        C * ∫ x : ℝ, (u x) ^ 2 := by
  rintro ⟨C, hC⟩
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hbc : ContDiff ℝ (⊤ : ℕ∞) (b : ℝ → ℝ) := b.contDiff
  have hb1 : ContDiff ℝ 1 (b : ℝ → ℝ) := b.contDiff
  have hbs : HasCompactSupport (b : ℝ → ℝ) := b.hasCompactSupport
  have hcont : Continuous (b : ℝ → ℝ) := b.continuous
  have hdcont : Continuous (deriv (b : ℝ → ℝ)) := hb1.continuous_deriv le_rfl
  have hb0 : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
  have hb2 : b 2 = 0 := b.zero_of_le_dist (by simp [b])
  have hzero : ∀ y : ℝ, b y ≠ 0 → |y| < 2 := by
    intro y hy
    by_contra h
    push_neg at h
    exact hy (b.zero_of_le_dist (by simpa [b, Real.dist_eq] using h))
  -- M = ∫ b², D = ∫ (b')²
  set M := ∫ x : ℝ, (b x) ^ 2 with hM
  set D := ∫ x : ℝ, (deriv (b : ℝ → ℝ) x) ^ 2 with hD
  have hMpos : 0 < M :=
    Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) (hcont.pow 2)
      (hbs.comp_left (g := fun y : ℝ => y ^ 2) (by norm_num)) (fun x => by positivity) (by simp [hb0])
  have hderiv : ∃ c, deriv (b : ℝ → ℝ) c ≠ 0 := by
    obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope (b : ℝ → ℝ) (show (0:ℝ) < 2 by norm_num)
      hcont.continuousOn (fun x _ => (hb1.differentiable (by norm_num) x).differentiableWithinAt)
    exact ⟨c, by rw [hc, hb0, hb2]; norm_num⟩
  obtain ⟨c, hc⟩ := hderiv
  have hdsupp : HasCompactSupport (deriv (b : ℝ → ℝ)) := hbs.deriv
  have hDpos : 0 < D :=
    Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := c) (hdcont.pow 2)
      (hdsupp.comp_left (g := fun y : ℝ => y ^ 2) (by norm_num)) (fun x => by positivity) (by simpa using hc)
  -- translate by a
  set a : ℝ := 3 + (|C| + 1) * Real.sqrt M / Real.sqrt D with ha
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.2 hMpos
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.2 hDpos
  let u : ℝ → ℝ := fun x => b (x - a)
  have hus : HasCompactSupport u :=
    hbs.comp_isClosedEmbedding (Homeomorph.subRight a).isClosedEmbedding
  have hu := hC u (hbc.comp (contDiff_id.sub contDiff_const))
    (hbs.comp_isClosedEmbedding (Homeomorph.subRight a).isClosedEmbedding)
  have hDu : ∫ x : ℝ, (deriv u x) ^ 2 = D := by
    simp only [u, deriv_comp_sub_const]
    exact integral_sub_right_eq_self (fun x => (deriv (b : ℝ → ℝ) x) ^ 2) a
  have hMu : ∫ x : ℝ, (u x) ^ 2 = M := by
    simp only [u]
    exact integral_sub_right_eq_self (fun x => (b x) ^ 2) a
  have hXu : (a - 2) ^ 2 * M ≤ ∫ x : ℝ, (x * u x) ^ 2 := by
    have hi1 : Integrable (fun x : ℝ => (a - 2) ^ 2 * (u x) ^ 2) := by
      refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
      exact hus.comp_left (g := fun y : ℝ => (a - 2) ^ 2 * y ^ 2) (by simp)
    have hi2 : Integrable (fun x : ℝ => (x * u x) ^ 2) := by
      refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
      have h' : HasCompactSupport (fun x : ℝ => x * u x) := by
        simpa [Pi.mul_def] using hus.mul_left (f := fun x : ℝ => x)
      exact h'.comp_left (g := fun y : ℝ => y ^ 2) (by simp)
    calc (a - 2) ^ 2 * M = ∫ x : ℝ, (a - 2) ^ 2 * (u x) ^ 2 := by
          rw [integral_const_mul, hMu]
      _ ≤ ∫ x : ℝ, (x * u x) ^ 2 := by
          refine integral_mono hi1 hi2 (fun x => ?_)
          by_cases h0 : u x = 0
          · simp [h0]
          · have := hzero (x - a) h0
            have hx : a - 2 ≤ x := by
              have := (abs_lt.1 this).1; linarith
            have ha2 : 0 ≤ a - 2 := by
              have : 0 ≤ (|C| + 1) * Real.sqrt M / Real.sqrt D := by positivity
              linarith
            have : (a - 2) ^ 2 ≤ x ^ 2 := by nlinarith
            calc (a - 2) ^ 2 * u x ^ 2 ≤ x ^ 2 * u x ^ 2 :=
                  mul_le_mul_of_nonneg_right this (sq_nonneg _)
              _ = (x * u x) ^ 2 := by ring
  rw [hDu, hMu] at hu
  have hge : (a - 2) * Real.sqrt M ≤ Real.sqrt (∫ x : ℝ, (x * u x) ^ 2) := by
    have ha2 : 0 ≤ a - 2 := by
      have : 0 ≤ (|C| + 1) * Real.sqrt M / Real.sqrt D := by positivity
      linarith
    calc (a - 2) * Real.sqrt M = Real.sqrt ((a - 2) ^ 2 * M) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha2]
      _ ≤ _ := Real.sqrt_le_sqrt hXu
  have key : Real.sqrt D * ((a - 2) * Real.sqrt M) ≤ C * M :=
    le_trans (mul_le_mul_of_nonneg_left hge hsD.le) hu
  have hMsq : M = Real.sqrt M * Real.sqrt M := (Real.mul_self_sqrt hMpos.le).symm
  have h1 : Real.sqrt D * (a - 2) = Real.sqrt D + (|C| + 1) * Real.sqrt M := by
    rw [ha]; field_simp; ring
  have hMM : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hMpos.le
  have h2 : Real.sqrt D * ((a - 2) * Real.sqrt M) =
      Real.sqrt D * Real.sqrt M + (|C| + 1) * M := by
    calc Real.sqrt D * ((a - 2) * Real.sqrt M) = (Real.sqrt D * (a - 2)) * Real.sqrt M := by ring
      _ = Real.sqrt D * Real.sqrt M + (|C| + 1) * (Real.sqrt M * Real.sqrt M) := by
          rw [h1]; ring
      _ = _ := by rw [hMM]
  have hCle : C * M ≤ |C| * M := mul_le_mul_of_nonneg_right (le_abs_self C) hMpos.le
  have : Real.sqrt D * ((a - 2) * Real.sqrt M) > C * M := by
    nlinarith [mul_pos hsD hsM]
  linarith

end OMA.P_mo_379951

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_379951.main) := by
  intro h
  exact OMA.P_mo_379951.disproof_aux h
