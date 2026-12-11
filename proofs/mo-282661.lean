import OMAStatements.S_mo_282661
import Mathlib
open Real MeasureTheory

/-!
Explicit flow y x t = x e^t / sqrt (1 + x^2 (e^(2t) - 1)) of y' = y - y^3.
For c = min (ε/2) (1/4), the map F x = y x 1 + c has a fixed point q in [1, 2] and
a fixed point p in [-1, -1/2] (intermediate value theorem), so the Dirac masses at
p and q are two distinct invariant probability measures.
-/

theorem OMA.solution : type_of% @OMA.S_mo_282661.main := by
  refine ⟨fun x t ↦ x * exp t / sqrt (1 + x^2 * (exp t * exp t - 1)),
    ?_, ?_, ?_⟩
  · intro x
    simp
  · intro x t ht
    have hE1 : 1 ≤ exp t := one_le_exp ht
    have hDpos : 0 < 1 + x^2 * (exp t * exp t - 1) := by
      nlinarith [mul_nonneg (sq_nonneg x) (show (0:ℝ) ≤ exp t * exp t - 1 by nlinarith)]
    have hE := hasDerivAt_exp t
    have hE2 : HasDerivAt (fun y ↦ exp y * exp y)
        (exp t * exp t + exp t * exp t) t := hE.mul hE
    have hD := ((hE2.sub_const 1).const_mul (x^2)).const_add 1
    have hS := hD.sqrt hDpos.ne'
    have hY := (hE.const_mul x).div hS (sqrt_pos.2 hDpos).ne'
    have hs0 : sqrt (1 + x^2 * (exp t * exp t - 1)) ≠ 0 :=
      (sqrt_pos.2 hDpos).ne'
    refine hY.congr_deriv ?_
    field_simp
    ring
  · intro ε hε
    have he : 2.7182818283 < exp 1 := exp_one_gt_d9
    have hDp : ∀ x : ℝ, 0 < 1 + x^2 * (exp 1 * exp 1 - 1) := fun x ↦ by
      nlinarith [mul_nonneg (sq_nonneg x) (show (0:ℝ) ≤ exp 1 * exp 1 - 1 by nlinarith)]
    have hc0 : 0 < min (ε/2) (1/4 : ℝ) := lt_min (by linarith) (by norm_num)
    have hc1 : min (ε/2) (1/4 : ℝ) ≤ 1/4 := min_le_right _ _
    have hcε : min (ε/2) (1/4 : ℝ) < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hFc : Continuous (fun x : ℝ ↦ x * exp 1 /
        sqrt (1 + x^2 * (exp 1 * exp 1 - 1)) + min (ε/2) (1/4 : ℝ)) :=
      ((continuous_id.mul continuous_const).div (by fun_prop)
        (fun x ↦ (sqrt_pos.2 (hDp x)).ne')).add continuous_const
    have hG : Continuous (fun x : ℝ ↦ x * exp 1 /
        sqrt (1 + x^2 * (exp 1 * exp 1 - 1)) + min (ε/2) (1/4 : ℝ) - x) :=
      hFc.sub continuous_id
    have hne := (exp_pos 1).ne'
    have v1 : 0 ≤ 1 * exp 1 / sqrt (1 + 1^2 * (exp 1 * exp 1 - 1))
        + min (ε/2) (1/4 : ℝ) - 1 := by
      rw [show (1:ℝ) + 1^2 * (exp 1 * exp 1 - 1) = exp 1 * exp 1 by ring,
        sqrt_mul_self (exp_pos 1).le, one_mul, div_self hne]
      linarith
    have v3 : 0 ≤ (-1) * exp 1 / sqrt (1 + (-1)^2 * (exp 1 * exp 1 - 1))
        + min (ε/2) (1/4 : ℝ) - (-1) := by
      rw [show (1:ℝ) + (-1)^2 * (exp 1 * exp 1 - 1) = exp 1 * exp 1 by ring,
        sqrt_mul_self (exp_pos 1).le, neg_one_mul, neg_div, div_self hne]
      linarith
    have v2 : 2 * exp 1 / sqrt (1 + 2^2 * (exp 1 * exp 1 - 1))
        + min (ε/2) (1/4 : ℝ) - 2 ≤ 0 := by
      have hs0 := sqrt_pos.2 (hDp 2)
      have hle : 8/7 * exp 1 ≤ sqrt (1 + 2^2 * (exp 1 * exp 1 - 1)) := by
        rw [show 8/7 * exp 1 = sqrt ((8/7 * exp 1)^2) from
          (sqrt_sq (by positivity)).symm]
        exact sqrt_le_sqrt (by nlinarith)
      have : 2 * exp 1 / sqrt (1 + 2^2 * (exp 1 * exp 1 - 1)) ≤ 7/4 := by
        rw [div_le_iff₀ hs0]
        linarith
      linarith
    have v4 : (-1/2) * exp 1 / sqrt (1 + (-1/2)^2 * (exp 1 * exp 1 - 1))
        + min (ε/2) (1/4 : ℝ) - (-1/2) ≤ 0 := by
      have hs0 := sqrt_pos.2 (hDp (-1/2))
      have hle : sqrt (1 + (-1/2)^2 * (exp 1 * exp 1 - 1)) ≤ 2/3 * exp 1 := by
        rw [show 2/3 * exp 1 = sqrt ((2/3 * exp 1)^2) from
          (sqrt_sq (by positivity)).symm]
        exact sqrt_le_sqrt (by nlinarith)
      have : (-1/2) * exp 1 / sqrt (1 + (-1/2)^2 * (exp 1 * exp 1 - 1))
          ≤ -3/4 := by
        rw [div_le_iff₀ hs0]
        linarith
      linarith
    obtain ⟨q, hq, hq0⟩ := intermediate_value_Icc' (show (1:ℝ) ≤ 2 by norm_num) hG.continuousOn
      ⟨v2, v1⟩
    obtain ⟨p, hp, hp0⟩ := intermediate_value_Icc' (show (-1:ℝ) ≤ -1/2 by norm_num)
      hG.continuousOn ⟨v4, v3⟩
    beta_reduce at hq0 hp0
    refine ⟨min (ε/2) (1/4 : ℝ), hc0, hcε, Measure.dirac p,
      Measure.dirac q, inferInstance, inferInstance,
      dirac_ne_dirac (ne_of_lt (by linarith [hp.2, hq.1])), ?_, ?_⟩
    · rw [Measure.map_dirac' hFc.measurable]
      congr 1
      linarith
    · rw [Measure.map_dirac' hFc.measurable]
      congr 1
      linarith
