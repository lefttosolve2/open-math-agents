import OMAStatements.S_mo_379101

open MeasureTheory Set

namespace OMA.S_mo_379101_Proof

private noncomputable def g (α t : ℝ) : ℝ :=
  (α ^ 2 + Real.exp (-t)) / t ^ 2

private lemma g_pos (α : ℝ) {t : ℝ} (ht : 1 ≤ t) : 0 < g α t := by
  unfold g
  have h1 : 0 < α ^ 2 + Real.exp (-t) := add_pos_of_nonneg_of_pos (sq_nonneg α) (Real.exp_pos _)
  have h2 : 0 < t ^ 2 := sq_pos_of_pos (by linarith)
  exact div_pos h1 h2

private lemma continuousOn_g (α : ℝ) : ContinuousOn (g α) (Ici 1) := by
  unfold g
  refine ContinuousOn.div ?_ (continuousOn_pow 2) (fun t ht => ?_)
  · exact continuousOn_const.add (Real.continuous_exp.comp continuous_neg).continuousOn
  · have ht1 : (1 : ℝ) ≤ t := ht
    exact ne_of_gt (sq_pos_of_pos (by linarith))

private lemma integral_inv_sq_le_one {T : ℝ} (hT : 1 ≤ T) :
    (∫ t in (1 : ℝ)..T, (t ^ 2)⁻¹) ≤ 1 := by
  have hderiv : ∀ t ∈ uIcc (1 : ℝ) T, HasDerivAt (fun x : ℝ => -x⁻¹) (t ^ 2)⁻¹ t := by
    intro t ht
    rw [uIcc_of_le hT] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact ((hasDerivAt_inv ht0).neg).congr_deriv (neg_neg _)
  have hint : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) volume 1 T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hT]
    refine (continuousOn_pow 2).inv₀ (fun t ht => ?_)
    exact ne_of_gt (sq_pos_of_pos (by linarith [ht.1]))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hTpos : (0 : ℝ) < T := by linarith
  have hinv_pos : 0 < T⁻¹ := inv_pos.mpr hTpos
  linarith [inv_one (G := ℝ)]

private lemma kernel_integral_bound {α T : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hT : 1 ≤ T) :
    (∫ t in (1 : ℝ)..T, (α ^ 2 + Real.exp (-(T - t))) * g α t) ≤
      3 * (α ^ 2 + Real.exp (-T)) := by
  have hpt : ∀ t ∈ Icc (1 : ℝ) T,
      (α ^ 2 + Real.exp (-(T - t))) * g α t ≤
        3 * (α ^ 2 + Real.exp (-T)) * (t ^ 2)⁻¹ := by
    intro t ht
    unfold g
    rw [mul_div_assoc', div_eq_mul_inv]
    have hinv_nn : 0 ≤ (t ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg t)
    refine mul_le_mul_of_nonneg_right ?_ hinv_nn
    have hα_sq_le : α ^ 2 ≤ 1 := by nlinarith
    have hα4 : α ^ 2 * α ^ 2 ≤ α ^ 2 := by nlinarith [sq_nonneg α]
    have hexp_t : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    have hexp_Tt : Real.exp (-(T - t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.2])
    have hexp_mul : Real.exp (-(T - t)) * Real.exp (-t) = Real.exp (-T) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h1 : α ^ 2 * Real.exp (-t) ≤ α ^ 2 := by nlinarith [sq_nonneg α]
    have h2 : Real.exp (-(T - t)) * α ^ 2 ≤ α ^ 2 := by nlinarith [sq_nonneg α]
    have h3 : 0 ≤ Real.exp (-T) := le_of_lt (Real.exp_pos _)
    nlinarith
  have hint_lhs : IntervalIntegrable (fun t : ℝ => (α ^ 2 + Real.exp (-(T - t))) * g α t)
      volume 1 T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hT]
    refine ContinuousOn.mul ?_ ((continuousOn_g α).mono (fun t ht => ht.1))
    exact continuousOn_const.add
      (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).continuousOn
  have hint_rhs : IntervalIntegrable (fun t : ℝ => 3 * (α ^ 2 + Real.exp (-T)) * (t ^ 2)⁻¹)
      volume 1 T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hT]
    refine ContinuousOn.mul continuousOn_const ?_
    refine (continuousOn_pow 2).inv₀ (fun t ht => ?_)
    exact ne_of_gt (sq_pos_of_pos (by linarith [ht.1]))
  calc
    (∫ t in (1 : ℝ)..T, (α ^ 2 + Real.exp (-(T - t))) * g α t)
        ≤ ∫ t in (1 : ℝ)..T, 3 * (α ^ 2 + Real.exp (-T)) * (t ^ 2)⁻¹ :=
      intervalIntegral.integral_mono_on hT hint_lhs hint_rhs hpt
    _ = 3 * (α ^ 2 + Real.exp (-T)) * (∫ t in (1 : ℝ)..T, (t ^ 2)⁻¹) :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ 3 * (α ^ 2 + Real.exp (-T)) * 1 := by
      refine mul_le_mul_of_nonneg_left (integral_inv_sq_le_one hT) ?_
      have := Real.exp_pos (-T)
      nlinarith [sq_nonneg α]
    _ = 3 * (α ^ 2 + Real.exp (-T)) := mul_one _

private lemma main_proof :
    ∀ C : ℝ, 0 < C → ∃ C' : ℝ, 0 < C' ∧
      ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      ∀ Y : ℝ → ℝ, ContinuousOn Y (Ici 1) → (∀ t : ℝ, 1 ≤ t → 0 ≤ Y t) →
        (∀ T : ℝ, 1 ≤ T →
          Y T - 1 / (100 * T ^ 2) * (∫ t in (1 : ℝ)..T, (α ^ 2 + Real.exp (-(T - t))) * Y t)
            ≤ C * ((α ^ 2 + Real.exp (-T)) / T ^ 2) * Y 1) →
        ∀ T : ℝ, 1 ≤ T → Y T ≤ C' * ((α ^ 2 + Real.exp (-T)) / T ^ 2) * Y 1 := by
  intro C hC
  refine ⟨2 * C, by linarith, ?_⟩
  intro α hα0 hα1 Y hYcont hYnn hineq T₀ hT₀
  have hcont_div : ContinuousOn (fun t : ℝ => Y t / g α t) (Icc 1 T₀) := by
    refine ContinuousOn.div (hYcont.mono (fun t ht => ht.1))
      ((continuousOn_g α).mono (fun t ht => ht.1)) ?_
    intro t ht
    exact ne_of_gt (g_pos α ht.1)
  obtain ⟨Ts, hTs_mem, hTs_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hT₀) hcont_div
  set m : ℝ := Y Ts / g α Ts
  have hgTs : 0 < g α Ts := g_pos α hTs_mem.1
  have hm_nn : 0 ≤ m := div_nonneg (hYnn Ts hTs_mem.1) (le_of_lt hgTs)
  have hY_le_mg : ∀ t ∈ Icc (1 : ℝ) Ts, Y t ≤ m * g α t := by
    intro t ht
    have ht_mem : t ∈ Icc (1 : ℝ) T₀ := ⟨ht.1, le_trans ht.2 hTs_mem.2⟩
    have hdiv : Y t / g α t ≤ m := hTs_max ht_mem
    exact (div_le_iff₀ (g_pos α ht.1)).mp hdiv
  have hint_Y : IntervalIntegrable (fun t : ℝ => (α ^ 2 + Real.exp (-(Ts - t))) * Y t)
      volume 1 Ts := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hTs_mem.1]
    refine ContinuousOn.mul ?_ (hYcont.mono (fun t ht => ht.1))
    exact continuousOn_const.add
      (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).continuousOn
  have hint_mg : IntervalIntegrable (fun t : ℝ => (α ^ 2 + Real.exp (-(Ts - t))) * (m * g α t))
      volume 1 Ts := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hTs_mem.1]
    refine ContinuousOn.mul ?_ (continuousOn_const.mul ((continuousOn_g α).mono (fun t ht => ht.1)))
    exact continuousOn_const.add
      (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).continuousOn
  have hint_bound :
      (∫ t in (1 : ℝ)..Ts, (α ^ 2 + Real.exp (-(Ts - t))) * Y t) ≤
        m * (3 * (α ^ 2 + Real.exp (-Ts))) := by
    calc
      (∫ t in (1 : ℝ)..Ts, (α ^ 2 + Real.exp (-(Ts - t))) * Y t)
          ≤ ∫ t in (1 : ℝ)..Ts, (α ^ 2 + Real.exp (-(Ts - t))) * (m * g α t) := by
            refine intervalIntegral.integral_mono_on hTs_mem.1 hint_Y hint_mg ?_
            intro t ht
            refine mul_le_mul_of_nonneg_left (hY_le_mg t ht) ?_
            exact add_nonneg (sq_nonneg α) (le_of_lt (Real.exp_pos _))
      _ = ∫ t in (1 : ℝ)..Ts, m * ((α ^ 2 + Real.exp (-(Ts - t))) * g α t) := by
            refine intervalIntegral.integral_congr (fun t _ => ?_)
            ring
      _ = m * (∫ t in (1 : ℝ)..Ts, (α ^ 2 + Real.exp (-(Ts - t))) * g α t) :=
            intervalIntegral.integral_const_mul _ _
      _ ≤ m * (3 * (α ^ 2 + Real.exp (-Ts))) :=
            mul_le_mul_of_nonneg_left (kernel_integral_bound hα0 hα1 hTs_mem.1) hm_nn
  have hineq_Ts := hineq Ts hTs_mem.1
  have hcoef_nn : 0 ≤ 1 / (100 * Ts ^ 2) := by positivity
  have h1 : 1 / (100 * Ts ^ 2) * (∫ t in (1 : ℝ)..Ts, (α ^ 2 + Real.exp (-(Ts - t))) * Y t) ≤
      (3 / 100) * m * g α Ts := by
    calc
      1 / (100 * Ts ^ 2) * (∫ t in (1 : ℝ)..Ts, (α ^ 2 + Real.exp (-(Ts - t))) * Y t)
          ≤ 1 / (100 * Ts ^ 2) * (m * (3 * (α ^ 2 + Real.exp (-Ts)))) :=
            mul_le_mul_of_nonneg_left hint_bound hcoef_nn
      _ = (3 / 100) * m * g α Ts := by
            unfold g
            ring
  have hYTs_eq : Y Ts = m * g α Ts := (div_mul_cancel₀ (Y Ts) (ne_of_gt hgTs)).symm
  have hstep : m * g α Ts ≤ (C * Y 1 + (3 / 100) * m) * g α Ts := by
    have h2 : Y Ts ≤ C * g α Ts * Y 1 + (3 / 100) * m * g α Ts := by
      change Y Ts - 1 / (100 * Ts ^ 2) * _ ≤ C * g α Ts * Y 1 at hineq_Ts
      linarith
    linarith
  have hm_le : m ≤ 2 * C * Y 1 := by
    have h3 : m ≤ C * Y 1 + (3 / 100) * m := le_of_mul_le_mul_right hstep hgTs
    have hY1_nn : 0 ≤ Y 1 := hYnn 1 le_rfl
    have hCY1_nn : 0 ≤ C * Y 1 := mul_nonneg (le_of_lt hC) hY1_nn
    linarith
  have hT₀_mem : T₀ ∈ Icc (1 : ℝ) T₀ := ⟨hT₀, le_rfl⟩
  have hdiv_T₀ : Y T₀ / g α T₀ ≤ m := hTs_max hT₀_mem
  have hgT₀ : 0 < g α T₀ := g_pos α hT₀
  have hfinal : Y T₀ ≤ m * g α T₀ := (div_le_iff₀ hgT₀).mp hdiv_T₀
  have hfinal2 : m * g α T₀ ≤ (2 * C * Y 1) * g α T₀ :=
    mul_le_mul_of_nonneg_right hm_le (le_of_lt hgT₀)
  change Y T₀ ≤ (2 * C) * g α T₀ * Y 1
  linarith

end OMA.S_mo_379101_Proof

theorem OMA.solution : type_of% @OMA.S_mo_379101.main :=
  OMA.S_mo_379101_Proof.main_proof
