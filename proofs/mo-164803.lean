import OMAStatements.S_mo_164803

open Filter Asymptotics MeasureTheory

namespace OMA.S_mo_164803

noncomputable def Sx (t : ℝ) : ℝ := Real.log t + 1 + t ^ (-(1 / 4 : ℝ))

lemma Sx_cont : ContinuousOn Sx (Set.Ioi 0) := by
  unfold Sx
  apply ContinuousOn.add
  · exact (Real.continuousOn_log.mono (fun t ht => ne_of_gt ht)).add continuousOn_const
  · exact ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (ne_of_gt ht))

lemma key (x : ℝ) (hx : 4 ≤ x) :
    1 / (8 * (1 + Real.log x)) ≤ I Sx x - claimed 1 1 x := by
  have hsub : ∀ t ∈ Set.uIcc (3:ℝ) x, 3 ≤ t ∧ t ≤ x := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact ht
  have hD : ∀ t ∈ Set.uIcc (3:ℝ) x, 1 ≤ 1 + Real.log x - Real.log t := by
    intro t ht
    obtain ⟨h1, h2⟩ := hsub t ht
    have := Real.log_le_log (by linarith) h2
    linarith
  have hcD : ContinuousOn (fun t => t * (1 + Real.log x - Real.log t)) (Set.uIcc 3 x) := by
    apply ContinuousOn.mul continuousOn_id
    apply ContinuousOn.sub continuousOn_const
    exact Real.continuousOn_log.mono (fun t ht => by
      have := (hsub t ht).1
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith)
  have hne : ∀ t ∈ Set.uIcc (3:ℝ) x, t * (1 + Real.log x - Real.log t) ≠ 0 := by
    intro t ht
    have := hD t ht
    have := (hsub t ht).1
    positivity
  have hSc : ContinuousOn Sx (Set.uIcc 3 x) :=
    Sx_cont.mono (fun t ht => by have := (hsub t ht).1; show (0:ℝ) < t; linarith)
  have hec : ContinuousOn (fun t : ℝ => t ^ (-(1 / 4 : ℝ))) (Set.uIcc 3 x) :=
    ContinuousOn.rpow_const continuousOn_id
      (fun t ht => Or.inl (by have := (hsub t ht).1; show t ≠ 0; linarith))
  have i1 : IntervalIntegrable (fun t => Sx t / (t * (1 + Real.log x - Real.log t))) volume 3 x :=
    (hSc.div hcD hne).intervalIntegrable
  have i2 : IntervalIntegrable (fun t : ℝ => 1 / t) volume 3 x :=
    (continuousOn_const.div continuousOn_id
      (fun t ht => by have := (hsub t ht).1; show t ≠ 0; linarith)).intervalIntegrable
  have i3 : IntervalIntegrable (fun t => 1 / (t * (1 + Real.log x - Real.log t))) volume 3 x :=
    (continuousOn_const.div hcD hne).intervalIntegrable
  have i4 : IntervalIntegrable
      (fun t => t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t))) volume 3 x :=
    (hec.div hcD hne).intervalIntegrable
  have heq : I Sx x - claimed 1 1 x =
      ∫ t in (3:ℝ)..x, t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t)) := by
    have : (∫ t in (3:ℝ)..x, t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t))) =
        ∫ t in (3:ℝ)..x, (Sx t / (t * (1 + Real.log x - Real.log t)) + 1 / t
          - (Real.log x + 1 + 1) * (1 / (t * (1 + Real.log x - Real.log t)))) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have h1 := hD t ht
      have h2 := (hsub t ht).1
      have : (1 + Real.log x - Real.log t) ≠ 0 := by positivity
      have : t ≠ 0 := by positivity
      simp only [Sx]
      field_simp
      ring
    rw [this, intervalIntegral.integral_sub (i1.add i2) (i3.const_mul _),
      intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul]
    simp only [I, claimed]
    ring
  rw [heq]
  have hnn : ∀ t ∈ Set.Icc (3:ℝ) x,
      0 ≤ t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t)) := by
    intro t ht
    have h1 := hD t (by rw [Set.uIcc_of_le (by linarith)]; exact ht)
    have h2 := ht.1
    have : 0 < t ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
    positivity
  have step1 : (∫ t in (3:ℝ)..4, t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t))) ≤
      ∫ t in (3:ℝ)..x, t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t)) := by
    apply intervalIntegral.integral_mono_interval le_rfl (by norm_num) hx
    · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall (fun t ht => hnn t ⟨ht.1.le, ht.2⟩)
    · exact i4
  have step2 : (∫ t in (3:ℝ)..4, (1 / (8 * (1 + Real.log x)) : ℝ)) ≤
      ∫ t in (3:ℝ)..4, t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t)) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact intervalIntegrable_const
    · exact i4.mono_set (by
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by linarith)]
        exact Set.Icc_subset_Icc le_rfl hx)
    · intro t ht
      obtain ⟨h3, h4⟩ := ht
      have hl : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
      have hL : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      have hlx := Real.log_le_log (by linarith) (show t ≤ x by linarith)
      have he : (1/2 : ℝ) ≤ t ^ (-(1 / 4 : ℝ)) := by
        rw [Real.rpow_neg (by linarith)]
        have : t ^ (1/4 : ℝ) ≤ 2 := by
          calc t ^ (1/4 : ℝ) ≤ (16 : ℝ) ^ (1/4 : ℝ) :=
                Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
            _ = 2 := by
              rw [show (16:ℝ) = 2 ^ (4:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
              norm_num
        have hp : 0 < t ^ (1/4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
        rw [le_inv_comm₀ (by norm_num) hp]
        linarith
      rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
      nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ) + Real.log x - Real.log t ≤ 1 + Real.log x
        by linarith) (show (0:ℝ) ≤ t by linarith)]
  have : (∫ t in (3:ℝ)..4, (1 / (8 * (1 + Real.log x)) : ℝ)) = 1 / (8 * (1 + Real.log x)) := by
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  linarith

end OMA.S_mo_164803

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_164803.main) := by
  intro h
  have hO := h 1 1 one_pos one_pos OMA.S_mo_164803.Sx
    (fun x hx => (OMA.S_mo_164803.Sx_cont.mono (fun t ht => by
      rw [Set.uIcc_of_le hx] at ht; show (0:ℝ) < t; linarith [ht.1])).intervalIntegrable)
    ⟨1, fun t ht => by
      simp only [OMA.S_mo_164803.Sx, one_mul]
      rw [show Real.log t + 1 + t ^ (-(1 / 4 : ℝ)) - (Real.log t + 1) = t ^ (-(1 / 4 : ℝ)) by ring,
        abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]⟩
  have hf : (fun x : ℝ => 1 / (8 * (1 + Real.log x))) =O[atTop]
      (fun x : ℝ => x ^ (-(1 / 4 : ℝ))) := by
    refine Filter.Eventually.trans_isBigO ?_ hO
    filter_upwards [eventually_ge_atTop (4:ℝ)] with x hx
    have hk := OMA.S_mo_164803.key x hx
    have hL : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hp : 0 ≤ 1 / (8 * (1 + Real.log x)) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp, abs_of_nonneg (by linarith)]
    exact hk
  have h1 : (fun _ : ℝ => (1:ℝ)) =O[atTop]
      (fun x : ℝ => x ^ (-(1 / 4 : ℝ)) * (8 * (1 + Real.log x))) := by
    have := hf.mul (isBigO_refl (fun x : ℝ => 8 * (1 + Real.log x)) atTop)
    refine Filter.EventuallyEq.trans_isBigO ?_ this
    filter_upwards [eventually_ge_atTop (4:ℝ)] with x hx
    have hL : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have : (8 * (1 + Real.log x)) ≠ 0 := by positivity
    field_simp
  have hg : Tendsto (fun x : ℝ => x ^ (-(1 / 4 : ℝ)) * (8 * (1 + Real.log x))) atTop (nhds 0) := by
    have t1 := tendsto_rpow_neg_atTop (show (0:ℝ) < 1/4 by norm_num)
    have t2 := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/4 by norm_num)).tendsto_div_nhds_zero
    have t3 := (t1.const_mul 8).add (t2.const_mul 8)
    simp only [mul_zero, add_zero] at t3
    refine t3.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [Real.rpow_neg hx.le, div_eq_mul_inv]
    ring
  have := h1.trans_tendsto hg
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)
