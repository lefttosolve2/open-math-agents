import OMAStatements.S_arxiv_1903_05527

namespace OMA.P_arxiv_1903_05527
open OMA.S_arxiv_1903_05527 MeasureTheory Set

private lemma integrable_Ioi_one (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (fun t : ℝ => t ^ u * Real.exp (-((t + v) ^ 2) / 2)) (Ioi (1 : ℝ)) := by
  let f : ℝ → ℝ := fun t => t ^ u * Real.exp (-((t + v) ^ 2) / 2)
  let k : ℕ := Nat.ceil u + 2
  have hk_ge : u + 2 ≤ (k : ℝ) := by
    have := Nat.le_ceil u
    push_cast [k]
    linarith
  have hdom : IntegrableOn (fun t : ℝ => ((2 : ℝ) ^ k * (k.factorial : ℝ)) * t ^ (-2 : ℝ)) (Ioi (1 : ℝ)) :=
    ((integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 1)).mpr (by norm_num)).const_mul _
  have hcont : ContinuousOn f (Ioi (1 : ℝ)) := by
    refine ContinuousOn.mul ?_ (Continuous.continuousOn (by fun_prop))
    exact ContinuousOn.rpow continuousOn_id continuousOn_const (fun t ht => Or.inl (lt_trans one_pos ht).ne')
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := lt_trans one_pos ht
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le u) (Real.exp_nonneg _))]
  have ht1 : 1 < t := ht
  have harg : t / 2 ≤ (t + v) ^ 2 / 2 := by nlinarith
  have hexp_le : Real.exp (-((t + v) ^ 2) / 2) ≤ (Real.exp (t / 2))⁻¹ := by
    rw [← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have hpow_le : (t / 2) ^ k / (k.factorial : ℝ) ≤ Real.exp (t / 2) :=
    Real.pow_div_factorial_le_exp (t / 2) (by linarith) k
  have hpow_pos : 0 < (t / 2) ^ k / (k.factorial : ℝ) := by positivity
  have hinv_le : (Real.exp (t / 2))⁻¹ ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) / t ^ k := by
    have h1 := inv_anti₀ hpow_pos hpow_le
    have h2 : ((t / 2) ^ k / (k.factorial : ℝ))⁻¹ = (2 : ℝ) ^ k * (k.factorial : ℝ) / t ^ k := by
      rw [div_pow, inv_div]
      field_simp [pow_ne_zero k ht0.ne']
    rwa [h2] at h1
  have htk_ge : t ^ (u + 2) ≤ t ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht.le hk_ge
  have htu_div : t ^ u / t ^ k ≤ t ^ (-2 : ℝ) := by
    rw [Real.rpow_neg ht0.le 2, div_le_iff₀ (pow_pos ht0 k)]
    have hmul : (t ^ (2 : ℝ))⁻¹ * t ^ (u + 2) = t ^ u := by
      rw [Real.rpow_add ht0 u 2]
      have h2pos : (0 : ℝ) < t ^ (2 : ℝ) := Real.rpow_pos_of_pos ht0 2
      field_simp [h2pos.ne']
    calc t ^ u = (t ^ (2 : ℝ))⁻¹ * t ^ (u + 2) := hmul.symm
      _ ≤ (t ^ (2 : ℝ))⁻¹ * t ^ k :=
          mul_le_mul_of_nonneg_left htk_ge (inv_nonneg.mpr (Real.rpow_nonneg ht0.le 2))
  calc t ^ u * Real.exp (-((t + v) ^ 2) / 2)
      ≤ t ^ u * ((2 : ℝ) ^ k * (k.factorial : ℝ) / t ^ k) :=
        mul_le_mul_of_nonneg_left (le_trans hexp_le hinv_le) (Real.rpow_nonneg ht0.le u)
    _ = ((2 : ℝ) ^ k * (k.factorial : ℝ)) * (t ^ u / t ^ k) := by ring
    _ ≤ ((2 : ℝ) ^ k * (k.factorial : ℝ)) * t ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_left htu_div (by positivity)

theorem solution : ∀ u v : ℝ, 0 < u → 0 < v →
    IntegrableOn (fun t : ℝ => t ^ u * Real.exp (-((t + v) ^ 2) / 2)) (Ioi 0) ∧
      0 < ∫ t in Ioi (0 : ℝ), t ^ u * Real.exp (-((t + v) ^ 2) / 2) := by
  intro u v hu hv
  let f : ℝ → ℝ := fun t => t ^ u * Real.exp (-((t + v) ^ 2) / 2)
  have hcont01 : ContinuousOn f (Icc (0 : ℝ) 1) := by
    refine ContinuousOn.mul ?_ (Continuous.continuousOn (by fun_prop))
    exact ContinuousOn.rpow continuousOn_id continuousOn_const (fun _ _ => Or.inr hu)
  have hint : IntegrableOn f (Ioi (0 : ℝ)) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact (hcont01.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union (integrable_Ioi_one u v hu hv)
  refine ⟨hint, ?_⟩
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
  · have hsup : Ioi (0 : ℝ) ⊆ Function.support f := fun t ht =>
      ne_of_gt (mul_pos (Real.rpow_pos_of_pos ht u) (Real.exp_pos _))
    rw [Set.inter_eq_right.mpr hsup, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) u) (Real.exp_nonneg _)

end OMA.P_arxiv_1903_05527

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_05527.main := OMA.P_arxiv_1903_05527.solution
