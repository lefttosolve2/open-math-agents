import OMAStatements.S_mo_116611

open Set Filter MeasureTheory OMA.S_mo_116611
open scoped Topology

private lemma loss_eq (s : ℝ → ℝ) :
    loss Int.fract (fun _ => 1) s = ∫ x in Ioo (0 : ℝ) 1, (s x - x) ^ 2 + (deriv s x - 1) ^ 2 :=
  setIntegral_congr_fun measurableSet_Ioo fun x hx => by
    have hf : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hx.1.le, by simpa using hx.2⟩
    simp [Int.fract, hf]

private lemma zloss {s : ℝ → ℝ} (hs : ∀ x ∈ Ioo (0 : ℝ) 1, s x = x) :
    loss Int.fract (fun _ => 1) s = 0 := by
  rw [loss_eq]
  refine (setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (0 : ℝ)) fun x hx => ?_).trans (by simp)
  have he : s =ᶠ[𝓝 x] id := by filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using hs y hy
  simp [hs x hx, he.deriv_eq.trans (deriv_id x)]

private lemma is_min {s : ℝ → ℝ} (hs : ContDiff ℝ 1 s) (hz : ∀ x ∈ Ioo (0 : ℝ) 1, s x = x) :
    IsMinimizer Int.fract (fun _ => 1) s :=
  ⟨hs, fun _ _ => (zloss hz).trans_le (integral_nonneg fun _ => by positivity)⟩

theorem OMA.solution : type_of% @OMA.S_mo_116611.main := by
  let t (x : ℝ) := x + Real.smoothTransition (x - 1)
  have ht : ContDiff ℝ 1 t :=
    contDiff_id.add (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  refine ⟨Int.fract, fun _ => 1, Int.fract_add_one, fun _ => rfl,
    MemLp.of_bound measurable_fract.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x)]; exact (Int.fract_lt_one x).le),
    memLp_const 1, id, t, fun h => by
      have he := congrFun h 2
      norm_num [t, Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2 - 1)] at he,
    is_min contDiff_id fun _ _ => rfl,
    is_min ht fun x hx => by simp [t, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx.2.le)],
    fun T hT hp => hT.ne' (by simpa using hp 0), fun u hu hp => ?_⟩
  have hz : (∫ x in Ioo (0 : ℝ) 1, (u x - x) ^ 2 + (deriv u x - 1) ^ 2) = 0 := by
    rw [← loss_eq]; exact le_antisymm ((zloss fun _ _ => rfl) ▸ hu.2 id contDiff_id)
      (integral_nonneg fun _ => by positivity)
  have hc : Continuous fun x => (u x - x) ^ 2 + (deriv u x - 1) ^ 2 :=
    ((hu.1.continuous.sub continuous_id).pow 2).add ((hu.1.continuous_deriv_one.sub continuous_const).pow 2)
  have hae : u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] id := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => by positivity)
      (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).mp hz] with x hx
    dsimp only [Pi.zero_apply] at hx
    change u x = x; nlinarith [sq_nonneg (deriv u x - 1)]
  rw [restrict_Ioo_eq_restrict_Icc] at hae
  have he := Measure.eqOn_Icc_of_ae_eq volume (by norm_num : (0 : ℝ) ≠ 1) hae
    hu.1.continuous.continuousOn continuous_id.continuousOn
  linarith [show u 0 = 0 from he (by simp), show u 1 = 1 from he (by simp), show u 1 = u 0 by simpa using hp 0]
