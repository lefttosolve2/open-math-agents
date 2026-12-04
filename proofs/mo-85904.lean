import OMAStatements.S_mo_85904

open OMA.S_mo_85904

namespace OMA.P_mo_85904
end OMA.P_mo_85904

open Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_85904.main) := by
  intro h
  obtain ⟨s, y, hs, h0s, hy0, hv0, hsol⟩ := h 0 le_rfl zero_le_one (fun _ => 1) id
    ⟨0, LipschitzWith.const 1⟩ ⟨1, LipschitzWith.id⟩ 0 0 1
  have hd : HasDerivAt y 1 0 := by
    have := (hsol 0 h0s).1.hasDerivAt
    rwa [hv0] at this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hs 0 h0s
  have hslope := hasDerivAt_iff_tendsto_slope.1 hd
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < slope y 0 t :=
    (hslope.mono_left (nhdsWithin_mono _ (fun x hx => ne_of_gt hx))).eventually
      (lt_mem_nhds zero_lt_one)
  have hev2 : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioo 0 ε := Ioo_mem_nhdsGT hε
  obtain ⟨t, ht1, ht2⟩ := (hev.and hev2).exists
  have hyt : 0 < y t := by
    rw [slope_def_field, hy0, sub_zero, sub_zero] at ht1
    exact (div_pos_iff_of_pos_right ht2.1).1 ht1
  have hsub : Set.Icc 0 t ⊆ s := fun x hx => hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hx.1, hx.2, ht2.2])
  obtain ⟨x, hx, hxe⟩ := exists_hasDerivWithinAt_eq_of_gt_of_lt (f := deriv y)
    (f' := fun t => (1:ℝ) * heaviside 0 (y t)) ht2.1.le
    (fun x hx => (hsol x (hsub hx)).2.hasDerivWithinAt) (m := 1/2)
    (by simp only [heaviside, hy0, lt_irrefl, if_false]; norm_num)
    (by simp only [heaviside, if_neg (not_lt.2 hyt.le), if_pos hyt]; norm_num)
  simp only [heaviside] at hxe
  split_ifs at hxe <;> norm_num at hxe
