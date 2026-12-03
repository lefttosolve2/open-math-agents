import OMAStatements.S_mo_282661

open MeasureTheory Set

namespace OMA.X_mo_282661

private noncomputable def q (x t : ℝ) : ℝ := x^2 + (1-x^2)*Real.exp (-2*t)

private noncomputable def y (x t : ℝ) : ℝ := x / Real.sqrt (q x t)

private theorem q_pos (x t : ℝ) (ht : 0 ≤ t) : 0 < q x t := by
  have he := Real.exp_pos (-2*t)
  have hle : Real.exp (-2*t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h : 0 ≤ x^2*(1-Real.exp (-2*t)) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hle)
  unfold q
  linarith only [h,he]

private theorem y_deriv (x t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (y x) (y x t - (y x t)^3) t := by
  have hq : HasDerivAt (q x) ((1-x^2)*(Real.exp (-2*t)*(-2))) t :=
    by
      have h := (((hasDerivAt_id t).const_mul (-2 : ℝ)).exp.const_mul (1-x^2)).const_add (x^2)
      rw [mul_one] at h
      exact h
  have hp := q_pos x t ht
  have hs : Real.sqrt (q x t) ≠ 0 := (Real.sqrt_pos_of_pos hp).ne'
  let u := Real.sqrt (q x t)
  let v := (0*u - x*((1-x^2)*(Real.exp (-2*t)*(-2))/(2*u)))/u^2
  have hd : HasDerivAt (y x) v t := (hasDerivAt_const t x).div (hq.sqrt hp.ne') hs
  have hu : u^2 = q x t := Real.sq_sqrt hp.le
  have he : y x t - (y x t)^3 = v := by
    change x/u - (x/u)^3 = _
    calc
      _ = x * (u^2-x^2) / u^3 := by field_simp [show u ≠ 0 from hs] <;> ring
      _ = _ := by rw [hu]; dsimp only [v,q]; field_simp [show u ≠ 0 from hs] <;> ring
  rwa [← he] at hd

end OMA.X_mo_282661

open OMA.X_mo_282661

theorem OMA.solution : type_of% @OMA.S_mo_282661.main := by
  refine ⟨y,fun x => ?_,y_deriv,?_⟩
  · have hq : q x 0 = 1 := by simp [q]
    simp [y,hq]
  · intro ε hε
    have hq : q (-1/2 : ℝ) 1 < 1 := by
      have he : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      norm_num [q]
      linarith
    have hy : y (-1/2 : ℝ) 1 < -1/2 := by
      unfold y
      have hh := Real.sqrt_pos_of_pos (q_pos (-1/2) 1 zero_le_one)
      apply (div_lt_iff₀ hh).mpr
      have hlt : Real.sqrt (q (-1/2 : ℝ) 1) < 1 := by
        apply (Real.sqrt_lt' zero_lt_one).mpr
        simpa using hq
      linarith
    let c := min (ε/2) ((-1/2 - y (-1/2) 1)/2)
    have hc : 0 < c := lt_min (by linarith) (by linarith)
    have hcε : c < ε := (min_le_left _ _).trans_lt (by linarith)
    have hcb : c < -1/2 - y (-1/2) 1 := (min_le_right _ _).trans_lt (by linarith)
    let g (x : ℝ) := y x 1 + c - x
    have hqc : Continuous fun x : ℝ => q x 1 := by
      unfold q
      fun_prop
    have hcy : Continuous fun x : ℝ => y x 1 := continuous_id.div (hqc.sqrt)
      (fun x => (Real.sqrt_pos_of_pos (q_pos x 1 zero_le_one)).ne')
    have hcg : Continuous g := (hcy.add continuous_const).sub continuous_id
    have hg₀ : 0 < g 0 := by simpa [g,y] using hc
    have hg₁ : 0 < g (-1) := by simpa [g,y,q] using hc
    have hgm : g (-1/2) < 0 := by dsimp [g]; linarith
    obtain ⟨a,ha,ha₀⟩ := intermediate_value_Icc' (by norm_num : (-1:ℝ) ≤ -1/2)
      hcg.continuousOn (show 0 ∈ Icc (g (-1/2)) (g (-1)) from ⟨hgm.le,hg₁.le⟩)
    obtain ⟨b,hb,hb₀⟩ := intermediate_value_Icc (by norm_num : (-1/2:ℝ) ≤ 0)
      hcg.continuousOn (show 0 ∈ Icc (g (-1/2)) (g 0) from ⟨hgm.le,hg₀.le⟩)
    have hab : a ≠ b := by
      intro he
      have hm : a = -1/2 := le_antisymm ha.2 (he ▸ hb.1)
      exact hgm.ne (hm ▸ ha₀)
    have hm : Measurable (fun x => y x 1 + c) := (hcy.add continuous_const).measurable
    refine ⟨c,hc,hcε,Measure.dirac a,Measure.dirac b,inferInstance,inferInstance,?_,?_,?_⟩
    · intro he
      have he' := congrArg (fun μ : Measure ℝ => μ ({a} : Set ℝ)) he
      simp [Measure.dirac_apply, hab, hab.symm] at he'
    · rw [Measure.map_dirac' hm]
      exact congrArg Measure.dirac (sub_eq_zero.mp ha₀)
    · rw [Measure.map_dirac' hm]
      exact congrArg Measure.dirac (sub_eq_zero.mp hb₀)
