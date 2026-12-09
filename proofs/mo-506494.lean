import OMAStatements.S_mo_506494

open Set Function

namespace OMA.S_mo_506494

private abbrev Torus := AddCircle (1 : ℝ)

private local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private def BohrReal := ℝ

private noncomputable local instance : TopologicalSpace BohrReal := bohrTopology

private noncomputable def angle (r : ℝ) : ℝ →+ Torus where
  toFun x := ((r * x : ℝ) : Torus)
  map_zero' := by simp
  map_add' x y := by rw [mul_add, AddCircle.coe_add]

private theorem angle_apply (r x : ℝ) : angle r x = ((r * x : ℝ) : Torus) := rfl

private noncomputable def angleCharacter (r : ℝ) : Character :=
  ⟨AddCircle.toCircle_addChar.compAddMonoidHom (angle r),
    AddCircle.continuous_toCircle.comp ((AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id))⟩

private theorem character_bohr (χ : Character) :
    @Continuous ℝ Circle bohrTopology inferInstance χ.val :=
  continuous_iff_le_induced.mpr (iInf_le _ χ)

private theorem angle_bohr (r : ℝ) : @Continuous ℝ Torus bohrTopology inferInstance (angle r) := by
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  have he : e.symm ∘ (angleCharacter r).val = angle r := by
    funext x
    change e.symm (AddCircle.toCircle (angle r x)) = angle r x
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
    exact e.symm_apply_apply _
  rw [← he]
  change Continuous (fun x : BohrReal => (e.symm ∘ (angleCharacter r).val) x)
  have hc : Continuous (fun x : BohrReal => (angleCharacter r).val x) := character_bohr _
  exact e.symm.continuous.comp hc

private noncomputable def firstDist (x : ℝ) : ℝ := dist (angle 1 x) 0

private noncomputable def secondDist (x : ℝ) : ℝ :=
  dist (angle (Real.sqrt 2) x) (((1 / 2 : ℝ)) : Torus)

private theorem int_zero (n : ℤ) : firstDist (n : ℝ) = 0 := by
  unfold firstDist
  apply dist_eq_zero.mpr
  rw [angle_apply, one_mul, AddCircle.coe_eq_zero_iff]
  exact ⟨n, by simp [zsmul_eq_mul]⟩

private theorem no_common_zero (x : ℝ) (ha : firstDist x = 0) (hb : secondDist x = 0) : False := by
  have hx := dist_eq_zero.mp ha
  rw [angle_apply, one_mul, AddCircle.coe_eq_zero_iff] at hx
  obtain ⟨n, hn⟩ := hx
  have hn' : (n : ℝ) = x := by simpa [zsmul_eq_mul] using hn
  have hy := dist_eq_zero.mp hb
  rw [angle_apply] at hy
  have hy' : (((Real.sqrt 2 * x - 1 / 2 : ℝ)) : Torus) = 0 := by
    rw [AddCircle.coe_sub, hy, sub_self]
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hy'
  have hm' : (m : ℝ) = Real.sqrt 2 * (n : ℝ) - 1 / 2 := by
    simpa [zsmul_eq_mul, hn'] using hm
  by_cases hnzero : n = 0
  · have hreal : (2 : ℝ) * (m : ℝ) = -1 := by simp [hnzero] at hm'; linarith
    have hint : (2 : ℤ) * m = -1 := by exact_mod_cast hreal
    omega
  · have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hnzero
    apply irrational_sqrt_two.ne_rational (2 * m + 1) (2 * n)
    push_cast
    apply (eq_div_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hnreal)).2
    linarith

private theorem denominator_pos (x : ℝ) : 0 < firstDist x + secondDist x := by
  have ha : 0 ≤ firstDist x := dist_nonneg
  have hb : 0 ≤ secondDist x := dist_nonneg
  by_contra! h
  exact no_common_zero x (by linarith) (by linarith)

private noncomputable def witness (x : ℝ) : ℂ :=
  (↑(firstDist x / (firstDist x + secondDist x)) : ℂ)

private theorem witness_bohr : @Continuous ℝ ℂ bohrTopology inferInstance witness := by
  change Continuous (fun x : BohrReal => witness x)
  have ha : Continuous (fun x : BohrReal => angle 1 x) := angle_bohr 1
  have hb : Continuous (fun x : BohrReal => angle (Real.sqrt 2) x) := angle_bohr _
  have h₁ : Continuous (fun x : BohrReal => firstDist x) := ha.dist continuous_const
  have h₂ : Continuous (fun x : BohrReal => secondDist x) := hb.dist continuous_const
  exact Complex.continuous_ofReal.comp (h₁.div (h₁.add h₂) fun x => (denominator_pos x).ne')

private theorem witness_bound (x : ℝ) : ‖witness x‖ ≤ 1 := by
  have ha : 0 ≤ firstDist x := dist_nonneg
  have hb : 0 ≤ secondDist x := dist_nonneg
  rw [witness, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ha (denominator_pos x).le)]
  exact (div_le_iff₀ (denominator_pos x)).2 (by linarith)

private theorem near_values {δ : ℝ} (hδ : 0 < δ) :
    ∃ x y : ℝ, dist x y < δ ∧ witness x = 0 ∧ witness y = 1 := by
  let α := Real.sqrt 2
  have hα : 0 < α := by dsimp [α]; positivity
  let S : Set Torus := range (fun n : ℤ => (((n • α : ℝ)) : Torus))
  have hS : Dense S := AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa [α] using irrational_sqrt_two)
  have hpre : Dense ((fun t : ℝ => (t : Torus)) ⁻¹' S) := QuotientAddGroup.dense_preimage_mk.mpr hS
  obtain ⟨t, ht, htclose⟩ := hpre.exists_dist_lt (1 / 2 : ℝ) (mul_pos hα hδ)
  obtain ⟨n, hn⟩ := ht
  change (((n • α : ℝ)) : Torus) = (t : Torus) at hn
  let y := (n : ℝ) + (1 / 2 - t) / α
  have hy : α * y = (n : ℝ) * α + (1 / 2 - t) := by
    dsimp [y]
    rw [mul_add, mul_div_cancel₀ _ hα.ne']
    ring
  have hb : secondDist y = 0 := by
    unfold secondDist
    apply dist_eq_zero.mpr
    rw [angle_apply, hy, AddCircle.coe_add, AddCircle.coe_sub]
    rw [zsmul_eq_mul] at hn
    rw [hn]
    abel
  refine ⟨(n : ℝ), y, ?_, ?_, ?_⟩
  · rw [Real.dist_eq] at htclose ⊢
    have ht' : |(1 / 2 : ℝ) - t| < α * δ := by simpa [abs_sub_comm] using htclose
    have heq : (n : ℝ) - y = -((1 / 2 - t) / α) := by dsimp [y]; ring
    rw [heq, abs_neg, abs_div, abs_of_pos hα]
    exact (div_lt_iff₀ hα).2 (by simpa [mul_comm] using ht')
  · simp [witness, int_zero]
  · have ha : firstDist y ≠ 0 := fun h => no_common_zero y h hb
    simp [witness, hb, div_self ha]

private theorem span_uniformContinuous {g : ℝ → ℂ}
    (hg : g ∈ Submodule.span ℂ characterFunctions) : UniformContinuous g := by
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨χ, rfl⟩ := hf
    have h : UniformContinuous (χ.val : ℝ → Circle) :=
      uniformContinuous_monoidHom_of_continuous (f := χ.val.toMonoidHom) χ.property
    exact uniformContinuous_subtype_val.comp h
  | zero => exact uniformContinuous_const
  | add f g hf hg ihf ihg => exact ihf.add ihg
  | smul c f hf ih => exact ih.const_smul c

private theorem witness_not_almostPeriodic : witness ∉ almostPeriodic := by
  intro h
  obtain ⟨g, hg, hd⟩ := h (1 / 4) (by norm_num)
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuous_iff.mp (span_uniformContinuous hg) (1 / 4) (by norm_num)
  obtain ⟨x, y, hxy, hx, hy⟩ := near_values hδ
  have h₁ : dist (witness x) (g x) < 1 / 4 := by simpa only [dist_eq_norm] using hd x
  have h₂ : dist (g x) (g y) < 1 / 4 := hdist hxy
  have h₃ : dist (g y) (witness y) < 1 / 4 := by rw [dist_comm, dist_eq_norm]; exact hd y
  have h₄ : dist (witness x) (witness y) = 1 := by simp [hx, hy]
  have hb := dist_triangle (witness x) (g x) (witness y)
  have hc := dist_triangle (g x) (g y) (witness y)
  linarith

end OMA.S_mo_506494

open OMA.S_mo_506494

theorem OMA.solution : type_of% @OMA.S_mo_506494.main :=
  ⟨witness, witness_bohr, ⟨1, witness_bound⟩, witness_not_almostPeriodic⟩
