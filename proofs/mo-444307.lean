import OMAStatements.S_mo_444307

/-!
Take a bump function equal to one near the interior point `(0, 1/2)`.
All of its derivative terms vanish there. The remaining term is bounded
below in absolute value by a positive multiple of `x⁻²` on a rectangle
directly to the right of the singular line. This term is not integrable
on the rectangle, as is seen by taking horizontal sections.
-/

open Set MeasureTheory Filter
open scoped ContDiff ENNReal Topology

noncomputable section

namespace OMA.S_mo_444307

private theorem locally_constant_expression (α β γ c : ℝ)
    {u : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hu : u =ᶠ[𝓝 z] (fun _ => 1)) :
    perturbed α β γ c u z =
      γ * (γ + 1) / z.1 ^ 2 - α * c ^ (-1 / β) * γ / z.1 := by
  have hx : dx u =ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [hu.fderiv (𝕜 := ℝ)] with w hw
    simp [dx, hw]
  have hy : dy u =ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [hu.fderiv (𝕜 := ℝ)] with w hw
    simp [dy, hw]
  have hxx : dx (dx u) z = 0 := by
    simp [dx, hx.fderiv_eq (𝕜 := ℝ)]
  have hxy : dx (dy u) z = 0 := by
    simp [dx, hy.fderiv_eq (𝕜 := ℝ)]
  have hyy : dy (dy u) z = 0 := by
    simp [dy, hy.fderiv_eq (𝕜 := ℝ)]
  simp only [perturbed, hu.self_of_nhds, hx.self_of_nhds, hy.self_of_nhds,
    hxx, hxy, hyy]
  ring

private theorem not_integrable_inverse_square (s : ℝ) (hs : 0 < s) :
    ¬ IntegrableOn (fun x : ℝ => (x ^ 2)⁻¹) (Ioo 0 s) := by
  intro h
  have h' : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Ioo 0 s) :=
    h.congr_fun (fun x hx => by rw [Real.rpow_neg hx.1.le,
      Real.rpow_two]) measurableSet_Ioo
  have htail : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Ioi (s / 2)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by positivity)
  have hunion : Ioo (0 : ℝ) s ∪ Ioi (s / 2) = Ioi 0 := by
    ext x
    simp only [mem_union, mem_Ioo, mem_Ioi]
    constructor
    · rintro (hx | hx)
      · exact hx.1
      · linarith
    · intro hx
      by_cases hxs : x < s
      · exact Or.inl ⟨hx, hxs⟩
      · exact Or.inr (by linarith)
  apply not_integrableOn_Ioi_rpow (-2)
  rw [← hunion]
  exact h'.union htail

theorem failure (α β γ c a : ℝ) (hα : α < 1) (_hβ : β ≠ 0)
    (hγ : γ ≠ 0) (hγ' : γ ≠ -1) (_hc : 0 < c) (ha : 0 < a)
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    ∃ u : ℝ × ℝ → ℝ,
      ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ modelDomain α a ∧
        ¬ MemLp (perturbed α β γ c u) p (volume.restrict (modelDomain α a)) := by
  let l := (1 / (α - 1)) * a ^ (1 - α)
  have hl : l < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg one_pos (sub_neg.mpr hα))
      (Real.rpow_pos_of_pos ha _)
  let center : ℝ × ℝ := (0, 1 / 2)
  let r : ℝ := min (-l / 2) (1 / 4)
  have hr : 0 < r := lt_min (by linarith) (by norm_num)
  have hr₁ : r ≤ -l / 2 := min_le_left _ _
  have hr₂ : r ≤ 1 / 4 := min_le_right _ _
  let u : ContDiffBump center := ⟨r / 2, r, by positivity, by linarith⟩
  have hsupport : tsupport (u : ℝ × ℝ → ℝ) ⊆ modelDomain α a := by
    intro z hz
    rw [u.tsupport_eq] at hz
    have hdist := Metric.mem_closedBall.mp hz
    change dist z center ≤ r at hdist
    simp only [Prod.dist_eq, max_le_iff, center, Real.dist_eq, sub_zero] at hdist
    have hx := (abs_le.mp hdist.1).1
    have hy := abs_le.mp hdist.2
    change l < z.1 ∧ 0 < z.2 ∧ z.2 < 1
    exact ⟨by linarith, by linarith [hy.1], by linarith [hy.2]⟩
  refine ⟨u, u.contDiff, u.hasCompactSupport, hsupport, ?_⟩
  let A := γ * (γ + 1)
  let B := α * c ^ (-1 / β) * γ
  have hA : 0 < |A| := abs_pos.mpr (mul_ne_zero hγ (by
    intro h
    apply hγ'
    linarith))
  let s : ℝ := min (r / 2) (|A| / (2 * (|B| + 1)))
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hs₁ : s ≤ r / 2 := min_le_left _ _
  have hs₂ : s ≤ |A| / (2 * (|B| + 1)) := min_le_right _ _
  let I := Ioo (0 : ℝ) s
  let J := Ioo (1 / 2 - r / 2) (1 / 2 + r / 2)
  have hball : I ×ˢ J ⊆ Metric.ball center u.rIn := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    change 0 < x ∧ x < s at hx
    change 1 / 2 - r / 2 < y ∧ y < 1 / 2 + r / 2 at hy
    rw [Metric.mem_ball]
    change dist (x, y) center < r / 2
    simp only [Prod.dist_eq, max_lt_iff, center, Real.dist_eq, sub_zero]
    exact ⟨by simpa [abs_of_pos hx.1] using hx.2.trans_le hs₁,
      abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  have hrectangle : I ×ˢ J ⊆ modelDomain α a := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    change 0 < x ∧ x < s at hx
    change 1 / 2 - r / 2 < y ∧ y < 1 / 2 + r / 2 at hy
    change l < x ∧ 0 < y ∧ y < 1
    exact ⟨hl.trans hx.1, by linarith [hy.1], by linarith [hy.2]⟩
  let μ := (volume : Measure (ℝ × ℝ)).restrict (I ×ˢ J)
  have hvol : μ = ((volume : Measure ℝ).restrict I).prod
      ((volume : Measure ℝ).restrict J) := (Measure.prod_restrict I J).symm
  have : IsFiniteMeasure μ := by
    rw [hvol]
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
      ⟨by simp [I, Real.volume_Ioo]⟩
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict J) :=
      ⟨by simp [J, Real.volume_Ioo]⟩
    infer_instance
  intro h
  have hLp := h.mono_measure (Measure.restrict_mono hrectangle le_rfl)
  have hint : Integrable (perturbed α β γ c u) μ :=
    memLp_one_iff_integrable.mp (hLp.mono_exponent hp)
  have hlower : ∀ z ∈ I ×ˢ J,
      ‖(|A| / 2) * (z.1 ^ 2)⁻¹‖ ≤ ‖perturbed α β γ c u z‖ := by
    intro z hz
    have hz₁ : 0 < z.1 ∧ z.1 < s := hz.1
    have heq := locally_constant_expression α β γ c
      (u.eventuallyEq_one_of_mem_ball (hball hz))
    have hzsq : 0 < z.1 ^ 2 := pow_pos hz₁.1 2
    have hden : 0 < 2 * (|B| + 1) :=
      mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (abs_nonneg B) one_pos)
    have hsmall : z.1 * (2 * (|B| + 1)) ≤ |A| :=
      (le_div_iff₀ hden).mp (hz₁.2.le.trans hs₂)
    have hB : |B * z.1| ≤ |A| / 2 := by
      rw [abs_mul, abs_of_pos hz₁.1]
      nlinarith only [hsmall, hz₁.1]
    have htriangle : |A| ≤ |A - B * z.1| + |B * z.1| := by
      simpa only [sub_add_cancel] using abs_add_le (A - B * z.1) (B * z.1)
    have hsing : perturbed α β γ c u z = (A - B * z.1) / z.1 ^ 2 := by
      rw [heq]
      change A / z.1 ^ 2 - B / z.1 = _
      field_simp [hz₁.1.ne']
    rw [hsing, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ |A| / 2),
      abs_of_nonneg (inv_nonneg.mpr hzsq.le), abs_div, abs_of_pos hzsq,
      ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith) hzsq.le
  have hmeas : Measurable (fun z : ℝ × ℝ => (|A| / 2) * (z.1 ^ 2)⁻¹) := by
    fun_prop
  have hdom : Integrable (fun z : ℝ × ℝ => (|A| / 2) * (z.1 ^ 2)⁻¹) μ :=
    hint.mono hmeas.aestronglyMeasurable
      ((ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
        (Filter.Eventually.of_forall hlower))
  have hraw : Integrable (fun z : ℝ × ℝ => (z.1 ^ 2)⁻¹) μ := by
    have hA' : |A| / 2 ≠ 0 := ne_of_gt (by positivity)
    simpa only [← mul_assoc, inv_mul_cancel₀ hA', one_mul] using
      hdom.const_mul (|A| / 2)⁻¹
  rw [hvol] at hraw
  have hJ : (volume : Measure ℝ).restrict J ≠ 0 := by
    intro hzero
    have hv : (volume : Measure ℝ) J = 0 := by
      simpa using congrArg (fun ν : Measure ℝ => ν univ) hzero
    simp only [J, Real.volume_Ioo] at hv
    exact (not_le_of_gt (by linarith : 0 < 1 / 2 + r / 2 - (1 / 2 - r / 2)))
      (ENNReal.ofReal_eq_zero.mp hv)
  exact not_integrable_inverse_square s hs
    (hraw.of_comp_fst hJ)

end OMA.S_mo_444307

theorem OMA.solution : type_of% @OMA.S_mo_444307.main := by
  exact OMA.S_mo_444307.failure
