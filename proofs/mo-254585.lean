import OMAStatements.S_mo_254585

namespace OMA.S_mo_254585.Proof

open Set MeasureTheory Filter Topology
open scoped unitInterval

private noncomputable def zeroH1 : H1Data :=
  ⟨(0, 0), fun φ _ _ _ => by
    have h1 : (fun t : I => ((0 : L2) : I → ℝ) t * deriv φ t) =ᵐ[volume] 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure I)] with t ht
      rw [ht]
      simp
    have h2 : (fun t : I => ((0 : L2) : I → ℝ) t * φ t) =ᵐ[volume] 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure I)] with t ht
      rw [ht]
      simp
    rw [integral_congr_ae h1, integral_congr_ae h2]
    simp⟩

private lemma residual_nonneg (ℓ : ℝ) (f : L2) (v : H1Data) : 0 ≤ residual ℓ f v :=
  Real.sqrt_nonneg _

private lemma range_residual_nonempty (ℓ : ℝ) (f : L2) : (range (residual ℓ f)).Nonempty :=
  ⟨residual ℓ f zeroH1, zeroH1, rfl⟩

private lemma range_residual_bddBelow (ℓ : ℝ) (f : L2) : BddBelow (range (residual ℓ f)) :=
  ⟨0, by rintro _ ⟨v, rfl⟩; exact residual_nonneg ℓ f v⟩

private lemma side_nonneg (ℓ : ℝ) (f : L2) : 0 ≤ side ℓ f :=
  Real.sInf_nonneg (by rintro _ ⟨v, rfl⟩; exact residual_nonneg ℓ f v)

private lemma abs_sqrt_add_sq_sub_le {a₁ a₂ b : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    |Real.sqrt (a₁ ^ 2 + b ^ 2) - Real.sqrt (a₂ ^ 2 + b ^ 2)| ≤ |a₁ - a₂| := by
  set s₁ := Real.sqrt (a₁ ^ 2 + b ^ 2)
  set s₂ := Real.sqrt (a₂ ^ 2 + b ^ 2)
  have hs₁ : 0 ≤ s₁ := Real.sqrt_nonneg _
  have hs₂ : 0 ≤ s₂ := Real.sqrt_nonneg _
  have ha₁s₁ : a₁ ≤ s₁ := by
    calc a₁ = Real.sqrt (a₁ ^ 2) := (Real.sqrt_sq ha₁).symm
      _ ≤ s₁ := Real.sqrt_le_sqrt (by nlinarith)
  have ha₂s₂ : a₂ ≤ s₂ := by
    calc a₂ = Real.sqrt (a₂ ^ 2) := (Real.sqrt_sq ha₂).symm
      _ ≤ s₂ := Real.sqrt_le_sqrt (by nlinarith)
  by_cases hsum : s₁ + s₂ = 0
  · have h1 : s₁ = 0 := by linarith
    have h2 : s₂ = 0 := by linarith
    simp [h1, h2]
  · have hpos : 0 < s₁ + s₂ := lt_of_le_of_ne (by linarith) (Ne.symm hsum)
    have hsq : s₁ ^ 2 - s₂ ^ 2 = a₁ ^ 2 - a₂ ^ 2 := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
    have hprod : |s₁ - s₂| * (s₁ + s₂) = |a₁ - a₂| * (a₁ + a₂) := by
      rw [← abs_of_nonneg (by linarith : 0 ≤ s₁ + s₂), ← abs_mul,
        ← abs_of_nonneg (by linarith : 0 ≤ a₁ + a₂), ← abs_mul]
      congr 1
      nlinarith
    have hle : |s₁ - s₂| * (s₁ + s₂) ≤ |a₁ - a₂| * (s₁ + s₂) := by
      rw [hprod]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    exact le_of_mul_le_mul_right hle hpos

private lemma abs_residual_sub_le (ℓ : ℝ) (f₁ f₂ : L2) (v : H1Data) :
    |residual ℓ f₁ v - residual ℓ f₂ v| ≤ Real.sqrt ℓ * ‖f₁ - f₂‖ := by
  unfold residual
  have h1 := abs_sqrt_add_sq_sub_le
    (a₁ := Real.sqrt ℓ * ‖v.1.1 - f₁‖)
    (a₂ := Real.sqrt ℓ * ‖v.1.1 - f₂‖)
    (b := (Real.sqrt ℓ)⁻¹ * ‖v.1.2‖)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  refine h1.trans ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have htri : |‖v.1.1 - f₁‖ - ‖v.1.1 - f₂‖| ≤ ‖(v.1.1 - f₁) - (v.1.1 - f₂)‖ :=
    abs_norm_sub_norm_le _ _
  have heq : (v.1.1 - f₁) - (v.1.1 - f₂) = -(f₁ - f₂) := by abel
  rw [heq, norm_neg] at htri
  exact htri

private lemma side_sub_le_data (ℓ : ℝ) (f₁ f₂ : L2) :
    side ℓ f₁ - side ℓ f₂ ≤ Real.sqrt ℓ * ‖f₁ - f₂‖ := by
  rw [sub_le_iff_le_add]
  unfold side
  have hle : sInf (range (residual ℓ f₁)) - Real.sqrt ℓ * ‖f₁ - f₂‖ ≤
      sInf (range (residual ℓ f₂)) := by
    refine le_csInf (range_residual_nonempty ℓ f₂) ?_
    rintro _ ⟨v, rfl⟩
    have hv1 : sInf (range (residual ℓ f₁)) ≤ residual ℓ f₁ v :=
      csInf_le (range_residual_bddBelow ℓ f₁) ⟨v, rfl⟩
    have hdiff : residual ℓ f₁ v - residual ℓ f₂ v ≤ Real.sqrt ℓ * ‖f₁ - f₂‖ :=
      (le_abs_self _).trans (abs_residual_sub_le ℓ f₁ f₂ v)
    linarith
  linarith

private lemma abs_side_sub_le_data (ℓ : ℝ) (f₁ f₂ : L2) :
    |side ℓ f₁ - side ℓ f₂| ≤ Real.sqrt ℓ * ‖f₁ - f₂‖ := by
  rw [abs_le]
  constructor
  · have h := side_sub_le_data ℓ f₂ f₁
    rw [norm_sub_rev] at h
    linarith
  · exact side_sub_le_data ℓ f₁ f₂

private lemma residual_le_mul_of_pos {ℓ₁ ℓ₂ : ℝ} (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂)
    (f : L2) (v : H1Data) :
    residual ℓ₁ f v ≤ max (Real.sqrt (ℓ₁ / ℓ₂)) (Real.sqrt (ℓ₂ / ℓ₁)) * residual ℓ₂ f v := by
  set r := max (Real.sqrt (ℓ₁ / ℓ₂)) (Real.sqrt (ℓ₂ / ℓ₁))
  have hr : 0 ≤ r := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  have hsq1 : Real.sqrt ℓ₁ = Real.sqrt (ℓ₁ / ℓ₂) * Real.sqrt ℓ₂ := by
    rw [← Real.sqrt_mul (div_nonneg h₁.le h₂.le), div_mul_cancel₀ _ h₂.ne']
  have hsq2 : (Real.sqrt ℓ₁)⁻¹ = Real.sqrt (ℓ₂ / ℓ₁) * (Real.sqrt ℓ₂)⁻¹ := by
    rw [Real.sqrt_div h₂.le, div_mul_eq_mul_div, mul_inv_cancel₀ (Real.sqrt_pos.mpr h₂).ne',
      one_div]
  have ha : Real.sqrt ℓ₁ * ‖v.1.1 - f‖ ≤ r * (Real.sqrt ℓ₂ * ‖v.1.1 - f‖) := by
    rw [hsq1, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hb : (Real.sqrt ℓ₁)⁻¹ * ‖v.1.2‖ ≤ r * ((Real.sqrt ℓ₂)⁻¹ * ‖v.1.2‖) := by
    rw [hsq2, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _))
  unfold residual
  rw [← Real.sqrt_sq hr, ← Real.sqrt_mul (sq_nonneg r)]
  apply Real.sqrt_le_sqrt
  have ha2 : (Real.sqrt ℓ₁ * ‖v.1.1 - f‖) ^ 2 ≤ (r * (Real.sqrt ℓ₂ * ‖v.1.1 - f‖)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ha 2
  have hb2 : ((Real.sqrt ℓ₁)⁻¹ * ‖v.1.2‖) ^ 2 ≤ (r * ((Real.sqrt ℓ₂)⁻¹ * ‖v.1.2‖)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _)) hb 2
  nlinarith

private lemma side_le_mul_of_pos {ℓ₁ ℓ₂ : ℝ} (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) (f : L2) :
    side ℓ₁ f ≤ max (Real.sqrt (ℓ₁ / ℓ₂)) (Real.sqrt (ℓ₂ / ℓ₁)) * side ℓ₂ f := by
  set r := max (Real.sqrt (ℓ₁ / ℓ₂)) (Real.sqrt (ℓ₂ / ℓ₁))
  have hr_pos : 0 < r := lt_of_lt_of_le (Real.sqrt_pos.mpr (div_pos h₁ h₂)) (le_max_left _ _)
  unfold side
  rw [← div_le_iff₀' hr_pos]
  refine le_csInf (range_residual_nonempty ℓ₂ f) ?_
  rintro _ ⟨v, rfl⟩
  rw [div_le_iff₀' hr_pos]
  exact (csInf_le (range_residual_bddBelow ℓ₁ f) ⟨v, rfl⟩).trans
    (residual_le_mul_of_pos h₁ h₂ f v)

private lemma one_le_ratio {ℓ₁ ℓ₂ : ℝ} (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) :
    1 ≤ max (Real.sqrt (ℓ₁ / ℓ₂)) (Real.sqrt (ℓ₂ / ℓ₁)) := by
  rcases le_total ℓ₁ ℓ₂ with h | h
  · exact le_trans (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div h₁).mpr h))
      (le_max_right _ _)
  · exact le_trans (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div h₂).mpr h))
      (le_max_left _ _)

private lemma abs_side_sub_le_len {ℓ₁ ℓ₂ : ℝ} (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) (f : L2) :
    |side ℓ₁ f - side ℓ₂ f| ≤
      (max (Real.sqrt (ℓ₁ / ℓ₂)) (Real.sqrt (ℓ₂ / ℓ₁)) - 1) *
        max (Real.sqrt (ℓ₁ / ℓ₂)) (Real.sqrt (ℓ₂ / ℓ₁)) * side ℓ₂ f := by
  set r := max (Real.sqrt (ℓ₁ / ℓ₂)) (Real.sqrt (ℓ₂ / ℓ₁))
  have hr1 : 1 ≤ r := one_le_ratio h₁ h₂
  have h12 : side ℓ₁ f ≤ r * side ℓ₂ f := side_le_mul_of_pos h₁ h₂ f
  have h21 : side ℓ₂ f ≤ r * side ℓ₁ f := by
    have := side_le_mul_of_pos h₂ h₁ f
    rwa [max_comm] at this
  have hs2 : 0 ≤ side ℓ₂ f := side_nonneg ℓ₂ f
  rw [abs_le]
  constructor
  · have hle : side ℓ₂ f - side ℓ₁ f ≤ (r - 1) * side ℓ₁ f := by linarith
    have hle2 : (r - 1) * side ℓ₁ f ≤ (r - 1) * (r * side ℓ₂ f) :=
      mul_le_mul_of_nonneg_left h12 (by linarith)
    linarith
  · have hle : side ℓ₁ f - side ℓ₂ f ≤ (r - 1) * side ℓ₂ f := by linarith
    have hle2 : (r - 1) * side ℓ₂ f ≤ (r - 1) * r * side ℓ₂ f := by
      have : (r - 1) ≤ (r - 1) * r := by nlinarith
      exact mul_le_mul_of_nonneg_right this hs2
    linarith

private lemma continuous_toLp_of_continuous_eval {X : Type*} [TopologicalSpace X]
    (F : X → C(I, ℝ)) (hF : Continuous (fun p : X × I => F p.1 p.2)) :
    Continuous (fun x : X => ContinuousMap.toLp 2 (volume : Measure I) ℝ (F x)) := by
  have hcont_C : Continuous F := ContinuousMap.continuous_of_continuous_uncurry F hF
  have hcont_toLp : Continuous (ContinuousMap.toLp 2 (volume : Measure I) ℝ : C(I, ℝ) → L2) :=
    (ContinuousMap.toLp 2 (volume : Measure I) ℝ).continuous
  exact hcont_toLp.comp hcont_C

private lemma continuous_leftDatum (f : C(I, ℝ)) : Continuous (leftDatum f) := by
  apply continuous_toLp_of_continuous_eval
    (fun x => f.comp ⟨Set.Icc.convexComb 0 (unitPoint x), Set.Icc.continuous_convexComb _ _⟩)
  have hcomb : Continuous (fun p : Split × I => Set.Icc.convexComb 0 (unitPoint p.1) p.2) := by
    apply Continuous.subtype_mk
    change Continuous (fun p : Split × I => (1 - (p.2 : ℝ)) * (0 : ℝ) + (p.2 : ℝ) * (p.1 : ℝ))
    fun_prop
  exact f.continuous.comp hcomb

private lemma continuous_rightDatum (f : C(I, ℝ)) : Continuous (rightDatum f) := by
  apply continuous_toLp_of_continuous_eval
    (fun x => f.comp ⟨Set.Icc.convexComb (unitPoint x) 1, Set.Icc.continuous_convexComb _ _⟩)
  have hcomb : Continuous (fun p : Split × I => Set.Icc.convexComb (unitPoint p.1) 1 p.2) := by
    apply Continuous.subtype_mk
    change Continuous (fun p : Split × I => (1 - (p.2 : ℝ)) * (p.1 : ℝ) + (p.2 : ℝ) * (1 : ℝ))
    fun_prop
  exact f.continuous.comp hcomb

private lemma continuous_side_comp {X : Type*} [TopologicalSpace X]
    (ℓ : X → ℝ) (hℓ_pos : ∀ x, 0 < ℓ x) (hℓ : Continuous ℓ)
    (g : X → L2) (hg : Continuous g) :
    Continuous (fun x => side (ℓ x) (g x)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  change Tendsto (fun x => side (ℓ x) (g x)) (𝓝 x₀) (𝓝 (side (ℓ x₀) (g x₀)))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let r : X → ℝ := fun x => max (Real.sqrt (ℓ x / ℓ x₀)) (Real.sqrt (ℓ x₀ / ℓ x))
  have hr_cont : ContinuousAt r x₀ := by
    have h1 : ContinuousAt (fun x => Real.sqrt (ℓ x / ℓ x₀)) x₀ :=
      (Real.continuous_sqrt.continuousAt).comp
        (hℓ.continuousAt.div continuousAt_const (hℓ_pos x₀).ne')
    have h2 : ContinuousAt (fun x => Real.sqrt (ℓ x₀ / ℓ x)) x₀ :=
      (Real.continuous_sqrt.continuousAt).comp
        (continuousAt_const.div hℓ.continuousAt (hℓ_pos x₀).ne')
    exact h1.max h2
  have hr_val : r x₀ = 1 := by
    simp [r, div_self (hℓ_pos x₀).ne']
  let B : X → ℝ := fun x =>
    Real.sqrt (ℓ x) * ‖g x - g x₀‖ + (r x - 1) * r x * side (ℓ x₀) (g x₀)
  have hB_cont : ContinuousAt B x₀ := by
    have h1 : ContinuousAt (fun x => Real.sqrt (ℓ x) * ‖g x - g x₀‖) x₀ :=
      ((Real.continuous_sqrt.continuousAt).comp hℓ.continuousAt).mul
        ((hg.continuousAt.sub continuousAt_const).norm)
    have h2 : ContinuousAt (fun x => (r x - 1) * r x * side (ℓ x₀) (g x₀)) x₀ :=
      ((hr_cont.sub continuousAt_const).mul hr_cont).mul continuousAt_const
    exact h1.add h2
  have hB_val : B x₀ = 0 := by
    simp [B, hr_val]
  have hB_lt : ∀ᶠ x in 𝓝 x₀, B x < ε := by
    have ht : Tendsto B (𝓝 x₀) (𝓝 0) := by
      rw [← hB_val]
      exact hB_cont
    exact ht.eventually (Iio_mem_nhds hε)
  filter_upwards [hB_lt] with x hx
  rw [Real.dist_eq]
  have htri : |side (ℓ x) (g x) - side (ℓ x₀) (g x₀)| ≤
      |side (ℓ x) (g x) - side (ℓ x) (g x₀)| + |side (ℓ x) (g x₀) - side (ℓ x₀) (g x₀)| :=
    abs_sub_le _ _ _
  have hterm1 : |side (ℓ x) (g x) - side (ℓ x) (g x₀)| ≤ Real.sqrt (ℓ x) * ‖g x - g x₀‖ :=
    abs_side_sub_le_data (ℓ x) (g x) (g x₀)
  have hterm2 : |side (ℓ x) (g x₀) - side (ℓ x₀) (g x₀)| ≤
      (r x - 1) * r x * side (ℓ x₀) (g x₀) :=
    abs_side_sub_le_len (hℓ_pos x) (hℓ_pos x₀) (g x₀)
  exact lt_of_le_of_lt (htri.trans (add_le_add hterm1 hterm2)) hx

end OMA.S_mo_254585.Proof

theorem OMA.solution : type_of% @OMA.S_mo_254585.main := by
  intro f _
  have hL : Continuous (fun x : OMA.S_mo_254585.Split =>
      OMA.S_mo_254585.side (x : ℝ) (OMA.S_mo_254585.leftDatum f x)) :=
    OMA.S_mo_254585.Proof.continuous_side_comp
      (fun x : OMA.S_mo_254585.Split => (x : ℝ))
      (fun x => x.2.1)
      continuous_subtype_val
      (OMA.S_mo_254585.leftDatum f)
      (OMA.S_mo_254585.Proof.continuous_leftDatum f)
  have hR : Continuous (fun x : OMA.S_mo_254585.Split =>
      OMA.S_mo_254585.side (1 - (x : ℝ)) (OMA.S_mo_254585.rightDatum f x)) :=
    OMA.S_mo_254585.Proof.continuous_side_comp
      (fun x : OMA.S_mo_254585.Split => 1 - (x : ℝ))
      (fun x => sub_pos.mpr x.2.2)
      (continuous_const.sub continuous_subtype_val)
      (OMA.S_mo_254585.rightDatum f)
      (OMA.S_mo_254585.Proof.continuous_rightDatum f)
  exact (hL.pow 2).add (hR.pow 2)
