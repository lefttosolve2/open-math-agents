import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1

-- Step Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H3.R1.H2
-- Credit: @para1lel

/-! Scaling in the quintic discriminant estimate, Zhang, arXiv:2611.12830, §13.
The discriminant is homogeneous of degree six for weights 2, 3, 1 on f, g, h.
Consequently the integral of its positivity indicator has weight one. -/

open MeasureTheory Set Real
open scoped ENNReal

private noncomputable def D (α β f g θ h : ℝ) : ℝ :=
  g^2 * sin (5*θ+α)^2 * sin (2*θ+α+β)^2 +
  4/27*f^3*sin (5*θ+α)*sin (3*θ+α)^3 +
  2*h*f*g*sin (2*θ)*sin (5*θ+α)*sin (2*θ+α+β) +
  h^2*f^2*(sin (2*θ)^2-4/3*sin (3*θ+α)^2) +
  4*h^3*g*cos (5*θ+α)*sin (2*θ+α+β) +
  4*h^4*f*cos (2*θ) - 4*h^6

private noncomputable def slice (α β f g θ h : ℝ) : ℝ≥0∞ :=
  if 0 < D α β f g θ h then 1 else 0

private noncomputable def area (α β f g : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Icc 0 π, ∫⁻ h : ℝ, slice α β f g θ h

private lemma scale_slice (α β f g θ h s : ℝ) (hs : 0 < s) :
    slice α β (s^2*f) (s^3*g) θ (s*h) = slice α β f g θ h := by
  have he : D α β (s^2*f) (s^3*g) θ (s*h) = s^6 * D α β f g θ h := by
    unfold D
    ring
  simp only [slice, he, mul_pos_iff_of_pos_left (pow_pos hs 6)]

private lemma scale_area (α β f g s : ℝ) (hs : 0 < s) :
    area α β (s^2*f) (s^3*g) = ENNReal.ofReal s * area α β f g := by
  unfold area
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun θ => ?_
  have hi : s⁻¹ ≠ 0 := inv_ne_zero hs.ne'
  have emb : MeasurableEmbedding (fun h : ℝ => s⁻¹ * h) :=
    (MeasurableEquiv.mulLeft₀ _ hi).measurableEmbedding
  calc
    _ = ∫⁻ h : ℝ, slice α β f g θ (s⁻¹*h) := by
      refine lintegral_congr fun h => ?_
      simpa only [mul_inv_cancel_left₀ hs.ne'] using scale_slice α β f g θ (s⁻¹*h) s hs
    _ = _ := by
      rw [← emb.lintegral_map (slice α β f g θ), Real.map_volume_mul_left hi, inv_inv,
        abs_of_pos hs, lintegral_smul_measure, smul_eq_mul]

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro bound α _ β _ f hf
  let s := Real.sqrt f
  have hpos : 0 < f := by linarith
  have hs : 0 < s := Real.sqrt_pos.2 hpos
  have he : s^2 = f := Real.sq_sqrt hpos.le
  have hc : 36/17 ≤ s * (17623/10000) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rw [mul_pow, he]
    linarith only [hf]
  have h₁ : ENNReal.ofReal (17623/10000) < area α β 1 (s^3)⁻¹ :=
    bound α β (s^3)⁻¹ (by positivity)
  have h₂ := ENNReal.mul_lt_mul_right (ENNReal.ofReal_ne_zero_iff.mpr hs)
    ENNReal.ofReal_ne_top h₁
  rw [← scale_area α β 1 (s^3)⁻¹ s hs, mul_inv_cancel₀ (pow_ne_zero 3 hs.ne'),
    he, mul_one, ← ENNReal.ofReal_mul hs.le] at h₂
  exact (ENNReal.ofReal_le_ofReal hc).trans_lt h₂
