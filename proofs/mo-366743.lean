import OMAStatements.S_mo_366743
import Mathlib

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_366743 MeasureTheory
open scoped ENNReal

private theorem overlap {G : Type} [Fintype G] [AddCommGroup G] (h : Image G)
    (μ : Measure (Image G)) (S : Set (Image G)) (T : Image G → Image G)
    (hT : Measurable T) (f : Image G) (hf : f ∈ S) (g : Image G) (hg : g ∈ S)
    (ρ : Measure (Image G)) (p q : Image G → ℝ≥0∞) (hp : Measurable p) (hq : Measurable q)
    (hpf : obs h μ f = ρ.withDensity p) (hqg : obs h μ g = ρ.withDensity q) :
    edist f g * (∫⁻ y, min (p y) (q y) ∂ρ) ≤ 2 * risk h μ S T := by
  have meas (v : Image G) : Measurable (fun y => edist (T y) v) := hT.edist measurable_const
  have bound (v : Image G) (hv : v ∈ S) : (∫⁻ y, edist (T y) v ∂(obs h μ v)) ≤
      risk h μ S T := le_iSup (fun z : S => ∫⁻ y, edist (T y) z.val ∂(obs h μ z.val)) ⟨v, hv⟩
  rw [← lintegral_const_mul _ (hp.min hq), two_mul]
  calc
    _ ≤ ∫⁻ y, p y * edist (T y) f + q y * edist (T y) g ∂ρ := by
      apply lintegral_mono
      intro y
      change edist f g * min (p y) (q y) ≤ _
      rw [mul_comm]
      calc
        _ ≤ min (p y) (q y) * (edist (T y) f + edist (T y) g) := by
          gcongr
          simpa only [edist_comm f (T y)] using edist_triangle f (T y) g
        _ ≤ p y * edist (T y) f + q y * edist (T y) g := by
          rw [mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) zero_le)
            (mul_le_mul_of_nonneg_right (min_le_right _ _) zero_le)
    _ = (∫⁻ y, edist (T y) f ∂(obs h μ f)) + ∫⁻ y, edist (T y) g ∂(obs h μ g) := by
      have measProd : Measurable (fun y => p y * edist (T y) f) := hp.mul (meas f)
      rw [lintegral_add_left measProd, hpf, hqg,
        lintegral_withDensity_eq_lintegral_mul ρ hp (meas f),
        lintegral_withDensity_eq_lintegral_mul ρ hq (meas g)]
      rfl
    _ ≤ _ := add_le_add (bound f hf) (bound g hg)

theorem OMA.solution : type_of% @OMA.S_mo_366743.main := by
  intro G _ _ h μ _ S T hT
  refine ⟨overlap h μ S T hT, ?_⟩
  rintro ⟨v, hv, null, line⟩
  have law (a : ℝ) : obs h μ (a • v) = μ := by
    have ha : blur h (a • v) = a • blur h v := by
      ext i
      change ∑ j, (a * v j) * h (i - j) = a * ∑ j, v j * h (i - j)
      simp_rw [mul_assoc, Finset.mul_sum]
    simp [obs, ha, null]
  have obsOne (a : ℝ) : obs h μ (a • v) = μ.withDensity (fun _ => 1) := by
    rw [law]
    exact withDensity_one.symm
  by_contra hr
  let R := 2 * risk h μ S T
  have hR : R ≠ ∞ := ENNReal.mul_ne_top (by simp) hr
  let a := (R.toReal + 1) / ‖v‖
  have hvpos := norm_pos_iff.mpr hv
  have hapos : 0 < a := div_pos (by positivity) hvpos
  have H := overlap h μ S T hT (a • v) (line a) (0 • v) (line 0) μ
    (fun _ => 1) (fun _ => 1) measurable_const measurable_const (obsOne a) (obsOne 0)
  have scaled : ‖a‖ * ‖v‖ = R.toReal + 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hapos]
    exact div_mul_cancel₀ _ hvpos.ne'
  have he : ENNReal.ofReal (R.toReal + 1) ≤ R := by
    have hd : edist (a • v) ((0 : ℝ) • v) = ENNReal.ofReal (R.toReal + 1) := by
      rw [zero_smul, edist_dist, dist_zero_right, norm_smul, scaled]
    rw [hd] at H
    simpa using H
  linarith [(ENNReal.ofReal_le_iff_le_toReal hR).mp he]
