import OMAStatements.S_mo_151101

namespace MO151101
open OMA.S_mo_151101 MeasureTheory
open scoped Pointwise

theorem inner (C : Set Plane) (hC : IsCompact C) (hc : Convex ℝ C) (h0 : 0 ∈ C)
    (hV : volume C = 1) (R : ℝ) (hR : ∀ x ∈ C, ‖x‖ ≤ R) :
    ∃ D : Set Plane, MeasurableSet D ∧ D ⊆ C ∧ volume.real D = 1/4 ∧
      ∀ x ∈ D, ‖x‖ ≤ R/2 := by
  refine ⟨((1/2 : ℝ) • C), (hC.smul (1/2 : ℝ)).measurableSet, ?_, ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hc.smul_mem_of_zero_mem h0 hx ⟨by norm_num, by norm_num⟩
  · rw [measureReal_def, Measure.addHaar_smul_of_nonneg volume (by norm_num : (0 : ℝ) ≤ 1/2) C,
      hV, mul_one]
    norm_num [Plane, finrank_euclideanSpace_fin]
  · rintro _ ⟨x,hx,rfl⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    linarith [hR x hx]



-- Splice inside namespace MO151101; needs Mathlib only.
theorem pt (a b R r u : ℝ) (hr : 0 ≤ r) (hrR : r ≤ R) (hu : 0 ≤ u)
    (inner : Prop) [Decidable inner] (hi : inner → r ≤ R/2) :
    a*Real.sqrt u+b*r*u ≤ (max b 0*R+max a 0/2)*u + max a 0/2 -
      (if inner then max a 0*(max b 0*R)/(2*(max a 0+max b 0*R)) else 0) := by
  let A : ℝ := max a 0
  let B : ℝ := max b 0
  let V : ℝ := B * R
  let s : ℝ := Real.sqrt u
  have hA : 0 ≤ A := le_max_right a 0
  have hB : 0 ≤ B := le_max_right b 0
  have hV : 0 ≤ V := mul_nonneg hB (hr.trans hrR)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = u := Real.sq_sqrt hu
  have ha : a*s ≤ A*s := mul_le_mul_of_nonneg_right (le_max_left a 0) hs
  have hb : b*r*u ≤ B*r*u := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left b 0) hr) hu
  change a*s+b*r*u ≤ (V+A/2)*u+A/2-(if inner then A*V/(2*(A+V)) else 0)
  by_cases h : inner
  · rw [if_pos h]
    have hx : B*r*u ≤ V/2*u := by
      apply mul_le_mul_of_nonneg_right _ hu
      calc B*r ≤ B*(R/2) := mul_le_mul_of_nonneg_left (hi h) hB
           _ = V/2 := by dsimp [V]; ring
    by_cases hD : A+V = 0
    · have hzA : A = 0 := by nlinarith [hA, hV]
      have hzV : V = 0 := by nlinarith [hA, hV]
      have haz : a*s ≤ 0 := by simpa only [hzA, zero_mul] using ha
      have hxz : B*r*u ≤ 0 := by simpa only [hzV, zero_div, zero_mul] using hx
      simpa [hzA, hzV] using (show a*s + b*r*u ≤ 0 by linarith only [haz, hb, hxz])
    · have hpos : 0 < 2*(A+V) := by rcases lt_or_gt_of_ne hD with hlt | hgt <;> nlinarith [hA, hV]
      have hgap : A*V/(2*(A+V)) ≤ ((A+V)/2)*u + A/2 - A*s := by
        apply (div_le_iff₀ hpos).2
        rw [← hs2]
        nlinarith only [sq_nonneg ((A+V)*s - A)]
      linarith
  · rw [if_neg h, sub_zero]
    have hx : B*r*u ≤ V*u := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrR hB) hu
    have hy : 2*s ≤ u+1 := by nlinarith only [sq_nonneg (s-1), hs2]
    have hz := mul_le_mul_of_nonneg_left hy hA
    linarith

theorem intg (C : Set Plane) (hC : IsCompact C) (hV : volume C = 1)
    (R : ℝ) (_hR : ∀ x ∈ C, ‖x‖ ≤ R) (f : Plane → ℝ) (hf : IntegrableOn f C)
    (a b : ℝ) : IntegrableOn (fun x => a*Real.sqrt (f x) + b*‖x‖*f x) C := by
  have h1 : IntegrableOn (fun _ : Plane => (1 : ℝ)) C :=
    integrableOn_const (by rw [hV]; simp)
  have hdom : Integrable (fun x => 1 + ‖f x‖) (volume.restrict C) := h1.add hf.norm
  have hs : Integrable (fun x => Real.sqrt (f x)) (volume.restrict C) := by
    apply hdom.mono' (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
    by_cases hx : 0 ≤ f x
    · rw [abs_of_nonneg hx]
      nlinarith [Real.sq_sqrt hx, sq_nonneg (Real.sqrt (f x) - 1)]
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hx)]
      linarith [abs_nonneg (f x)]
  have hr : IntegrableOn (fun x => ‖x‖ * f x) C :=
    IntegrableOn.continuousOn_mul continuous_norm.continuousOn hf hC
  have hh := (hs.const_mul a).add (hr.const_mul b)
  change Integrable (fun x => a * Real.sqrt (f x) + b * ‖x‖ * f x) (volume.restrict C)
  change Integrable (fun x => a * Real.sqrt (f x) + b * (‖x‖ * f x)) (volume.restrict C) at hh
  simpa only [mul_assoc] using hh


end MO151101

open MO151101 OMA.S_mo_151101 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_151101.main := by
  classical
  intro C hC hc h0 hV R _ hR a b f hf0 hf hz
  obtain ⟨D, hm, hs, hvol, hRad⟩ := inner C hC hc h0 hV R hR
  let A := max a 0
  let V := max b 0 * R
  let g := A*V/(2*(A+V))
  let μ := (volume : Measure Plane).restrict C
  have hμ : μ Set.univ = 1 := by simp [μ, hV]
  letI : IsFiniteMeasure μ := ⟨by rw [hμ]; norm_num⟩
  have hmf : Integrable f μ := hf
  have hi : Integrable (D.indicator (fun _ : Plane => g)) μ := (integrable_const g).indicator hm
  have hg : Integrable (fun x => (V+A/2)*f x + A/2) μ := (hmf.const_mul _).add (integrable_const _)
  have hint : (∫ x, D.indicator (fun _ : Plane => g) x ∂μ) = 1/4*g := by
    rw [integral_indicator_const g hm]
    have h : μ.real D = 1/4 := by
      simpa [μ, Measure.real_def, Measure.restrict_apply hm, Set.inter_eq_left.mpr hs] using hvol
    simp [h, smul_eq_mul]
  have ha : ∀ᵐ x ∂μ, x ∈ C := ae_restrict_mem hC.measurableSet
  have hpt : (fun x => a*Real.sqrt (f x)+b*‖x‖*f x) ≤ᵐ[μ]
      (fun x => ((V+A/2)*f x+A/2) - D.indicator (fun _ : Plane => g) x) := by
    filter_upwards [ha, hf0] with x hx hfx
    simpa [Set.indicator, A,V,g] using pt a b R ‖x‖ (f x) (norm_nonneg x) (hR x hx) hfx (x ∈ D) (fun hh => hRad x hh)
  have h := integral_mono_ae (intg C hC hV R hR f hf a b) (hg.sub hi) hpt
  change (∫ x, a*Real.sqrt (f x)+b*‖x‖*f x ∂μ) ≤ A+V-A*V/(8*(A+V))
  calc
    _ ≤ ∫ x, ((V+A/2)*f x+A/2) - D.indicator (fun _ : Plane => g) x ∂μ := h
    _ = (V+A/2)*1 + A/2 - (1/4)*g := by
      rw [integral_sub hg hi, integral_add (hmf.const_mul _) (integrable_const _), integral_const_mul, hint, integral_const, Measure.real_def, hμ]
      change (V+A/2)*(∫ x in C, f x) + _ - _ = _
      simp [hz]
    _ = A+V-A*V/(8*(A+V)) := by dsimp [g]; simp only [div_eq_mul_inv, mul_inv_rev]; ring
