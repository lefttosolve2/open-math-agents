import OMAStatements.S_mo_476117
import Mathlib

-- Problem: mo-476117
-- Upstream: https://mathoverflow.net/questions/476117
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_476117

open Filter Topology MeasureTheory
open OMA.S_mo_476117

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {U V : ℝ → H →L[ℂ] H}

noncomputable def orbit (U V : ℝ → H →L[ℂ] H) (t : ℝ) :
    (H →L[ℂ] H) →L[ℝ] (H →L[ℂ] H) :=
  ContinuousLinearMap.mulLeftRight ℝ (H →L[ℂ] H) (U t) (V (-t))

lemma orbit_apply (t : ℝ) (A : H →L[ℂ] H) :
    orbit U V t A = U t * A * V (-t) := by
  rfl

lemma orbit_zero (hU : IsUnitaryGroup U) (hV : IsUnitaryGroup V) (A : H →L[ℂ] H) :
    orbit U V 0 A = A := by
  simp [orbit_apply, hU.zero, hV.zero]

lemma orbit_add (hU : IsUnitaryGroup U) (hV : IsUnitaryGroup V) (s t : ℝ)
    (A : H →L[ℂ] H) :
    orbit U V (s + t) A = orbit U V s (orbit U V t A) := by
  rw [orbit_apply, orbit_apply, orbit_apply, hU.add, neg_add_rev, hV.add]
  simp only [mul_assoc]

lemma orbit_norm_le (hU : IsUnitaryGroup U) (hV : IsUnitaryGroup V) (t : ℝ)
    (A : H →L[ℂ] H) :
    ‖orbit U V t A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
  intro x
  rw [orbit_apply, mul_apply_eq_comp, mul_apply_eq_comp, hU.isometry]
  simpa only [hV.isometry] using A.le_opNorm (V (-t) x)

lemma orbit_dist_le (hU : IsUnitaryGroup U) (hV : IsUnitaryGroup V) (t : ℝ)
    (A B : H →L[ℂ] H) :
    dist (orbit U V t A) (orbit U V t B) ≤ dist A B := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact orbit_norm_le hU hV t (A - B)

lemma average (hU : IsUnitaryGroup U) (hV : IsUnitaryGroup V)
    (hc : Continuous (fun t => orbit U V t (1 : H →L[ℂ] H)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A B : H →L[ℂ] H, IsUnit A ∧ ‖A - 1‖ < ε ∧
      HasDerivAt (fun t => orbit U V t A) B 0 := by
  let F : ℝ → H →L[ℂ] H := fun t => orbit U V t 1
  have hF : Continuous F := hc
  have hF0 : F 0 = 1 := orbit_zero hU hV 1
  let η : ℝ := min ε 1 / 2
  have hη : 0 < η := by
    dsimp [η]
    positivity
  have hηε : η < ε := by
    have := min_le_left ε (1 : ℝ)
    dsimp [η]
    linarith
  have hη1 : η < 1 := by
    have := min_le_right ε (1 : ℝ)
    dsimp [η]
    linarith
  obtain ⟨d, hd, hclose⟩ := Metric.continuousAt_iff.mp hF.continuousAt η hη
  let r := d / 2
  have hr : 0 < r := by
    dsimp [r]
    positivity
  let A : H →L[ℂ] H := r⁻¹ • ∫ s in (0 : ℝ)..r, F s
  have hAeq : A - 1 = r⁻¹ • ∫ s in (0 : ℝ)..r, (F s - 1) := by
    rw [intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)]
    rw [intervalIntegral.integral_const, sub_zero, smul_sub, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hbound : ‖∫ s in (0 : ℝ)..r, (F s - 1)‖ ≤ η * r := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s : ℝ => F s - 1) (a := 0) (b := r) (C := η) ?_
    · simpa only [sub_zero, abs_of_pos hr] using h
    · rw [Set.uIoc_of_le hr.le]
      intro s hs
      have hsd : dist s 0 < d := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
        have := hs.2
        dsimp [r] at this
        linarith
      have hh := hclose hsd
      rw [hF0, dist_eq_norm] at hh
      exact hh.le
  have hA : ‖A - 1‖ ≤ η := by
    rw [hAeq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    calc
      r⁻¹ * ‖∫ s in (0 : ℝ)..r, (F s - 1)‖ ≤ r⁻¹ * (η * r) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hr.le)
      _ = η := by field_simp
  have hunit : IsUnit A := by
    have hlt : ‖1 - A‖ < 1 := by rw [norm_sub_rev]; exact hA.trans_lt hη1
    have hu := (Units.oneSub (1 - A) hlt).isUnit
    rw [Units.val_oneSub, sub_sub_cancel] at hu
    exact hu
  let P : ℝ → H →L[ℂ] H := fun t => ∫ s in (0 : ℝ)..t, F s
  have hP (t : ℝ) : HasDerivAt P (F t) t :=
    intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable _ _)
      hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  have horbit (t : ℝ) : orbit U V t A = r⁻¹ • (P (t + r) - P t) := by
    dsimp only [A, P]
    rw [map_smul, ← ContinuousLinearMap.intervalIntegral_comp_comm (orbit U V t)
      (hF.intervalIntegrable _ _)]
    have heq : (fun s => orbit U V t (F s)) = fun s => F (s + t) := by
      funext s
      change orbit U V t (orbit U V s 1) = orbit U V (s + t) 1
      rw [← orbit_add hU hV, add_comm]
    rw [heq, intervalIntegral.integral_comp_add_right, zero_add, add_comm r t]
    have hh := intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable (μ := volume) 0 t) (hF.intervalIntegrable (μ := volume) t (t + r))
    congr 1
    exact eq_sub_of_add_eq' hh
  refine ⟨A, r⁻¹ • (F r - F 0), hunit, hA.trans_lt hηε, ?_⟩
  have h1 : HasDerivAt (fun t => P (t + r)) (F r) 0 := by
    apply HasDerivAt.comp_add_const
    simpa only [zero_add] using hP r
  have hd := ((h1.sub (hP 0)).const_smul r⁻¹)
  have he : (fun t => orbit U V t A) = fun t => r⁻¹ • (P (t + r) - P t) := funext horbit
  rw [he]
  exact hd

lemma graph (hU : IsUnitaryGroup U) (hV : IsUnitaryGroup V)
    {A B : H →L[ℂ] H} (hA : IsUnit A)
    (hd : HasDerivAt (fun t => orbit U V t A) B 0) (x y : H) :
    HasDerivAt (fun t => V t x) y 0 ↔
      HasDerivAt (fun t => U t (A x)) (A y + B x) 0 := by
  let F : ℝ → H →L[ℂ] H := fun t => orbit U V t A
  have hF0 : F 0 = A := orbit_zero hU hV A
  have hV0 : V 0 x = x := by rw [hV.zero, one_apply_eq_self]
  have heq (t : ℝ) : U t (A x) = F t (V t x) := by
    have hi : V (-t) * V t = 1 := by rw [← hV.add, neg_add_cancel, hV.zero]
    change U t (A x) = (orbit U V t A) (V t x)
    rw [orbit_apply]
    change (U t * A) x = ((U t * A * V (-t)) * V t) x
    rw [mul_assoc (U t * A), hi, mul_one]
  have hcorr : HasDerivAt (fun t => (F t - A) (V t x)) (B x) 0 := by
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    have hD := hasDerivAt_iff_tendsto_slope_zero.mp hd
    change Tendsto (fun t => t⁻¹ • (F (0 + t) - F 0)) _ _ at hD
    simp only [zero_add, hF0] at hD
    have hVx : Tendsto (fun t => V t x) (𝓝[≠] (0 : ℝ)) (𝓝 (V 0 x)) :=
      ((hV.strong x).continuousAt.tendsto (x := 0)).mono_left nhdsWithin_le_nhds
    rw [hV0] at hVx
    have hpair := hVx.prodMk_nhds hD
    have happly := ((ContinuousLinearMap.apply ℂ H).continuous₂.continuousAt.tendsto
      (x := (x, B))).comp hpair
    simpa only [Function.comp_def, Function.uncurry, ContinuousLinearMap.apply_apply,
      smul_apply, zero_add, hF0, sub_self, zero_apply,
      sub_zero] using happly
  constructor
  · intro hv
    have hAv : HasDerivAt (fun t => A (V t x)) (A y) 0 :=
      (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hv
    have hsum := hAv.add hcorr
    convert hsum using 1
    ext t
    change U t (A x) = A (V t x) + (F t - A) (V t x)
    rw [heq, sub_apply]
    abel
  · intro hu
    have hsub := hu.sub hcorr
    have hAv : HasDerivAt (fun t => A (V t x)) (A y) 0 := by
      convert hsub using 1
      · ext t
        change A (V t x) = U t (A x) - (F t - A) (V t x)
        rw [heq, sub_apply]
        abel
      · abel
    obtain ⟨a, rfl⟩ := hA
    have hback := ((↑a⁻¹ : H →L[ℂ] H).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hAv
    have hinv (z : H) : (↑a⁻¹ : H →L[ℂ] H) ((↑a : H →L[ℂ] H) z) = z := by
      rw [← mul_apply_eq_comp, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        one_apply_eq_self]
    change HasDerivAt (fun t => (↑a⁻¹ : H →L[ℂ] H) ((↑a : H →L[ℂ] H) (V t x)))
      ((↑a⁻¹ : H →L[ℂ] H) ((↑a : H →L[ℂ] H) y)) 0 at hback
    simpa only [hinv] using hback

lemma continuous_of_approx (hU : IsUnitaryGroup U) (hV : IsUnitaryGroup V)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ A B : H →L[ℂ] H, ‖A - 1‖ < ε ∧
      HasDerivAt (fun t => orbit U V t A) B 0) :
    Continuous (fun t => orbit U V t (1 : H →L[ℂ] H)) := by
  apply Metric.continuous_iff.mpr
  intro t ε hε
  obtain ⟨A, B, hA, hd⟩ := ha (ε / 3) (by positivity)
  obtain ⟨d, hdpos, hclose⟩ := Metric.continuousAt_iff.mp hd.continuousAt (ε / 3) (by positivity)
  refine ⟨d, hdpos, fun s hs => ?_⟩
  have hmid : dist (orbit U V s A) (orbit U V t A) < ε / 3 := by
    have he : s = t + (s - t) := by ring
    calc
      dist (orbit U V s A) (orbit U V t A) =
          dist (orbit U V t (orbit U V (s - t) A)) (orbit U V t A) := by
        conv_lhs => rw [he, orbit_add hU hV]
      _ ≤ dist (orbit U V (s - t) A) A := orbit_dist_le hU hV t _ _
      _ < ε / 3 := by
        have hh : dist (s - t) 0 < d := by simpa only [Real.dist_eq, sub_zero] using hs
        simpa only [orbit_zero hU hV] using hclose hh
  have hl := orbit_dist_le hU hV s 1 A
  have hr := orbit_dist_le hU hV t A 1
  have he : dist (1 : H →L[ℂ] H) A = ‖A - 1‖ := by rw [dist_comm, dist_eq_norm]
  rw [he] at hl
  have he' : dist A (1 : H →L[ℂ] H) = ‖A - 1‖ := dist_eq_norm _ _
  rw [he'] at hr
  linarith [dist_triangle4 (orbit U V s 1) (orbit U V s A) (orbit U V t A) (orbit U V t 1)]

end OMA.Aux_mo_476117

theorem OMA.solution : type_of% @OMA.S_mo_476117.main := by
  intro H _ _ _ U V hU hV
  open OMA.Aux_mo_476117 in
  constructor
  · intro hc ε hε
    have hc' : Continuous (fun t => orbit U V t (1 : H →L[ℂ] H)) := by
      simpa only [Function.comp_def, neg_neg, orbit_apply, mul_one] using hc.comp continuous_neg
    obtain ⟨A, B, hA, hnear, hd⟩ := average hU hV hc' ε hε
    exact ⟨A, B, hA, hnear, by simpa only [orbit_apply] using hd, graph hU hV hA hd⟩
  · intro ha
    have hc := continuous_of_approx hU hV (by
      intro ε hε
      obtain ⟨A, B, _, hnear, hd, _⟩ := ha ε hε
      exact ⟨A, B, hnear, by simpa only [orbit_apply] using hd⟩)
    simpa only [Function.comp_def, orbit_apply, mul_one, neg_neg] using hc.comp continuous_neg
