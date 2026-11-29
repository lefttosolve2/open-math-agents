import OMAStatements.S_mo_238120

open MeasureTheory Set Filter OMA.S_mo_238120

private theorem probBound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : Set Ω) : μ.real S ≤ 1 := by
  simpa using measureReal_mono (μ := μ) (subset_univ S)

private theorem defect {Ω : Type*} {a b : MeasurableSpace Ω} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {S T : Set Ω}
    (hs : MeasurableSet[a] S) (ht : MeasurableSet[b] T) :
    μ.real (S ∩ T) - μ.real S * μ.real T ≤ alpha μ a b := by
  refine (le_abs_self _).trans (le_csSup ?_ ⟨S,T,hs,ht,rfl⟩)
  refine ⟨1,?_⟩
  rintro r ⟨s,t,_,_,rfl⟩
  rw [abs_le]
  have pr := mul_le_mul (probBound μ s) (probBound μ t) (measureReal_nonneg) (by norm_num)
  constructor <;> nlinarith [probBound μ (s ∩ t), measureReal_nonneg (μ := μ) (s := s ∩ t),
    mul_nonneg (measureReal_nonneg (μ := μ) (s := s)) (measureReal_nonneg (μ := μ) (s := t))]

private theorem expBound {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 2) :
    Real.exp ((v/8)^2) - 1 ≤ v/4 := by
  let r := (v/8)^2
  have hr : 0 ≤ r := sq_nonneg _
  have hs : v^2 ≤ 2*v := by nlinarith [mul_nonneg hv (sub_nonneg.mpr hv')]
  have hr' : r ≤ 1 := by dsimp [r]; nlinarith
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ))
    (sub_nonneg.mpr hr') hr (show 1-r+r=1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,mul_one,Real.exp_zero] at h
  change Real.exp r - 1 ≤ v/4
  have h1 := mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le hr
  dsimp [r] at *
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_238120.main := by
  refine ⟨8,by norm_num,?_⟩
  intro Ω a m μ hp ha X hX hB
  let g := μ[X | a]
  let e := ∫ z, X z ∂μ
  let Y := fun z => g z - e
  let S := {z | 0 ≤ Y z}
  let Z := fun z => X z + 1
  let T := fun t : ℝ => {z | t ≤ Z z}
  let α := alpha μ (MeasurableSpace.comap X (borel ℝ)) a
  have hg : Measurable[a] g := stronglyMeasurable_condExp.measurable
  have hS : MeasurableSet[a] S := measurableSet_le measurable_const (hg.sub measurable_const)
  have hxi : Integrable X μ := (integrable_const (μ := μ) (1:ℝ)).mono' hX.aestronglyMeasurable
    (by simpa [Real.norm_eq_abs] using hB)
  have hzi : Integrable Z μ := hxi.add (integrable_const _)
  have hyi : Integrable Y μ := integrable_condExp.sub (integrable_const _)
  have hz0 : (0 : Ω → ℝ) ≤ᵐ[μ] Z := by
    filter_upwards [hB] with z hz
    change 0 ≤ X z + 1
    linarith [(abs_le.mp hz).1]
  have hz2 : Z ≤ᵐ[μ] fun _ => 2 := by
    filter_upwards [hB] with z hz
    change X z + 1 ≤ 2
    linarith [(abs_le.mp hz).2]
  have ht (t : ℝ) : MeasurableSet[MeasurableSpace.comap X (borel ℝ)] (T t) :=
    measurableSet_le measurable_const ((Measurable.of_comap_le le_rfl).add measurable_const)
  have ht' (t : ℝ) : MeasurableSet (T t) := measurableSet_le measurable_const (hX.add measurable_const)
  have layer := hzi.integral_eq_integral_Ioc_meas_le hz0 hz2
  have layerS := hzi.integrableOn (s := S) |>.integral_eq_integral_Ioc_meas_le
    (ae_restrict_of_ae hz0) (ae_restrict_of_ae hz2)
  change (∫ z, Z z ∂μ) = ∫ t in Ioc 0 2, μ.real (T t) at layer
  change (∫ z in S, Z z ∂μ) = ∫ t in Ioc 0 2, (μ.restrict S).real (T t) at layerS
  have intTail (ν : Measure Ω) [IsFiniteMeasure ν] :
      IntegrableOn (fun t => ν.real (T t)) (Ioc 0 2) volume := by
    have hm : Antitone fun t => ν.real (T t) := fun x y h => measureReal_mono (fun z hz => h.trans hz)
    apply (integrableOn_const (by simp : volume (Ioc (0:ℝ) 2) ≠ ⊤)).mono'
      hm.measurable.aestronglyMeasurable (g := fun _ => ν.real univ)
    exact .of_forall (fun t => by simpa [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] using
      (measureReal_mono (μ := ν) (subset_univ (T t))))
  have hsCov : (∫ z in S, Z z ∂μ) - μ.real S * (∫ z, Z z ∂μ) ≤ 2*α := by
    rw [layerS, layer, ← integral_const_mul, ← integral_sub (intTail (μ.restrict S))
      ((intTail μ).const_mul _)]
    calc
      _ ≤ ∫ _ : ℝ in Ioc 0 2, α := by
        apply setIntegral_mono_on ((intTail _).sub ((intTail _).const_mul _))
          (integrableOn_const (by simp)) measurableSet_Ioc
        intro t _
        change (μ.restrict S).real (T t) - μ.real S * μ.real (T t) ≤ α
        rw [measureReal_restrict_apply (ht' t), mul_comm (μ.real S)]
        exact defect μ (ht t) hS
      _ = _ := by simp [setIntegral_const, Real.volume_real_Ioc, smul_eq_mul]
  have iy0 : (∫ z, Y z ∂μ) = 0 := by
    dsimp [Y, g, e]
    rw [integral_sub integrable_condExp (integrable_const _), integral_condExp ha]
    simp
  have hsY : (∫ z in S, Y z ∂μ) ≤ 2*α := by
    dsimp [Y,g,e]
    rw [integral_sub integrable_condExp.integrableOn (integrable_const _),
      setIntegral_condExp ha hxi hS, setIntegral_const, smul_eq_mul]
    dsimp [Z] at hsCov
    rw [integral_add hxi.integrableOn (integrable_const _), integral_add hxi (integrable_const _),
      setIntegral_const] at hsCov
    simpa [smul_eq_mul, mul_add, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsCov
  have iAbs : (∫ z, |Y z| ∂μ) ≤ 4*α := by
    have feq (z : Ω) : |Y z| = 2*S.indicator Y z - Y z := by
      by_cases h : z ∈ S
      · rw [indicator_of_mem h, abs_of_nonneg (show 0 ≤ Y z from h)]; ring
      · rw [indicator_of_notMem h, abs_of_neg (lt_of_not_ge (show ¬ 0 ≤ Y z from h))]; ring
    simp_rw [feq]
    rw [integral_sub ((hyi.indicator (ha S hS)).const_mul _) hyi,
      integral_const_mul, integral_indicator (ha S hS), iy0]
    linarith
  have hlo : (fun _ : Ω => (-1:ℝ)) ≤ᵐ[μ] X := hB.mono fun _ hz => (abs_le.mp hz).1
  have hhi : X ≤ᵐ[μ] fun _ => (1:ℝ) := hB.mono fun _ hz => (abs_le.mp hz).2
  have gl := condExp_mono (m := a) (integrable_const _) hxi hlo
  have gu := condExp_mono (m := a) hxi (integrable_const _) hhi
  rw [condExp_const ha] at gl gu
  have el : -1 ≤ e := by simpa [e] using integral_mono_ae (integrable_const _) hxi hlo
  have eu : e ≤ 1 := by simpa [e] using integral_mono_ae hxi (integrable_const _) hhi
  have bound : ∀ᵐ z ∂μ, Real.exp ((|Y z|/8)^2) - 1 ≤ (1/4:ℝ)*|Y z| := by
    filter_upwards [gl,gu] with z zl zu
    change -1 ≤ g z at zl
    change g z ≤ 1 at zu
    have h := expBound (abs_nonneg (Y z)) (abs_le.mpr (by dsimp [Y]; constructor <;> linarith))
    linarith
  calc
    _ ≤ ∫ z, (1/4:ℝ)*|Y z| ∂μ := by
      apply integral_mono_of_nonneg _ (hyi.abs.const_mul _) bound
      exact .of_forall fun z => sub_nonneg.mpr (Real.one_le_exp (sq_nonneg _))
    _ ≤ _ := by rw [integral_const_mul]; linarith
