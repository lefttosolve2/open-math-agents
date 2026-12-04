import OMAStatements.S_mo_332926

open Filter MeasureTheory InformationTheory Set
open scoped ENNReal Topology

namespace OMA.X_mo_332926

private theorem atomic_formula {K : Type} [MeasurableSpace K] [MeasurableSingletonClass K]
    (μ ν : ProbabilityMeasure K) (S : Finset K) (hS : (μ : Measure K) (↑S : Set K)ᶜ = 0)
    (hpos : ∀ x ∈ S, 0 < (ν : Measure K) {x}) :
    klDiv (μ : Measure K) (ν : Measure K) = ENNReal.ofReal
      (∑ x ∈ S, ((μ : Measure K) {x}).toReal *
        Real.log (((μ : Measure K) {x}).toReal / ((ν : Measure K) {x}).toReal)) := by
  classical
  let m : Measure K := μ
  let v : Measure K := ν
  let : IsProbabilityMeasure m := μ.prop
  let : IsProbabilityMeasure v := ν.prop
  change klDiv m v = _
  have hm : m = Measure.sum (fun x : S => m {(x : K)} • Measure.dirac (x : K)) := by
    have hr : m.restrict (↑S : Set K) = m :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hS)
    have hu : (⋃ x ∈ S, ({x} : Set K)) = (S : Set K) := by
      ext x
      simp
    conv_lhs => rw [← hr, ← hu]
    simpa only [Measure.restrict_singleton] using
      (Measure.restrict_biUnion_finset (μ := m) (T := S) (s := fun x => {x})
        (by intro i hi j hj hij; simpa using hij) measurableSet_singleton)
  have hac : m ≪ v := by
    rw [hm]
    apply Measure.absolutelyContinuous_sum_left
    intro x
    have hd : Measure.dirac (x : K) ≪ v := by
      intro t ht
      have hx : (x : K) ∉ t := by
        intro hxt
        exact (hpos x x.property).not_ge (ht ▸ measure_mono (singleton_subset_iff.mpr hxt))
      simp [Measure.dirac_apply, hx]
    exact hd.smul_left _
  have hint : Integrable (llr m v) m := by
    have h : Integrable (llr m v)
        (Measure.sum (fun x : S => m {(x : K)} • Measure.dirac (x : K))) :=
      integrable_sum_dirac (fun _ => measure_ne_top _ _) (hasSum_fintype _).summable
    exact Eq.subst (motive := fun μ' => Integrable (llr m v) μ') hm.symm h
  have hllr (x : K) (hx : x ∈ S) :
      llr m v x = Real.log ((m {x}).toReal / (v {x}).toReal) := by
    have h := Measure.setLIntegral_rnDeriv hac ({x} : Set K)
    rw [lintegral_singleton] at h
    have heq := (ENNReal.eq_div_iff (hpos x hx).ne' (measure_ne_top v _)).2
      ((mul_comm _ _).trans h)
    change m.rnDeriv v x = m {x} / v {x} at heq
    rw [llr, heq, ENNReal.toReal_div]
  have hint' : (∫ x, llr m v x ∂m) = ∑ x ∈ S, (m {x}).toReal * llr m v x := by
    calc
      (∫ x, llr m v x ∂m) = (∫ x, llr m v x ∂(Measure.sum (fun x : S =>
        m {(x : K)} • Measure.dirac (x : K)))) := by
        exact congrArg (fun μ' => ∫ x, llr m v x ∂μ') hm
      _ = _ := by
        rw [integral_sum_dirac (fun _ => measure_ne_top _ _), tsum_fintype]
        simpa only [smul_eq_mul, Finset.attach_eq_univ] using
          (Finset.sum_attach S (fun x => (m {x}).toReal * llr m v x))
  rw [klDiv_of_ac_of_integrable hac hint, hint']
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
  congr 1
  exact Finset.sum_congr rfl (fun x hx => by rw [hllr x hx])

end OMA.X_mo_332926

open OMA.X_mo_332926 in
theorem OMA.solution : type_of% @OMA.S_mo_332926.main := by
  classical
  intro K _ _ _ _ _ μ ν S hS hpos νs hνs
  have hmass (x : K) (hx : x ∈ S) :
      Tendsto (fun n => ((νs n : Measure K) {x}).toReal) atTop
        (𝓝 (((ν : Measure K) {x}).toReal)) := by
    have h := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hνs
      ⟨isClosed_singleton, (hpos x hx).1⟩
    exact (NNReal.continuous_coe.tendsto _).comp h
  have hpos' (x : K) (hx : x ∈ S) : 0 < ((ν : Measure K) {x}).toReal :=
    ENNReal.toReal_pos (fun h => (hpos x hx).2.ne' ((ν.null_iff_toMeasure_null _).mpr h))
      (measure_ne_top _ _)
  have he : ∀ᶠ n in atTop, ∀ x ∈ S, 0 < (νs n : Measure K) {x} := by
    refine S.eventually_all.mpr fun x hx => ?_
    filter_upwards [(hmass x hx).eventually (lt_mem_nhds (hpos' x hx))] with n hn
    exact ENNReal.toReal_pos_iff.mp hn |>.1
  rw [atomic_formula μ ν S hS (fun x hx =>
    ENNReal.toReal_pos_iff.mp (hpos' x hx) |>.1)]
  apply Tendsto.congr' (f₁ := fun n => ENNReal.ofReal
    (∑ x ∈ S, ((μ : Measure K) {x}).toReal *
      Real.log (((μ : Measure K) {x}).toReal / ((νs n : Measure K) {x}).toReal)))
  · filter_upwards [he] with n hn
    exact (atomic_formula μ (νs n) S hS hn).symm
  · apply (ENNReal.continuous_ofReal.tendsto _).comp
    refine tendsto_finsetSum S fun x hx => ?_
    by_cases hz : ((μ : Measure K) {x}).toReal = 0
    · simp [hz]
    · have hd := tendsto_const_nhds.div (hmass x hx) (hpos' x hx).ne'
        (f := fun _ : ℕ => ((μ : Measure K) {x}).toReal)
      exact ((Real.continuousAt_log (div_ne_zero hz (hpos' x hx).ne')).tendsto.comp hd).const_mul _
