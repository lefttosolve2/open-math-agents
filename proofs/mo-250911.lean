import OMAStatements.S_mo_250911

open MeasureTheory OMA.S_mo_250911
open scoped ENNReal
theorem OMA.solution : type_of% @OMA.S_mo_250911.main := by
  intro d N f φ hf hφ hs _
  let μ := configMeasure d N
  let F (i : Fin (N+1)) (w : Config d N) := f w * φ (w i)
  have meas (i) : Measurable (F i) := hf.mul (hφ.comp (measurable_pi_apply i))
  have equal (i : Fin (N+1)) : ∫⁻ w,F i w ∂μ = ∫⁻ w,F 0 w ∂μ := by
    let σ := Equiv.swap (0:Fin (N+1)) i
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin (N+1) => Phase d) σ
    have mp : MeasurePreserving e μ μ := measurePreserving_piCongrLeft (fun _ => volume) σ
    have he (w : Config d N) : e.symm w = w ∘ σ := by
      funext j
      exact Equiv.piCongrLeft_symm_apply _ _ _ j
    have point (w : Config d N) : F i w = F 0 (e.symm w) := by simp [F,he,hs,σ]
    simp_rw [point]
    exact (mp.symm e).lintegral_comp (meas 0)
  let C := ((N+1:ℕ):ℝ≥0∞)
  have cne : C≠0 := by simp [C]
  have ctop : C≠⊤ := ENNReal.natCast_ne_top _
  have avg : (∫⁻ w,empirical φ w ∂μ.withDensity f)=∫⁻ w,F 0 w ∂μ := by
    rw [lintegral_withDensity_eq_lintegral_mul μ hf (by unfold empirical; fun_prop)]
    have h (w : Config d N) : f w * empirical φ w=C⁻¹ * ∑ i,F i w := by
      simp only [Pi.mul_apply,empirical,F,C,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ac_rfl
    change (∫⁻ w,f w * empirical φ w ∂μ)=_
    simp_rw [h]
    rw [lintegral_const_mul _ (by fun_prop),lintegral_finsetSum _ (fun i _ => meas i)]
    simp_rw [equal]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
    rw [show (↑(N+1:ℕ):ℝ≥0∞)=C from rfl,ENNReal.inv_mul_cancel cne ctop,one_mul]
  rw [avg]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N+1) => Phase d) 0
  let ν := Measure.pi (fun _ : Fin N => (volume : Measure (Phase d)))
  have mp : MeasurePreserving e μ (volume.prod ν) := measurePreserving_piFinSuccAbove _ 0
  rw [← (mp.symm e).lintegral_comp (meas 0)]
  have he (z : Phase d × (Fin N → Phase d)) : e.symm z=Fin.cons z.1 z.2 := by
    exact Fin.insertNth_zero' _ _
  rw [lintegral_prod (fun z => F 0 (e.symm z)) (show AEMeasurable (fun z => F 0 (e.symm z)) _ from ((meas 0).comp e.symm.measurable).aemeasurable)]
  apply lintegral_congr
  intro z
  have meas' : Measurable (fun rest : Fin N → Phase d => f (Fin.cons z rest)) := by
    have hh : (fun rest : Fin N → Phase d => Fin.cons z rest) = e.symm ∘ (fun rest => (z,rest)) := funext fun rest => (he (z,rest)).symm
    apply hf.comp
    exact (congrArg (fun g : (Fin N → Phase d) → Config d N => Measurable g) hh).mpr (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
  simp only [F,he,Fin.cons_zero]
  rw [lintegral_mul_const _ meas',mul_comm]
  rfl
