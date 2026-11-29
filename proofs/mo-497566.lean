import OMAStatements.S_mo_497566

open MeasureTheory ProbabilityTheory Metric Filter Set
open scoped NNReal ENNReal Topology
open OMA.S_mo_497566

theorem OMA.solution : type_of% @OMA.S_mo_497566.main := by
  classical
  intro Ω _ P _ μ hμ hmean hsecond
  obtain ⟨C, hC⟩ := hsecond
  let γ := gaussianReal 0 1
  have hm : Measurable (fun w => μ w univ) := (Measure.measurable_coe MeasurableSet.univ).comp hμ
  have hmass : (∫⁻ w, μ w univ ∂P) = 1 := by simpa using hmean univ MeasurableSet.univ
  have hae : ∀ᵐ w ∂P, μ w univ < ∞ :=
    ae_lt_top hm (by rw [hmass]; simp)
  let ν (w : Ω) : Measure ℝ := if μ w univ < ∞ then μ w else 0
  have hν : Measurable ν := hμ.ite (measurableSet_lt hm measurable_const) measurable_const
  have hνμ : ν =ᵐ[P] μ := hae.mono fun w hw => if_pos hw
  haveI (w : Ω) : IsFiniteMeasure (ν w) := ⟨by
    dsimp [ν]; split_ifs with h
    · exact h
    · simp⟩
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n => by change 0 < 1 / ((n : ℝ) + 1); positivity⟩
  let F (n : ℕ) (p : Ω × ℝ) := intervalRatio (ν p.1) p.2 (r n)
  have hF (n : ℕ) : Measurable (F n) := by
    let k : Kernel (Ω × ℝ) ℝ := ⟨fun p => ν p.1, hν.comp measurable_fst⟩
    let s := {p : (Ω × ℝ) × ℝ | dist p.2 p.1.2 ≤ r n}
    have hs : MeasurableSet s := measurableSet_le (by fun_prop) measurable_const
    have hleft := Kernel.measurable_kernel_prodMk_left_of_finite (κ := k) hs
      (fun p => (inferInstance : IsFiniteMeasure (ν p.1)))
    have hvol : ∀ x : ℝ, volume (closedBall x (r n)) = ENNReal.ofReal (2 * r n) :=
      fun x => Real.volume_closedBall x (r n)
    have hset (p : Ω × ℝ) : Prod.mk p ⁻¹' s = closedBall p.2 (r n) := by
      ext t
      exact Metric.mem_closedBall.symm
    simp only [hset] at hleft
    change Measurable (fun p : Ω × ℝ => ν p.1 (closedBall p.2 (r n))) at hleft
    simp only [F, intervalRatio, hvol]
    exact hleft.div (measurable_const (a := ENNReal.ofReal (2 * r n)))
  let D (p : Ω × ℝ) := liminf (fun n => F n p) atTop
  have hD : Measurable D := by
    dsimp [D]
    simp only [liminf_eq_iSup_iInf_of_nat]
    exact .iSup fun _ => .iInf fun _ => .iInf fun _ => hF _
  have hsup : Measurable (fun p => limsup (fun n => F n p) atTop) := by
    simp only [limsup_eq_iInf_iSup_of_nat]
    exact .iInf fun _ => .iSup fun _ => .iSup fun _ => hF _
  have hdiff (w : Ω) : ∀ᵐ x ∂volume,
      Tendsto (fun n => F n (w,x)) atTop (𝓝 ((ν w).rnDeriv volume x)) :=
    (Besicovitch.ae_tendsto_rnDeriv (ν w) volume).mono fun _ h => h.comp hr
  have hcross : ∀ᵐ x ∂volume, ∀ᵐ w ∂P,
      limsup (fun n => F n (w,x)) atTop = D (w,x) := by
    apply (Measure.ae_ae_comm (μ := P) (ν := volume)
      (p := fun w x => limsup (fun n => F n (w,x)) atTop = D (w,x))
      (measurableSet_eq_fun hsup hD)).mp
    exact .of_forall fun w => (hdiff w).mono fun x hx => hx.limsup_eq.trans hx.liminf_eq.symm
  have hlim : ∀ᵐ x ∂volume, ∀ᵐ w ∂P, Tendsto (fun n => F n (w,x)) atTop (𝓝 (D (w,x))) :=
    hcross.mono fun x hx => hx.mono fun w hw =>
      tendsto_of_le_liminf_of_limsup_le le_rfl hw.le
  have hdiagonal : ∀ᶠ n in atTop, ∀ x : ℝ,
      (∫⁻ w, F n (w,x) * F n (w,x) ∂P) ≤ C := by
    filter_upwards [hr.eventually hC] with n hn
    intro x
    exact (lintegral_congr_ae (hνμ.mono fun w hw => by simp [F, hw])).le.trans (hn x x)
  have hfirst (n : ℕ) (x : ℝ) :
      (∫⁻ w, F n (w,x) ∂P) = intervalRatio γ x (r n) := by
    simp only [F, intervalRatio, div_eq_mul_inv]
    let s := closedBall x (r n)
    have hmν : Measurable (fun w => ν w s) :=
      (Measure.measurable_coe (s := s) isClosed_closedBall.measurableSet).comp hν
    rw [lintegral_mul_const _ hmν]
    apply congrArg (fun a => a * (volume s)⁻¹)
    exact (lintegral_congr_ae (hνμ.mono fun w hw => congrArg (fun a : Measure ℝ => a s) hw)).trans
      (hmean s isClosed_closedBall.measurableSet)
  have hbound : ∀ᵐ x ∂volume, γ.rnDeriv volume x ≤ ∫⁻ w, D (w,x) ∂P := by
    filter_upwards [hlim, Besicovitch.ae_tendsto_rnDeriv γ volume] with x hx hγ
    have hmeanlim : Tendsto (fun n => ∫⁻ w, F n (w,x) ∂P) atTop (𝓝 (γ.rnDeriv volume x)) := by
      simp only [hfirst]
      exact hγ.comp hr
    have hk (k : ℕ) : γ.rnDeriv volume x ≤ (∫⁻ w, D (w,x) ∂P) + C * ((k : ℝ≥0∞) + 1)⁻¹ := by
      let b : ℝ≥0∞ := (k : ℝ≥0∞) + 1
      have hb : b ≠ 0 := by simp [b]
      have hb' : b ≠ ∞ := by simp [b]
      have hmF (n : ℕ) : Measurable (fun w => F n (w,x)) :=
        (hF n).comp (measurable_id.prodMk measurable_const)
      have htr := tendsto_lintegral_of_dominated_convergence (μ := P) (fun _ => b)
        (fun n => (hmF n).min measurable_const)
        (fun n => Filter.Eventually.of_forall fun w => min_le_right (F n (w,x)) b)
        (by simp [hb']) (hx.mono fun w hw => hw.min (tendsto_const_nhds (x := b)))
      apply le_trans (le_of_tendsto_of_tendsto hmeanlim (htr.add_const ((C : ℝ≥0∞) * b⁻¹)) ?_)
      · exact add_le_add (lintegral_mono fun w => min_le_left _ _) le_rfl
      filter_upwards [hdiagonal] with n hn
      have hpt (a : ℝ≥0∞) : a ≤ min a b + a * a * b⁻¹ := by
        rcases le_total a b with h | h
        · simp [min_eq_left h]
        · calc
            a = a * b * b⁻¹ := by rw [mul_assoc, ENNReal.mul_inv_cancel hb hb', mul_one]
            _ ≤ a * a * b⁻¹ := by gcongr
            _ ≤ _ := le_add_self
      calc
        _ ≤ ∫⁻ w, min (F n (w,x)) b + F n (w,x) * F n (w,x) * b⁻¹ ∂P :=
          lintegral_mono fun w => hpt _
        _ = (∫⁻ w, min (F n (w,x)) b ∂P) + (∫⁻ w, F n (w,x) * F n (w,x) ∂P) * b⁻¹ := by
          rw [lintegral_add_left ((hmF n).min measurable_const),
            lintegral_mul_const (f := fun w => F n (w,x) * F n (w,x)) _ ((hmF n).mul (hmF n))]
        _ ≤ _ := by gcongr; exact hn x
    have hinv : Tendsto (fun k : ℕ => ((k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [ENNReal.inv_top] using (tendsto_inv_iff.mpr
        (show Tendsto (fun k : ℕ => (k : ℝ≥0∞) + 1) atTop (𝓝 ∞) from
          tendsto_nhds_top_mono' ENNReal.tendsto_nat_nhds_top (fun _ => le_self_add)))
    have hdec : Tendsto (fun k : ℕ => (∫⁻ w, D (w,x) ∂P) + (C : ℝ≥0∞) * ((k : ℝ≥0∞) + 1)⁻¹)
          atTop (𝓝 (∫⁻ w, D (w,x) ∂P)) := by
      simpa using (tendsto_const_nhds (x := ∫⁻ w, D (w,x) ∂P)).add (ENNReal.Tendsto.const_mul hinv
        (Or.inr (ENNReal.coe_ne_top : (C : ℝ≥0∞) ≠ ∞)))
    exact ge_of_tendsto' hdec hk
  let mass (w : Ω) := ∫⁻ x, D (w,x)
  have hmval (w : Ω) : mass w = (volume.withDensity ((ν w).rnDeriv volume)) univ := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact lintegral_congr_ae ((hdiff w).mono fun _ h => h.liminf_eq)
  have hle (w : Ω) : mass w ≤ ν w univ := by
    rw [hmval]; exact Measure.withDensity_rnDeriv_le _ _ _
  have htot : (∫⁻ w, ν w univ ∂P) = 1 :=
    (lintegral_congr_ae (hνμ.mono fun w hw => congrArg (fun m : Measure ℝ => m univ) hw)).trans hmass
  have hγac : γ ≪ volume := gaussianReal_absolutelyContinuous 0 one_ne_zero
  have hγmass : ∫⁻ x, γ.rnDeriv volume x = 1 := by
    have he := congrArg (fun m : Measure ℝ => m univ) (Measure.withDensity_rnDeriv_eq γ volume hγac)
    simpa [withDensity_apply] using he
  have hl : (∫⁻ w, ν w univ ∂P) ≤ ∫⁻ w, mass w ∂P := by
    rw [htot, ← hγmass]
    exact (lintegral_mono_ae hbound).trans_eq (lintegral_lintegral_swap hD.aemeasurable).symm
  have heq := ae_eq_of_ae_le_of_lintegral_le (.of_forall hle)
    (ne_top_of_le_ne_top (by rw [htot]; simp) (lintegral_mono hle))
    (((Measure.measurable_coe MeasurableSet.univ).comp hν).aemeasurable) hl
  filter_upwards [heq, hνμ] with w hw hwμ
  refine ⟨(ν w).rnDeriv volume, Measure.measurable_rnDeriv _ _, ?_⟩
  exact (Measure.eq_of_le_of_measure_univ_eq (Measure.withDensity_rnDeriv_le _ _)
    ((hmval w).symm.trans hw)).trans hwμ
