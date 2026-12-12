import OMAStatements.S_mo_470836

open OMA.S_mo_470836 MeasureTheory MeasureTheory.Measure Set Filter

theorem ec (u : Time) : Continuous (evalAt u) :=
  (continuous_eval_const u).comp continuous_subtype_val

theorem hl (t : ℝ) : pathHistory t ≤ (inferInstance : MeasurableSpace Path) := by
  apply iSup_le
  intro u
  apply iSup_le
  intro _
  exact (ec u).measurable.comap_le

theorem mm {t : ℝ} (ht : 1 ≤ t) :
    @Measurable Path ℝ (pathHistory t) (inferInstance : MeasurableSpace ℝ) (evalAt middle) :=
  Measurable.of_comap_le (le_iSup_of_le middle (le_iSup_of_le ht le_rfl))

theorem tm {t : ℝ} (ht : 1 ≤ t) :
    @Measurable Path ℝ (pathHistory t) (inferInstance : MeasurableSpace ℝ) terminal := by
  have hh := (mm ht) (measurableSet_Ioi (a := (0 : ℝ)))
  exact measurable_const.ite hh measurable_const

theorem da (t : ℝ) : StronglyMeasurable[pathHistory t] (drift t) := by
  unfold drift
  by_cases ht : 1 < t
  · simp only [ht, if_true]
    exact (tm ht.le).stronglyMeasurable
  · simp only [ht, if_false]
    exact stronglyMeasurable_const

theorem ti (w : Path) : (∫ t in (0 : ℝ)..2, drift t w) = terminal w := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  change (∫ t in Ioc (0 : ℝ) 2, (Ioi (1 : ℝ)).indicator (fun _ => terminal w) t) = terminal w
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have h : Ioi (1 : ℝ) ∩ Ioc 0 2 = Ioc 1 2 := by
    ext x
    change (1 < x ∧ 0 < x ∧ x ≤ 2) ↔ (1 < x ∧ x ≤ 2)
    constructor
    · exact fun hz => ⟨hz.1,hz.2.2⟩
    · exact fun hz => ⟨hz.1,(by norm_num : (0 : ℝ) < 1).trans hz.1,hz.2⟩
  rw [h, integral_const, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc]
  norm_num

def tp : C(Time, ℝ) := ⟨Subtype.val,continuous_subtype_val⟩

def st (r : ℝ) : Path :=
  ⟨r • tp, by change r * (0 : ℝ) = 0; simp⟩

theorem sc : Continuous st :=
  (continuous_id.smul continuous_const).subtype_mk _

theorem se (r : ℝ) : evalAt middle (st r) = r := by
  change r * (1 : ℝ) = r
  ring

theorem nc (μ : Measure Path) [IsOpenPosMeasure μ]
    (φ : Path → ℝ) (hφ : Continuous φ) : ¬ φ =ᵐ[μ] terminal := by
  intro hae
  have hbranch (U : Set Path) (hU : IsOpen U) (c : ℝ)
      (hc : ∀ w ∈ U, terminal w = c) : ∀ w ∈ U, φ w = c := by
    intro w hw
    by_contra hn
    let V := U ∩ (φ ⁻¹' ({c} : Set ℝ))ᶜ
    have hV : IsOpen V := hU.inter ((isClosed_singleton.preimage hφ).isOpen_compl)
    have hAE : ∀ᵐ q ∂μ, q ∉ V := by
      filter_upwards [hae] with q hq hqV
      exact hqV.2 (by simpa only [mem_preimage, mem_singleton_iff] using hq.trans (hc q hqV.1))
    have hnull : μ V = 0 := by simpa only [not_not, ofPred_mem_eq] using ae_iff.mp hAE
    exact (hV.measure_ne_zero μ ⟨w,hw,hn⟩) hnull
  have hpos : ∀ r : ℝ, 0 < r → φ (st r) = 1 := by
    intro r hr
    apply hbranch ((evalAt middle) ⁻¹' Ioi 0)
      (isOpen_Ioi.preimage (ec middle))
    · intro w hw
      exact if_pos hw
    · simpa only [mem_preimage, mem_Ioi, se] using hr
  have hneg : ∀ r : ℝ, r < 0 → φ (st r) = 0 := by
    intro r hr
    apply hbranch ((evalAt middle) ⁻¹' Iio 0)
      (isOpen_Iio.preimage (ec middle))
    · intro w hw
      exact if_neg (not_lt_of_ge (le_of_lt hw))
    · simpa only [mem_preimage, mem_Iio, se] using hr
  have hC := hφ.comp sc
  have h₁ : IsClosed ((φ ∘ st) ⁻¹' ({1} : Set ℝ)) := isClosed_singleton.preimage hC
  have h₀ : IsClosed ((φ ∘ st) ⁻¹' ({0} : Set ℝ)) := isClosed_singleton.preimage hC
  have hp : (0 : ℝ) ∈ (φ ∘ st) ⁻¹' ({1} : Set ℝ) :=
    closure_minimal (s := Ioi (0 : ℝ)) (fun r hr => hpos r hr) h₁
      (by simpa only [closure_Ioi, mem_Ici] using (le_rfl : (0 : ℝ) ≤ 0))
  have hn : (0 : ℝ) ∈ (φ ∘ st) ⁻¹' ({0} : Set ℝ) :=
    closure_minimal (s := Iio (0 : ℝ)) (fun r hr => hneg r hr) h₀
      (by simpa only [closure_Iio, mem_Iic] using (le_rfl : (0 : ℝ) ≤ 0))
  exact one_ne_zero ((mem_singleton_iff.mp hp).symm.trans (mem_singleton_iff.mp hn))

theorem OMA.solution : type_of% @OMA.S_mo_470836.main := by
  refine ⟨da,ti,?_⟩
  intro μ _ _
  have hm := hl 2
  have hmeas : StronglyMeasurable[pathHistory 2] terminal :=
    (tm (by norm_num)).stronglyMeasurable
  have hi : Integrable terminal μ := by
    exact (integrable_const (1 : ℝ)).indicator
      ((ec middle).measurable measurableSet_Ioi)
  have he : μ[terminal | pathHistory 2] = terminal :=
    condExp_of_stronglyMeasurable hm hmeas hi
  refine ⟨he, ?_⟩
  rw [he]
  exact nc μ
