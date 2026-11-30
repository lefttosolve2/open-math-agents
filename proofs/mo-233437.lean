import OMAStatements.S_mo_233437

open MeasureTheory Set Filter OMA.S_mo_233437

private theorem tailIntegral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U V : Ω → ℝ} {L k : ℝ}
    (hL : 0 ≤ L) (hU : Measurable U) (hV : Measurable V)
    (hUB : ∀ᵐ ω ∂μ, U ω ∈ Icc 0 L) (hVB : ∀ᵐ ω ∂μ, V ω ∈ Icc 0 L)
    (hT : ∀ t ∈ Ioc 0 L, |μ.real {ω | t ≤ V ω} - μ.real {ω | t ≤ U ω}| ≤ k) :
    |(∫ ω, V ω ∂μ) - (∫ ω, U ω ∂μ)| ≤ k * L := by
  have hB {W : Ω → ℝ} (hW : Measurable W) (h : ∀ᵐ ω ∂μ, W ω ∈ Icc 0 L) :
      Integrable W μ := Integrable.of_bound hW.aestronglyMeasurable L (h.mono fun ω hω => by
        rw [Real.norm_of_nonneg hω.1]
        exact hω.2)
  have hI {W : Ω → ℝ} : IntegrableOn (fun t : ℝ => μ.real {ω | t ≤ W ω}) (Ioc 0 L) := by
    have hmono : Antitone (fun t : ℝ => μ.real {ω | t ≤ W ω}) :=
      fun _ _ h => measureReal_mono fun _ hw => h.trans hw
    refine Integrable.of_bound hmono.measurable.aestronglyMeasurable 1 (.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  rw [(hB hU hUB).integral_eq_integral_Ioc_meas_le (hUB.mono fun _ h => h.1)
        (hUB.mono fun _ h => h.2),
      (hB hV hVB).integral_eq_integral_Ioc_meas_le (hVB.mono fun _ h => h.1)
        (hVB.mono fun _ h => h.2),
      ← integral_sub hI hI]
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ _ in Ioc 0 L, k := by
      exact setIntegral_mono_on (hI.sub hI).abs (integrableOn_const (by simp [Real.volume_Ioc])) measurableSet_Ioc hT
    _ = k * L := by
      simp [setIntegral_const, measureReal_def, Real.volume_Ioc, hL, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_233437.main := by
  intro Ω _ μ _ X Y M k hM hk _ hX hY hB hcond
  let L := logTransform M
  let U := logTransform ∘ X
  let V := logTransform ∘ Y
  have hlog {z : ℝ} (hz : z ∈ Ioc 0 M) : logTransform z ∈ Icc 0 L := by
    exact ⟨Real.log_nonneg (by linarith [hz.1]),
      Real.log_le_log (by linarith [hz.1]) (by linarith [hz.2])⟩
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hUb : ∀ᵐ ω ∂μ, U ω ∈ Icc 0 L := hB.mono fun _ h => hlog h.1
  have hVb : ∀ᵐ ω ∂μ, V ω ∈ Icc 0 L := hB.mono fun _ h => hlog h.2
  have hmLog : Measurable logTransform := Real.measurable_log.comp (measurable_const.add measurable_id)
  have uM : Measurable U := hmLog.comp hX
  have vM : Measurable V := hmLog.comp hY
  have hTail (b : ℝ) (hb : b ∈ Ioc 0 M) :
      |μ.real {ω | b ≤ Y ω} - μ.real {ω | b ≤ X ω}| ≤ k := by
    have h1 : μ.real {ω | b ≤ Y ω} ≤ μ.real {ω | b ≤ X ω} +
        μ.real {ω | X ω < b ∧ b ≤ Y ω} := by
      apply (measureReal_mono (μ := μ) (s₂ := {ω | b ≤ X ω} ∪ {ω | X ω < b ∧ b ≤ Y ω}) ?_).trans
        (measureReal_union_le _ _)
      intro ω hω
      exact (le_or_gt b (X ω)).imp id (fun h => ⟨h, hω⟩)
    have h2 : μ.real {ω | b ≤ X ω} ≤ μ.real {ω | b ≤ Y ω} +
        μ.real {ω | Y ω < b ∧ b ≤ X ω} := by
      apply (measureReal_mono (μ := μ) (s₂ := {ω | b ≤ Y ω} ∪ {ω | Y ω < b ∧ b ≤ X ω}) ?_).trans
        (measureReal_union_le _ _)
      intro ω hω
      exact (le_or_gt b (Y ω)).imp id (fun h => ⟨h, hω⟩)
    have h1' := (hcond b hb).1.trans
      (mul_le_of_le_one_right hk.le measureReal_le_one)
    have h2' := (hcond b hb).2.trans
      (mul_le_of_le_one_right hk.le measureReal_le_one)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hLogTail (t : ℝ) (ht : t ∈ Ioc 0 L) :
      |μ.real {ω | t ≤ V ω} - μ.real {ω | t ≤ U ω}| ≤ k := by
    let b := Real.exp t - 1
    have hb : b ∈ Ioc 0 M := by
      refine ⟨sub_pos.mpr (Real.one_lt_exp_iff.mpr ht.1), ?_⟩
      have h := (Real.le_log_iff_exp_le (by linarith : 0 < 1 + M)).mp ht.2
      linarith
    have hiff {z : ℝ} (hz : 0 < z) : t ≤ logTransform z ↔ b ≤ z := by
      rw [logTransform, Real.le_log_iff_exp_le (by linarith)]
      dsimp [b]
      constructor <;> intro h <;> linarith
    have hUeq : μ.real {ω | t ≤ U ω} = μ.real {ω | b ≤ X ω} :=
      measureReal_congr (hB.mono fun _ h => propext (hiff h.1.1))
    have hVeq : μ.real {ω | t ≤ V ω} = μ.real {ω | b ≤ Y ω} :=
      measureReal_congr (hB.mono fun _ h => propext (hiff h.2.1))
    rw [hUeq, hVeq]
    exact hTail b hb
  have hmean := tailIntegral hL uM vM hUb hVb hLogTail
  have hsqb {W : Ω → ℝ} (hW : ∀ᵐ ω ∂μ, W ω ∈ Icc 0 L) :
      ∀ᵐ ω ∂μ, (W ω)^2 ∈ Icc 0 (L^2) := hW.mono fun _ h =>
    ⟨sq_nonneg _, by gcongr; exacts [h.1, h.2]⟩
  have hsq := tailIntegral (sq_nonneg L) (uM.pow_const 2) (vM.pow_const 2)
    (hsqb hUb) (hsqb hVb) (by
      intro t ht
      have hs : Real.sqrt t ∈ Ioc 0 L :=
        ⟨Real.sqrt_pos.mpr ht.1, Real.sqrt_le_iff.mpr ⟨hL, ht.2⟩⟩
      have hEq {W : Ω → ℝ} (hW : ∀ᵐ ω ∂μ, W ω ∈ Icc 0 L) :
          μ.real {ω | t ≤ (W ω)^2} = μ.real {ω | Real.sqrt t ≤ W ω} :=
        measureReal_congr (hW.mono fun _ h => propext
          (Real.sqrt_le_iff.trans (and_iff_right h.1)).symm)
      rw [hEq hUb, hEq hVb]
      exact hLogTail _ hs)
  have hmean_bounds {W : Ω → ℝ} (hW : Measurable W) (hWb : ∀ᵐ ω ∂μ, W ω ∈ Icc 0 L) :
      (∫ ω, W ω ∂μ) ∈ Icc 0 L := by
    have hwi := Integrable.of_bound hW.aestronglyMeasurable L (hWb.mono fun _ h => by
      rw [Real.norm_of_nonneg h.1]
      exact h.2)
    exact ⟨integral_nonneg_of_ae (hWb.mono fun _ h => h.1), by
      simpa using integral_mono_ae hwi (integrable_const L) (hWb.mono fun _ h => h.2)⟩
  have hUs := hmean_bounds uM hUb
  have hVs := hmean_bounds vM hVb
  have hmeansq : |(∫ ω, V ω ∂μ)^2 - (∫ ω, U ω ∂μ)^2| ≤ (k * L) * (2 * L) := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hVs.1 hUs.1)]
    exact mul_le_mul (by linarith [hVs.2, hUs.2]) hmean (abs_nonneg _) (by positivity) |>.trans_eq (mul_comm _ _)
  refine ⟨hmean, ?_⟩
  unfold variance
  change |((∫ ω, (V ω)^2 ∂μ) - (∫ ω, V ω ∂μ)^2) -
    ((∫ ω, (U ω)^2 ∂μ) - (∫ ω, U ω ∂μ)^2)| ≤ 3 * k * L^2
  rw [show ∀ a b c d : ℝ, a - b - (c - d) = (a - c) - (b - d) by intros; ring]
  apply (abs_sub _ _).trans
  calc
    _ ≤ k * L^2 + (k * L) * (2 * L) := add_le_add hsq hmeansq
    _ = 3 * k * L^2 := by ring
