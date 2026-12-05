import OMAStatements.S_arxiv_2412_16883

open MeasureTheory Filter Set OMA.S_arxiv_2412_16883
open scoped Topology ENNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_16883.main := by
  intro X _ μ _ d y G Gε hG hGε herr
  let E := EuclideanSpace ℝ (Fin d)
  let L (z : E) := Real.exp (-(‖y-z‖^2)/2)
  have hLc : Continuous L := by dsimp [L]; fun_prop
  have hL0 (z : E) : 0 < L z := Real.exp_pos _
  have hL1 (z : E) : L z ≤ 1 := Real.exp_le_one_iff.mpr (by
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
  have hLmeas (H : X → E) (h : Measurable H) : Measurable (likelihood y H) := hLc.measurable.comp h
  have hE (H : X → E) (h : Measurable H) : 0 < evidence μ y H := by
    apply integral_exp_pos
    apply Integrable.of_bound (hLmeas H h).aestronglyMeasurable 1
    exact Eventually.of_forall fun x => by
      change ‖L (H x)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (hL0 (H x)).le]
      exact hL1 (H x)
  have htop : Tendsto ENNReal.ofReal (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (ENNReal.continuous_ofReal.continuousAt (x := (0:ℝ))).mono_left nhdsWithin_le_nhds
  have hnorm : Tendsto (fun ε => eLpNorm (Gε ε-G) 2 μ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
      (Eventually.of_forall fun _ => bot_le)
    exact Filter.Eventually.mono (show ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioi 0 from self_mem_nhdsWithin)
      fun ε hε => herr ε hε
  have hmeasure : TendstoInMeasure μ Gε (𝓝[>] (0:ℝ)) G :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0)
      (fun ε => (hGε ε).aestronglyMeasurable) hG.aestronglyMeasurable hnorm
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms,_,hms⟩ := (hmeasure.comp hns).exists_seq_tendsto_ae
  refine ⟨ms,?_⟩
  let H (n : ℕ) := Gε (ns (ms n))
  let z := evidence μ y G
  let zn (n : ℕ) := evidence μ y (H n)
  have hz : 0 < z := hE G hG
  have hzn (n : ℕ) : 0 < zn n := hE _ (hGε _)
  have hL : ∀ᵐ x ∂μ, Tendsto (fun n => likelihood y (H n) x) atTop (𝓝 (likelihood y G x)) := by
    filter_upwards [hms] with x hx
    exact (hLc.continuousAt (x := G x)).tendsto.comp hx
  have hZ : Tendsto zn atTop (𝓝 z) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hLmeas _ (hGε _)).aestronglyMeasurable) (integrable_const _) _ hL
    intro n
    exact Eventually.of_forall fun x => by
      change ‖L (H n x)‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (hL0 _).le]
      exact hL1 _
  let F (n : ℕ) (x : X) := (Real.sqrt (likelihood y G x/z)-Real.sqrt (likelihood y (H n) x/zn n))^2
  have hF_lim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 0) := by
    filter_upwards [hL] with x hx
    have hh := (hx.div hZ hz.ne').sqrt
    have hc : Tendsto (fun _ : ℕ => Real.sqrt (likelihood y G x/z)) atTop
        (𝓝 (Real.sqrt (likelihood y G x/z))) := tendsto_const_nhds
    simpa [F] using (hc.sub hh).pow 2
  let B := (Real.sqrt (1/z)+Real.sqrt (1/(z/2)))^2
  have hI : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 0) := by
    have hf : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 ((fun _ : X => (0:ℝ)) x)) := hF_lim
    simpa using tendsto_integral_filter_of_dominated_convergence (fun _ : X => B)
      (Eventually.of_forall fun n => by
        have hmeas₁ : Measurable (fun x => Real.sqrt (likelihood y G x/z)) :=
          Real.continuous_sqrt.measurable.comp ((hLmeas G hG).div_const z)
        have hmeas₂ : Measurable (fun x => Real.sqrt (likelihood y (H n) x/zn n)) :=
          Real.continuous_sqrt.measurable.comp ((hLmeas _ (hGε _)).div_const (zn n))
        exact ((hmeas₁.sub hmeas₂).pow_const 2).aestronglyMeasurable)
      (by
        filter_upwards [hZ.eventually (lt_mem_nhds (show z/2 < z by linarith))] with n hn
        apply Eventually.of_forall
        intro x
        let a := Real.sqrt (L (G x)/z)
        let b := Real.sqrt (L (H n x)/zn n)
        have ha : a ≤ Real.sqrt (1/z) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hL1 _) hz.le)
        have hb : b ≤ Real.sqrt (1/(z/2)) := by
          apply Real.sqrt_le_sqrt
          exact (div_le_div_of_nonneg_right (hL1 _) (hzn n).le).trans
            (div_le_div_of_nonneg_left zero_le_one (by positivity) hn.le)
        have hdiff : |a-b| ≤ a+b := by
          simpa [abs_of_nonneg (show 0 ≤ a from Real.sqrt_nonneg _),
            abs_of_nonneg (show 0 ≤ b from Real.sqrt_nonneg _)] using abs_sub_le a 0 b
        change ‖(a-b)^2‖ ≤ B
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        dsimp [B]
        rw [← sq_abs (a-b)]
        exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hdiff.trans (add_le_add ha hb)))
      (integrable_const _) hf
  simpa [hellinger,F,H,z,zn] using (hI.div_const 2).sqrt
