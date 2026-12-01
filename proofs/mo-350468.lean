import OMAStatements.S_mo_350468

open MeasureTheory Set Filter Topology OMA.S_mo_350468

private def interval (x r : ℝ) : Set ℝ := Icc (x - r) (x + r)

private theorem interval_mono (x : ℝ) : Monotone (interval x) := by
  intro r s hrs
  exact Icc_subset_Icc (by linarith) (by linarith)

private theorem interval_measure_finite {S : Set ℝ} {x r : ℝ} (hS : S ⊆ interval x r) :
    volume S ≠ ⊤ :=
  ne_of_lt ((measure_mono hS).trans_lt (by simp [interval, Real.volume_Icc]))

private noncomputable def badRatio (x : ℝ) (A : Set ℝ) (r : ℝ) : ℝ :=
  (volume (interval x r \ A)).toReal / (2 * r)

private theorem badRatio_eq {x r : ℝ} {A : Set ℝ} (hA : NullMeasurableSet A volume)
    (hr : 0 < r) :
    badRatio x A r = 1 - (volume (A ∩ interval x r)).toReal / (2 * r) := by
  have h := measure_inter_add_sdiff₀ (interval x r) hA
  rw [inter_comm (interval x r) A] at h
  have hsum := congrArg ENNReal.toReal h
  have hleft : volume (A ∩ interval x r) ≠ ⊤ := interval_measure_finite inter_subset_right
  have hright : volume (interval x r \ A) ≠ ⊤ := interval_measure_finite sdiff_subset
  rw [ENNReal.toReal_add hleft hright] at hsum
  have hlen : (volume (interval x r)).toReal = 2 * r := by
    unfold interval
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  unfold badRatio
  rw [eq_sub_iff_add_eq, ← add_div, add_comm, hsum, hlen, div_self (by positivity)]

private theorem density_iff_badRatio {x : ℝ} {A : Set ℝ} (hA : NullMeasurableSet A volume) :
    IsDensityPoint A x ↔ Tendsto (badRatio x A) (𝓝[>] 0) (𝓝 0) := by
  change Tendsto (fun r => (volume (A ∩ interval x r)).toReal / (2 * r)) (𝓝[>] 0) (𝓝 1) ↔ _
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  constructor
  · intro h
    have hs := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    simp only [sub_self] at hs
    exact hs.congr' (hpos.mono fun r hr => (badRatio_eq hA hr).symm)
  · intro h
    have hs := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    simp only [sub_zero] at hs
    refine hs.congr' (hpos.mono fun r hr => ?_)
    dsimp
    rw [badRatio_eq hA hr, sub_sub_cancel]

private theorem badRatio_iUnion_compl {x : ℝ} {A : ℕ → Set ℝ} {d : ℕ → ℝ}
    (hd : ∀ n, 0 < d n) (hM : ∀ n, NullMeasurableSet (A n) volume)
    (hdens : ∀ n, IsDensityPoint (A n) x)
    (hsmall : ∀ n r, 0 < r → r ≤ d n → badRatio x (A n) r ≤ (1 / 2 : ℝ) ^ n) :
    IsDensityPoint (⋃ n, interval x (d n) \ A n)ᶜ x := by
  let E (n : ℕ) := interval x (d n) \ A n
  let B := (⋃ n, E n)ᶜ
  have hB : NullMeasurableSet B volume :=
    (NullMeasurableSet.iUnion fun n => measurableSet_Icc.nullMeasurableSet.diff (hM n)).compl
  apply (density_iff_badRatio hB).2
  let m (r : ℝ) (n : ℕ) := (volume (interval x r ∩ E n)).toReal
  let q (r : ℝ) (n : ℕ) := m r n / (2 * r)
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_norm_lt_one (by norm_num)
  have hlocal (n : ℕ) {r : ℝ} (hr : r ≤ d n) : q r n = badRatio x (A n) r := by
    have heq : interval x r ∩ E n = interval x r \ A n := by
      ext y
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, interval_mono x hr h.1, h.2⟩⟩
    simp [q, m, badRatio, heq]
  have hbound (r : ℝ) (hr : 0 < r) (n : ℕ) : q r n ≤ (1 / 2 : ℝ) ^ n := by
    by_cases hrd : r ≤ d n
    · rw [hlocal n hrd]
      exact hsmall n r hr hrd
    · have hdr : d n ≤ r := le_of_not_ge hrd
      have heq : interval x r ∩ E n = E n :=
        inter_eq_right.mpr (fun _ hy => interval_mono x hdr hy.1)
      have hlen : 0 < 2 * d n := mul_pos (by norm_num) (hd n)
      have hh := (div_le_iff₀ hlen).1 (hsmall n (d n) (hd n) le_rfl)
      apply (div_le_iff₀ (by positivity : 0 < 2 * r)).2
      change m r n ≤ _
      dsimp only [m]
      rw [heq]
      exact hh.trans (by gcongr)
  have hq (n : ℕ) : Tendsto (fun r => q r n) (𝓝[>] 0) (𝓝 0) := by
    have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, r < d n :=
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (hd n))
    exact ((density_iff_badRatio (hM n)).1 (hdens n)).congr'
      (hev.mono fun r hr => (hlocal n hr.le).symm)
  have hsum : Tendsto (fun r => ∑' n, q r n) (𝓝[>] 0) (𝓝 0) := by
    simpa only [tsum_zero] using
      tendsto_tsum_of_dominated_convergence (g := fun _ : ℕ => (0 : ℝ)) hgeom hq
        (hpos.mono fun r hr n => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [q, m]; positivity)]
          exact hbound r hr n)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (hpos.mono fun r hr => by unfold badRatio; positivity) (hpos.mono fun r hr => ?_)
  have hm_sum : Summable (m r) := by
    apply (hgeom.mul_left (2 * r)).of_nonneg_of_le (fun n => ENNReal.toReal_nonneg)
    intro n
    have h := (div_le_iff₀ (by positivity : 0 < 2 * r)).1 (hbound r hr n)
    simpa only [mul_comm] using h
  have hunion : volume (interval x r \ B) ≤ ENNReal.ofReal (∑' n, m r n) := by
    have heq : interval x r \ B = ⋃ n, interval x r ∩ E n := by
      rw [Set.sdiff_eq, show Bᶜ = ⋃ n, E n by simp [B], inter_iUnion]
    rw [heq, ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) hm_sum]
    have hfinite (n : ℕ) : volume (interval x r ∩ E n) ≠ ⊤ :=
      interval_measure_finite inter_subset_left
    refine (measure_iUnion_le (μ := volume) fun n => interval x r ∩ E n).trans_eq ?_
    exact tsum_congr fun n => (ENNReal.ofReal_toReal (hfinite n)).symm
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hunion
  rw [ENNReal.toReal_ofReal (tsum_nonneg fun _ => ENNReal.toReal_nonneg)] at hreal
  change (volume (interval x r \ B)).toReal / (2 * r) ≤ ∑' n, m r n / (2 * r)
  simpa only [div_eq_mul_inv, tsum_mul_right] using
    (div_le_div_of_nonneg_right hreal (by positivity : 0 ≤ 2 * r))

theorem OMA.solution : type_of% @OMA.S_mo_350468.main := by
  classical
  intro f x
  constructor
  · rintro ⟨A, hM, hdens, hlim⟩ ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
    refine ⟨δ, hδ, A, hM, hdens, fun y hy => ?_⟩
    rw [← Real.dist_eq]
    apply h hy.2
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩
  · intro h
    let e (n : ℕ) := (1 / 2 : ℝ) ^ n
    have epos (n : ℕ) : 0 < e n := by dsimp [e]; positivity
    choose δ hδ A hM hdens hε using fun n => h (e n) (epos n)
    have hcut (n : ℕ) : ∃ d, 0 < d ∧ d ≤ δ n ∧
        ∀ r, 0 < r → r ≤ d → badRatio x (A n) r ≤ e n := by
      have hlim := (density_iff_badRatio (hM n)).1 (hdens n)
      obtain ⟨b, hb, hbound⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
        (hlim (Iio_mem_nhds (epos n)))
      exact ⟨min b (δ n), lt_min hb (hδ n), min_le_right _ _,
        fun r hr hrd => le_of_lt (hbound ⟨hr, hrd.trans (min_le_left _ _)⟩)⟩
    choose d hd hle hsmall using hcut
    let B := (⋃ n, interval x (d n) \ A n)ᶜ
    have hB : NullMeasurableSet B volume :=
      (NullMeasurableSet.iUnion fun n => measurableSet_Icc.nullMeasurableSet.diff (hM n)).compl
    refine ⟨B, hB, badRatio_iUnion_compl hd hM hdens hsmall, ?_⟩
    apply Metric.tendsto_nhdsWithin_nhds.mpr
    intro ε hεpos
    have he : Tendsto e atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨n, hn⟩ := (he.eventually_lt_const hεpos).exists
    refine ⟨d n, hd n, fun y hy hyr => ?_⟩
    rw [Real.dist_eq, abs_lt] at hyr
    have hyI : y ∈ interval x (d n) := ⟨by linarith [hyr.1], by linarith [hyr.2]⟩
    have hyA : y ∈ A n := by
      by_contra hnot
      exact hy (mem_iUnion.mpr ⟨n, hyI, hnot⟩)
    rw [Real.dist_eq]
    refine (hε n y ⟨⟨?_, ?_⟩, hyA⟩).trans hn
    · linarith [hyr.1, hle n]
    · linarith [hyr.2, hle n]
