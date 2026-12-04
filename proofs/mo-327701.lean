import OMAStatements.S_mo_327701
import Mathlib

namespace Mo327701Proof

open MeasureTheory Filter Set OMA.S_mo_327701
open scoped Topology ENNReal NNReal

abbrev PathType := {x : ℝ≥0 → ℝ // Cadlag x}

def xZero : ℝ≥0 → ℝ := fun _ => 0

lemma cadlag_xZero : Cadlag xZero := by
  refine ⟨fun t => continuousWithinAt_const, fun t _ => ⟨0, tendsto_const_nhds⟩⟩

noncomputable def aSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

lemma aSeq_pos (n : ℕ) : 0 < aSeq n := by
  unfold aSeq
  have h : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h
  linarith

lemma aSeq_lt_one (n : ℕ) : aSeq n < 1 := by
  unfold aSeq
  have h : 0 < 1 / ((n : ℝ) + 2) := by positivity
  linarith

noncomputable def pulse (n : ℕ) : ℝ≥0 → ℝ :=
  fun t => if aSeq n ≤ (t : ℝ) ∧ (t : ℝ) < 1 then 1 else 0

lemma cadlag_pulse (n : ℕ) : Cadlag (pulse n) := by
  constructor
  · intro t
    by_cases h1 : (t : ℝ) < aSeq n
    · have hev : ∀ᶠ s in 𝓝 t, pulse n s = 0 := by
        have hopen : IsOpen { s : ℝ≥0 | (s : ℝ) < aSeq n } :=
          isOpen_lt NNReal.continuous_coe continuous_const
        filter_upwards [hopen.mem_nhds h1] with s hs
        unfold pulse
        rw [if_neg (by intro hc; linarith [hc.1])]
      exact ((tendsto_const_nhds.congr' (hev.mono fun s hs => hs.symm)).mono_left nhdsWithin_le_nhds).trans
        (by unfold pulse; rw [if_neg (by intro hc; linarith [hc.1])])
    · push Not at h1
      by_cases h2 : (t : ℝ) < 1
      · have hev : ∀ᶠ s in 𝓝[Ici t] t, pulse n s = 1 := by
          have hopen : IsOpen { s : ℝ≥0 | (s : ℝ) < 1 } :=
            isOpen_lt NNReal.continuous_coe continuous_const
          have hmem : { s : ℝ≥0 | (s : ℝ) < 1 } ∈ 𝓝[Ici t] t :=
            nhdsWithin_le_nhds (hopen.mem_nhds h2)
          filter_upwards [self_mem_nhdsWithin, hmem] with s hs1 hs2
          unfold pulse
          have hle : aSeq n ≤ (s : ℝ) := h1.trans (NNReal.coe_le_coe.mpr hs1)
          rw [if_pos ⟨hle, hs2⟩]
        have htval : pulse n t = 1 := by unfold pulse; rw [if_pos ⟨h1, h2⟩]
        change Tendsto (pulse n) (𝓝[Ici t] t) (𝓝 (pulse n t))
        rw [htval]
        exact tendsto_const_nhds.congr' (hev.mono fun s hs => hs.symm)
      · push Not at h2
        have hev : ∀ᶠ s in 𝓝[Ici t] t, pulse n s = 0 := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          unfold pulse
          have hge : 1 ≤ (s : ℝ) := h2.trans (NNReal.coe_le_coe.mpr hs)
          rw [if_neg (by intro hc; linarith [hc.2])]
        have htval : pulse n t = 0 := by unfold pulse; rw [if_neg (by intro hc; linarith [hc.2])]
        change Tendsto (pulse n) (𝓝[Ici t] t) (𝓝 (pulse n t))
        rw [htval]
        exact tendsto_const_nhds.congr' (hev.mono fun s hs => hs.symm)
  · intro t _
    by_cases h1 : (t : ℝ) ≤ aSeq n
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      unfold pulse
      have hslt : (s : ℝ) < aSeq n := (NNReal.coe_lt_coe.mpr hs).trans_le h1
      rw [if_neg (by intro hc; linarith [hc.1])]
    · push Not at h1
      by_cases h2 : (t : ℝ) ≤ 1
      · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
        have hopen : IsOpen { s : ℝ≥0 | aSeq n < (s : ℝ) } :=
          isOpen_lt continuous_const NNReal.continuous_coe
        have hmem : { s : ℝ≥0 | aSeq n < (s : ℝ) } ∈ 𝓝[<] t :=
          nhdsWithin_le_nhds (hopen.mem_nhds h1)
        filter_upwards [self_mem_nhdsWithin, hmem] with s hs1 hs2
        unfold pulse
        have hslt : (s : ℝ) < 1 := (NNReal.coe_lt_coe.mpr hs1).trans_le h2
        rw [if_pos ⟨hs2.le, hslt⟩]
      · push Not at h2
        refine ⟨0, tendsto_const_nhds.congr' ?_⟩
        have hopen : IsOpen { s : ℝ≥0 | 1 < (s : ℝ) } :=
          isOpen_lt continuous_const NNReal.continuous_coe
        have hmem : { s : ℝ≥0 | 1 < (s : ℝ) } ∈ 𝓝[<] t :=
          nhdsWithin_le_nhds (hopen.mem_nhds h2)
        filter_upwards [hmem] with s hs
        unfold pulse
        rw [if_neg (by intro hc; linarith [hc.2])]

noncomputable def M (y : ℝ≥0 → ℝ) (u : ℝ≥0) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, ENNReal.ofReal (min (dist (y (min t u)) 0) 1)

lemma M_le_one (y : ℝ≥0 → ℝ) (u : ℝ≥0) : M y u ≤ 1 := by
  refine iSup_le fun t => ?_
  exact ENNReal.ofReal_le_one.mpr (min_le_right _ _)

lemma M_mono (y : ℝ≥0 → ℝ) : Monotone (M y) := by
  intro u1 u2 hle
  refine iSup_le fun t => ?_
  have hmin : min (min t u1) u2 = min t u1 := min_eq_left ((min_le_right t u1).trans hle)
  calc ENNReal.ofReal (min (dist (y (min t u1)) 0) 1)
      = ENNReal.ofReal (min (dist (y (min (min t u1) u2)) 0) 1) := by rw [hmin]
    _ ≤ M y u2 := le_iSup (fun s => ENNReal.ofReal (min (dist (y (min s u2)) 0) 1)) (min t u1)

lemma M_measurable (y : ℝ≥0 → ℝ) : Measurable (fun u : ℝ => M y u.toNNReal) :=
  (M_mono y).measurable.comp (continuous_real_toNNReal.measurable)

lemma min_add_le_add_min {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min (a + b) 1 ≤ min a 1 + min b 1 := by
  rcases le_total a 1 with ha1 | ha1
  · rcases le_total b 1 with hb1 | hb1
    · rw [min_eq_left ha1, min_eq_left hb1]; exact min_le_left _ _
    · rw [min_eq_left ha1, min_eq_right hb1]; exact (min_le_right _ _).trans (by linarith)
  · rw [min_eq_right ha1]
    have hminb : 0 ≤ min b 1 := le_min hb zero_le_one
    exact (min_le_right _ _).trans (by linarith)

lemma M_le_add_dU (y z : ℝ≥0 → ℝ) (l : ℝ≥0 → ℝ≥0) (u : ℝ≥0) :
    M y u ≤ M z u + dU y z l u := by
  refine iSup_le fun t => ?_
  have htri : dist (y (min t u)) 0 ≤
      dist (z (min (l t) u)) 0 + dist (y (min t u)) (z (min (l t) u)) := by
    calc dist (y (min t u)) 0
        ≤ dist (y (min t u)) (z (min (l t) u)) + dist (z (min (l t) u)) 0 := dist_triangle _ _ _
      _ = dist (z (min (l t) u)) 0 + dist (y (min t u)) (z (min (l t) u)) := add_comm _ _
  have hmin : min (dist (y (min t u)) 0) 1 ≤
      min (dist (z (min (l t) u)) 0) 1 + min (dist (y (min t u)) (z (min (l t) u))) 1 :=
    (min_le_min_right 1 htri).trans (min_add_le_add_min dist_nonneg dist_nonneg)
  calc ENNReal.ofReal (min (dist (y (min t u)) 0) 1)
      ≤ ENNReal.ofReal (min (dist (z (min (l t) u)) 0) 1 +
          min (dist (y (min t u)) (z (min (l t) u))) 1) := ENNReal.ofReal_le_ofReal hmin
    _ = ENNReal.ofReal (min (dist (z (min (l t) u)) 0) 1) +
          ENNReal.ofReal (min (dist (y (min t u)) (z (min (l t) u))) 1) :=
        ENNReal.ofReal_add (le_min dist_nonneg zero_le_one) (le_min dist_nonneg zero_le_one)
    _ ≤ M z u + dU y z l u :=
        add_le_add
          (le_iSup (fun s => ENNReal.ofReal (min (dist (z (min s u)) 0) 1)) (l t))
          (le_iSup (fun s => ENNReal.ofReal (min (dist (y (min s u)) (z (min (l s) u))) 1)) t)

lemma M_le_add_dU_symm (y z : ℝ≥0 → ℝ) (l : ℝ≥0 → ℝ≥0) (hl_surj : Function.Surjective l) (u : ℝ≥0) :
    M z u ≤ M y u + dU y z l u := by
  refine iSup_le fun s => ?_
  obtain ⟨t, rfl⟩ := hl_surj s
  have htri : dist (z (min (l t) u)) 0 ≤
      dist (y (min t u)) 0 + dist (y (min t u)) (z (min (l t) u)) := by
    calc dist (z (min (l t) u)) 0
        ≤ dist (z (min (l t) u)) (y (min t u)) + dist (y (min t u)) 0 := dist_triangle _ _ _
      _ = dist (y (min t u)) 0 + dist (y (min t u)) (z (min (l t) u)) := by
          rw [add_comm, dist_comm (z (min (l t) u)) (y (min t u))]
  have hmin : min (dist (z (min (l t) u)) 0) 1 ≤
      min (dist (y (min t u)) 0) 1 + min (dist (y (min t u)) (z (min (l t) u))) 1 :=
    (min_le_min_right 1 htri).trans (min_add_le_add_min dist_nonneg dist_nonneg)
  calc ENNReal.ofReal (min (dist (z (min (l t) u)) 0) 1)
      ≤ ENNReal.ofReal (min (dist (y (min t u)) 0) 1 +
          min (dist (y (min t u)) (z (min (l t) u))) 1) := ENNReal.ofReal_le_ofReal hmin
    _ = ENNReal.ofReal (min (dist (y (min t u)) 0) 1) +
          ENNReal.ofReal (min (dist (y (min t u)) (z (min (l t) u))) 1) :=
        ENNReal.ofReal_add (le_min dist_nonneg zero_le_one) (le_min dist_nonneg zero_le_one)
    _ ≤ M y u + dU y z l u :=
        add_le_add
          (le_iSup (fun s => ENNReal.ofReal (min (dist (y (min s u)) 0) 1)) t)
          (le_iSup (fun s => ENNReal.ofReal (min (dist (y (min s u)) (z (min (l s) u))) 1)) t)

lemma lintegral_exp_neg_Ioi (a : ℝ) :
    ∫⁻ u in Ioi a, ENNReal.ofReal (Real.exp (-u)) = ENNReal.ofReal (Real.exp (-a)) := by
  have hint : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi a) volume := by
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) a
  have hval : ∫ u in Ioi a, Real.exp (-u) = Real.exp (-a) := by
    have hderiv : ∀ x ∈ Ici a, HasDerivAt (fun u : ℝ => -Real.exp (-u)) (Real.exp (-x)) x := by
      intro x _
      have h1 : HasDerivAt (fun u : ℝ => -u) (-1) x := (hasDerivAt_id x).fun_neg
      have h2 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-x) * (-1)) x := h1.exp
      simpa using h2.fun_neg
    have htend : Tendsto (fun u : ℝ => -Real.exp (-u)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).neg
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun u => (Real.exp_pos _).le), hval]

noncomputable def J (y : PathType) : ℝ≥0∞ :=
  ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) * M y.1 u.toNNReal

lemma J_le_one (y : PathType) : J y ≤ 1 := by
  calc J y ≤ ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) * 1 :=
        lintegral_mono fun u => mul_le_mul_of_nonneg_left (M_le_one y.1 u.toNNReal) zero_le
    _ = ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) := by simp
    _ = ENNReal.ofReal (Real.exp (-0)) := lintegral_exp_neg_Ioi 0
    _ = 1 := by simp

noncomputable def F (y : PathType) : ℝ := (J y).toReal

lemma F_bdd : ∃ C : ℝ, ∀ y : PathType, |F y| ≤ C := by
  refine ⟨1, fun y => ?_⟩
  unfold F
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (J_le_one y)

lemma F_dist_le_of_skDist_lt (y z : PathType) {ε : ℝ} (hε : 0 < ε)
    (hsk : skDist y.1 z.1 < ENNReal.ofReal ε) : |F z - F y| < ε := by
  unfold skDist at hsk
  rw [iInf_lt_iff] at hsk
  obtain ⟨l, hsk⟩ := hsk
  rw [iInf_lt_iff] at hsk
  obtain ⟨hl_mono, hsk⟩ := hsk
  rw [iInf_lt_iff] at hsk
  obtain ⟨hl_surj, hmax⟩ := hsk
  have hI_lt : (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) * dU y.1 z.1 l u.toNNReal) <
      ENNReal.ofReal ε := lt_of_le_of_lt (le_max_right _ _) hmax
  set I : ℝ≥0∞ := ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) * dU y.1 z.1 l u.toNNReal
  have hI_ne : I ≠ ⊤ := ne_top_of_lt hI_lt
  have hJy_ne : J y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (J_le_one y)
  have hJz_ne : J z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (J_le_one z)
  have hmeas_exp : Measurable (fun u : ℝ => ENNReal.ofReal (Real.exp (-u))) :=
    ENNReal.continuous_ofReal.measurable.comp (Real.continuous_exp.comp continuous_neg).measurable
  have hJy_le : J y ≤ J z + I := by
    calc J y ≤ ∫⁻ u in Ioi (0 : ℝ),
            (ENNReal.ofReal (Real.exp (-u)) * M z.1 u.toNNReal +
              ENNReal.ofReal (Real.exp (-u)) * dU y.1 z.1 l u.toNNReal) := by
          refine lintegral_mono fun u => ?_
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (M_le_add_dU y.1 z.1 l u.toNNReal) zero_le
      _ = J z + I :=
          lintegral_add_left (hmeas_exp.mul (M_measurable z.1)) _
  have hJz_le : J z ≤ J y + I := by
    calc J z ≤ ∫⁻ u in Ioi (0 : ℝ),
            (ENNReal.ofReal (Real.exp (-u)) * M y.1 u.toNNReal +
              ENNReal.ofReal (Real.exp (-u)) * dU y.1 z.1 l u.toNNReal) := by
          refine lintegral_mono fun u => ?_
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (M_le_add_dU_symm y.1 z.1 l hl_surj u.toNNReal) zero_le
      _ = J y + I :=
          lintegral_add_left (hmeas_exp.mul (M_measurable y.1)) _
  have h1 : F y ≤ F z + I.toReal := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hJz_ne, hI_ne⟩) hJy_le
    rwa [ENNReal.toReal_add hJz_ne hI_ne] at this
  have h2 : F z ≤ F y + I.toReal := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hJy_ne, hI_ne⟩) hJz_le
    rwa [ENNReal.toReal_add hJy_ne hI_ne] at this
  have hI_real : I.toReal < ε := by
    have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hI_lt
    rwa [ENNReal.toReal_ofReal hε.le] at this
  rw [abs_lt]
  constructor <;> linarith

lemma F_continuous : @Continuous _ _ (skorokhodTopology ℝ) _ F := by
  letI : TopologicalSpace PathType := skorokhodTopology ℝ
  rw [continuous_def]
  intro U hU y hy
  rw [Metric.isOpen_iff] at hU
  obtain ⟨ε, hε, hball⟩ := hU (F y) hy
  refine ⟨ENNReal.ofReal ε, ENNReal.ofReal_pos.mpr hε, fun z hsk => ?_⟩
  apply hball
  rw [Metric.mem_ball, Real.dist_eq]
  exact F_dist_le_of_skDist_lt y z hε hsk

lemma F_xZero : F ⟨xZero, cadlag_xZero⟩ = 0 := by
  unfold F J M xZero
  simp

lemma F_pulse_ge (n : ℕ) : Real.exp (-1) ≤ F ⟨pulse n, cadlag_pulse n⟩ := by
  unfold F
  have hge : ENNReal.ofReal (Real.exp (-1)) ≤ J ⟨pulse n, cadlag_pulse n⟩ := by
    calc ENNReal.ofReal (Real.exp (-1))
        = ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (Real.exp (-u)) := (lintegral_exp_neg_Ioi 1).symm
      _ ≤ ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (Real.exp (-u)) * M (pulse n) u.toNNReal := by
          refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
          have hu1 : (1 : ℝ) < u := hu
          let t0 : ℝ≥0 := ⟨aSeq n, (aSeq_pos n).le⟩
          have ht0_le : t0 ≤ u.toNNReal := by
            rw [← NNReal.coe_le_coe]
            change aSeq n ≤ (u.toNNReal : ℝ)
            rw [Real.coe_toNNReal u (by linarith)]
            linarith [aSeq_lt_one n]
          have hmin_eq : min t0 u.toNNReal = t0 := min_eq_left ht0_le
          have hpulse1 : pulse n t0 = 1 := by
            unfold pulse
            rw [if_pos ⟨le_rfl, aSeq_lt_one n⟩]
          have hM1 : (1 : ℝ≥0∞) ≤ M (pulse n) u.toNNReal := by
            refine le_trans ?_ (le_iSup (fun t : ℝ≥0 =>
              ENNReal.ofReal (min (dist (pulse n (min t u.toNNReal)) 0) 1)) t0)
            rw [hmin_eq, hpulse1]
            simp
          calc ENNReal.ofReal (Real.exp (-u)) = ENNReal.ofReal (Real.exp (-u)) * 1 := (mul_one _).symm
            _ ≤ ENNReal.ofReal (Real.exp (-u)) * M (pulse n) u.toNNReal := mul_le_mul_of_nonneg_left hM1 zero_le
      _ ≤ J ⟨pulse n, cadlag_pulse n⟩ :=
          lintegral_mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
  have h1 := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (J_le_one _)) hge
  rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at h1

end Mo327701Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327701.main) := by
  intro hmain
  let Xn : ℕ → Unit → Mo327701Proof.PathType := fun n _ => ⟨Mo327701Proof.pulse n, Mo327701Proof.cadlag_pulse n⟩
  let X : Unit → Mo327701Proof.PathType := fun _ => ⟨Mo327701Proof.xZero, Mo327701Proof.cadlag_xZero⟩
  have hfd : ∀ (k : ℕ) (t : Fin (k + 1) → NNReal), t 0 = 0 → StrictMono t →
      ∀ φ : BoundedContinuousFunction (Fin (k + 1) → ℝ) ℝ,
        Filter.Tendsto (fun n => ∫ ω, φ (fun i => (Xn n ω).1 (t i)) ∂(MeasureTheory.Measure.dirac ()))
          Filter.atTop (nhds (∫ ω, φ (fun i => (X ω).1 (t i)) ∂(MeasureTheory.Measure.dirac ()))) := by
    intro k t _ _ φ
    have hev_i : ∀ i : Fin (k + 1), ∀ᶠ n in Filter.atTop, Mo327701Proof.pulse n (t i) = 0 := by
      intro i
      by_cases h1 : (1 : ℝ) ≤ (t i : ℝ)
      · refine Filter.Eventually.of_forall fun n => ?_
        unfold Mo327701Proof.pulse
        rw [if_neg (by intro hc; linarith [hc.2])]
      · push Not at h1
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr h1)
        refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
        unfold Mo327701Proof.pulse Mo327701Proof.aSeq
        have hlt : 1 / ((n : ℝ) + 2) < 1 - (t i : ℝ) := by
          have hle : 1 / ((n : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by
              have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
              linarith)
          exact hle.trans_lt hN
        rw [if_neg (by intro hc; linarith [hc.1])]
    have hev_all : ∀ᶠ n in Filter.atTop, ∀ i : Fin (k + 1), Mo327701Proof.pulse n (t i) = 0 :=
      Filter.eventually_all.mpr hev_i
    simp only [MeasureTheory.integral_dirac]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev_all] with n hn
    congr 1; funext i
    exact (hn i).symm
  have htend := hmain Unit ℝ (MeasureTheory.Measure.dirac ()) Xn X
    (fun _ _ => measurable_const)
    (fun _ => measurable_const)
    (fun _ => continuous_const)
    hfd
    Mo327701Proof.F Mo327701Proof.F_bdd Mo327701Proof.F_continuous
  simp only [MeasureTheory.integral_dirac] at htend
  change Filter.Tendsto (fun n => Mo327701Proof.F ⟨Mo327701Proof.pulse n, Mo327701Proof.cadlag_pulse n⟩)
    Filter.atTop (nhds (Mo327701Proof.F ⟨Mo327701Proof.xZero, Mo327701Proof.cadlag_xZero⟩)) at htend
  rw [Mo327701Proof.F_xZero] at htend
  have hge : Real.exp (-1) ≤ 0 :=
    ge_of_tendsto' htend Mo327701Proof.F_pulse_ge
  linarith [Real.exp_pos (-1)]
