import OMAStatements.S_mo_426390

-- Problem: mo-426390 (statement written in this run, statements/mo-426390.lean)
-- Credit: @julianibarz

open Filter MeasureTheory Set
open scoped NNReal Topology
open OMA.S_mo_426390

namespace OMA.FellerDetection

variable {Ω : Type*} [MeasurableSpace Ω] (P : FellerProcess Ω)

lemma contraction (t : ℝ≥0) (f : C(E, ℝ)) : ‖P.T t f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).2
  intro x
  rw [P.T_apply]
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const
      (ae_of_all (P.law x : Measure Ω) (fun ω => f.norm_coe_le_norm (P.X t ω))))

noncomputable def timeAverage (t : ℝ≥0) (f : C(E, ℝ)) : C(E, ℝ) :=
  ∫ s in (0 : ℝ)..(t : ℝ), P.T s.toNNReal f

lemma timeAverage_norm (t : ℝ≥0) (f : C(E, ℝ)) :
    ‖timeAverage P t f‖ ≤ (t : ℝ) * ‖f‖ := by
  unfold timeAverage
  simpa [abs_of_nonneg t.coe_nonneg, mul_comm] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := (t : ℝ)) (fun s _ => contraction P s.toNNReal f))

-- Translating the integration interval gives the generator of the time integral.
lemma timeAverage_mem (t : ℝ≥0) (f : C(E, ℝ)) :
    (timeAverage P t f, (P.T t f - f) origin) ∈ P.localGenerator := by
  let F : ℝ → C(E, ℝ) := fun s => P.T s.toNNReal f
  have hF : Continuous F := (P.strongly_continuous f).comp continuous_real_toNNReal
  let A : ℝ → C(E, ℝ) := fun s => ∫ u in (0 : ℝ)..s, F u
  have hder (s : ℝ) : HasDerivAt A (F s) s :=
    intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 s)
      hF.stronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  let B : ℝ → C(E, ℝ) := fun s => A ((t : ℝ) + s) - A s
  have hB : HasDerivAt B (P.T t f - f) 0 := by
    have ht : HasDerivAt (fun s : ℝ => A ((t : ℝ) + s)) (F (t : ℝ)) 0 := by
      simpa only [add_zero] using (hder ((t : ℝ) + 0)).comp_const_add (t : ℝ) 0
    change HasDerivAt ((fun s => A ((t : ℝ) + s)) - A) _ _
    simpa [F, P.T_zero] using ht.sub (hder 0)
  have hop (s : ℝ≥0) : P.T s (timeAverage P t f) = B s := by
    unfold timeAverage
    rw [← (P.T s).intervalIntegral_comp_comm (hF.intervalIntegrable 0 t)]
    change (∫ u in (0 : ℝ)..(t : ℝ), P.T s (F u)) = B s
    calc
      _ = ∫ u in (0 : ℝ)..(t : ℝ), F ((s : ℝ) + u) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le t.coe_nonneg]
        intro u hu
        have hu' : 0 ≤ u := hu.1
        simp [F, Real.toNNReal_add s.coe_nonneg hu', ← P.T_add]
      _ = _ := by
        rw [intervalIntegral.integral_comp_add_left]
        simp only [add_zero, B, A, add_comm (s : ℝ) (t : ℝ)]
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hF.intervalIntegrable 0 s) (hF.intervalIntegrable s (t + s))]
        abel
  refine ⟨P.T t f - f, ?_, rfl⟩
  have hcoe : Tendsto (fun s : ℝ≥0 => (s : ℝ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨NNReal.continuous_coe.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ≥0)) (s := Ioi 0)] with s hs
    simpa using (ne_of_gt (NNReal.coe_pos.mpr hs))
  have hzero : timeAverage P t f = B 0 := by
    simpa only [NNReal.coe_zero, P.T_zero] using hop 0
  convert hB.tendsto_slope.comp hcoe using 1
  ext s : 1
  change _ = slope B 0 (s : ℝ)
  rw [slope_def_module, sub_zero, hop s, ← hzero]

lemma timeEstimate (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ p ∈ P.localGenerator, |p.2| ≤ C * ‖p.1‖)
    (t : ℝ≥0) (f : C(E, ℝ)) :
    |P.T t f origin - f origin| ≤ C * ((t : ℝ) * ‖f‖) := by
  simpa using (h _ (timeAverage_mem P t f)).trans
    (mul_le_mul_of_nonneg_left (timeAverage_norm P t f) hC)

abbrev law0 : Measure Ω := P.law origin

abbrev past : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) :=
  Filtration.natural P.X (fun r => (P.measurable_X r).stronglyMeasurable)

def atZero (t : ℝ≥0) : Set Ω := P.X t ⁻¹' {origin}

lemma atZero_meas (t : ℝ≥0) : MeasurableSet (atZero P t) :=
  (measurableSet_singleton origin).preimage (P.measurable_X t)

lemma atZero_past (s t : ℝ≥0) (h : s ≤ t) :
    @MeasurableSet Ω (past P t) (atZero P s) := by
  apply (measurableSet_singleton origin).preimage
  apply measurable_iff_comap_le.mpr
  change _ ≤ ⨆ j : ℝ≥0, ⨆ (_ : j ≤ t), MeasurableSpace.comap (P.X j) _
  exact le_iSup_of_le s (le_iSup_of_le h le_rfl)

-- On a past event where the process is at zero, the Markov property restarts the law at zero.
lemma stepProb (s t : ℝ≥0) (A : Set Ω)
    (hA : @MeasurableSet Ω (past P s) A) (hsub : A ⊆ atZero P s) :
    (law0 P).real (A ∩ atZero P (s + t)) =
      (law0 P).real A * (law0 P).real (atZero P t) := by
  let μ := law0 P
  let B := atZero P (s + t)
  let I : Ω → ℝ := B.indicator (fun _ => 1)
  have hB : MeasurableSet B := atZero_meas P (s + t)
  have hAm : MeasurableSet A := (past P).le s A hA
  have hI : Integrable I μ := (integrable_const (1 : ℝ)).indicator hB
  calc
    μ.real (A ∩ B) = ∫ ω in A, I ω ∂μ := by
      rw [show (∫ ω in A, I ω ∂μ) = (μ.restrict A).real B by
        rw [show I = B.indicator (fun _ => (1 : ℝ)) from rfl, integral_indicator hB,
          setIntegral_const, smul_eq_mul, mul_one]]
      simp only [measureReal_def, Measure.restrict_apply hB, inter_comm]
    _ = ∫ ω in A, μ[I | past P s] ω ∂μ :=
      (setIntegral_condExp ((past P).le s) hI hA).symm
    _ = ∫ _ in A, μ.real (atZero P t) ∂μ := by
      apply setIntegral_congr_ae hAm
      filter_upwards [P.markov origin s t {origin} (measurableSet_singleton origin)] with ω hω hωA
      have hx : P.X s ω = origin := hsub hωA
      simpa [μ, I, B, atZero, hx, measureReal_def] using hω
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

def grid (t : ℝ≥0) : ℕ → Set Ω
  | 0 => atZero P 0
  | n + 1 => grid t n ∩ atZero P ((n + 1 : ℕ) * t)

lemma grid_mem (t : ℝ≥0) (n : ℕ) (ω : Ω) :
    ω ∈ grid P t n ↔ ∀ k : ℕ, k ≤ n → P.X ((k : ℝ≥0) * t) ω = origin := by
  induction n with
  | zero => simp [grid, atZero]
  | succ n ih =>
    change (ω ∈ grid P t n ∧ P.X (↑(n + 1) * t) ω = origin) ↔ _
    rw [ih]
    constructor
    · rintro ⟨hl, hr⟩ k hk
      rcases Nat.eq_or_lt_of_le hk with rfl | hk
      · exact hr
      · exact hl k (Nat.le_of_lt_succ hk)
    · intro h
      exact ⟨fun k hk => h k (Nat.le.step hk), h _ le_rfl⟩

lemma grid_past (t : ℝ≥0) (n : ℕ) :
    @MeasurableSet Ω (past P ((n : ℝ≥0) * t)) (grid P t n) := by
  induction n with
  | zero =>
    have hzero : ((↑(0 : ℕ) : ℝ≥0) * t) = 0 := by
      rw [Nat.cast_zero, zero_mul]
    rw [hzero, grid]
    exact atZero_past P 0 0 le_rfl
  | succ n ih =>
    refine MeasurableSet.inter ?_ (atZero_past P _ _ le_rfl)
    exact (past P).mono (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_succ n)) (by positivity)) _ ih

lemma gridProb (t : ℝ≥0) (n : ℕ) :
    (law0 P).real (grid P t n) = ((law0 P).real (atZero P t)) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, grid, ← probReal_univ (μ := law0 P)]
    apply measureReal_congr
    filter_upwards [P.starts_at origin] with ω hω
    change (P.X 0 ω = origin) = True
    simp [hω]
  | succ n ih =>
    rw [grid, Nat.cast_succ, add_mul, one_mul]
    rw [stepProb P _ _ _ (grid_past P t n)
      (fun ω hω => (grid_mem P t n ω).mp hω n le_rfl), ih, pow_succ]

lemma grid_meas (t : ℝ≥0) (n : ℕ) : MeasurableSet (grid P t n) :=
  (past P).le _ _ (grid_past P t n)

lemma stayBounds (t : ℝ≥0) :
    0 ≤ (law0 P).real (atZero P t) ∧ (law0 P).real (atZero P t) ≤ 1 := by
  exact ⟨measureReal_nonneg, probReal_univ (μ := law0 P) ▸ measureReal_mono (subset_univ _)⟩

lemma marginalEstimate (t : ℝ≥0) (f : C(E, ℝ)) :
    |P.T t f origin - f origin| ≤
      (2 * ‖f‖) * (1 - (law0 P).real (atZero P t)) := by
  let μ := law0 P
  let S := atZero P t
  let g : Ω → ℝ := fun ω => f (P.X t ω) - f origin
  let b : Ω → ℝ := Sᶜ.indicator (fun _ => 2 * ‖f‖)
  have hS : MeasurableSet S := atZero_meas P t
  have hF : Integrable (fun ω => f (P.X t ω)) μ :=
    (integrable_const ‖f‖).mono' (f.continuous.measurable.comp
      (P.measurable_X t)).aestronglyMeasurable (ae_of_all μ (fun ω => f.norm_coe_le_norm _))
  have hg : Integrable g μ := hF.sub (integrable_const _)
  have hb : Integrable b μ := (integrable_const _).indicator hS.compl
  have hpoint : (fun ω => ‖g ω‖) ≤ b := by
    intro ω
    change ‖f (P.X t ω) - f origin‖ ≤ Sᶜ.indicator (fun _ => 2 * ‖f‖) ω
    by_cases h : ω ∈ S
    · have hx : P.X t ω = origin := h
      simp [hx, indicator_of_notMem (show ω ∉ Sᶜ from by simpa using h)]
    · rw [indicator_of_mem (show ω ∈ Sᶜ from h)]
      calc
        _ ≤ ‖f (P.X t ω)‖ + ‖f origin‖ := norm_sub_le _ _
        _ ≤ _ := by linarith [f.norm_coe_le_norm (P.X t ω), f.norm_coe_le_norm origin]
  have hi : (∫ ω, g ω ∂μ) = P.T t f origin - f origin := by
    rw [P.T_apply, integral_sub hF (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [← hi, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ ω, ‖g ω‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, b ω ∂μ := integral_mono hg.norm hb hpoint
    _ = _ := by
      rw [show b = Sᶜ.indicator (fun _ => 2 * ‖f‖) from rfl, integral_indicator_const _ hS.compl,
        measureReal_compl hS, probReal_univ, smul_eq_mul, mul_comm]

-- Continuous tests converging to the indicator of the complement of zero.
noncomputable def cutoff (n : ℕ) : C(E, ℝ) :=
  ⟨fun x => min 1 ((n : ℝ) * dist x origin),
    continuous_const.min (continuous_const.mul (continuous_id.dist continuous_const))⟩

lemma cutoff_norm (n : ℕ) : ‖cutoff n‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).2
  intro x
  change |min 1 ((n : ℝ) * dist x origin)| ≤ 1
  rw [abs_of_nonneg (le_min zero_le_one (by positivity))]
  exact min_le_left _ _

lemma marginalBound (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ p ∈ P.localGenerator, |p.2| ≤ C * ‖p.1‖) (t : ℝ≥0) :
    1 - (law0 P).real (atZero P t) ≤ C * (t : ℝ) := by
  let μ := law0 P
  let S := atZero P t
  let b : Ω → ℝ := Sᶜ.indicator (fun _ => 1)
  have hS : MeasurableSet S := atZero_meas P t
  have hb : (∫ ω, b ω ∂μ) = 1 - μ.real S := by
    rw [show b = Sᶜ.indicator (fun _ => (1 : ℝ)) from rfl, integral_indicator_const _ hS.compl,
      smul_eq_mul, mul_one, measureReal_compl hS, probReal_univ]
  have hlim : Tendsto (fun n : ℕ => P.T t (cutoff n) origin) atTop (𝓝 (1 - μ.real S)) := by
    simp_rw [P.T_apply]
    rw [← hb]
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · intro n
      exact ((cutoff n).continuous.measurable.comp (P.measurable_X t)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all μ (fun ω => ((cutoff n).norm_coe_le_norm _).trans (cutoff_norm n))
    · apply ae_of_all μ
      intro ω
      by_cases hw : ω ∈ S
      · have hx : P.X t ω = origin := hw
        simp [cutoff, hx, b, indicator_of_notMem (show ω ∉ Sᶜ from by simpa using hw)]
      · have hx : P.X t ω ≠ origin := hw
        have hd : 0 < dist (P.X t ω) origin := dist_pos.mpr hx
        rw [show b ω = 1 from indicator_of_mem (show ω ∈ Sᶜ from hw) _]
        apply tendsto_const_nhds.congr'
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / dist (P.X t ω) origin)
        refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
        change 1 = min 1 ((n : ℝ) * dist (P.X t ω) origin)
        rw [min_eq_left]
        exact (div_le_iff₀ hd).mp (hN.le.trans (Nat.cast_le.mpr hn))
  refine le_of_tendsto hlim (Filter.Eventually.of_forall ?_)
  intro n
  calc
    P.T t (cutoff n) origin ≤ |P.T t (cutoff n) origin - cutoff n origin| := by
      simpa [cutoff] using le_abs_self (P.T t (cutoff n) origin)
    _ ≤ C * ((t : ℝ) * ‖cutoff n‖) := timeEstimate P C hC h t _
    _ ≤ C * (t : ℝ) := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cutoff_norm n) t.coe_nonneg) hC

noncomputable def mesh (d : ℝ≥0) (n : ℕ) : ℝ≥0 := d / ((2 : ℝ≥0) ^ n)

lemma mesh_hit (d a b : ℝ≥0) (hab : a < b) (hbd : b ≤ d) :
    ∃ n k : ℕ, k ≤ 2 ^ n ∧ a < (k : ℝ≥0) * mesh d n ∧ (k : ℝ≥0) * mesh d n < b := by
  have hd : 0 < (d : ℝ) := NNReal.coe_pos.mpr ((lt_of_le_of_lt (by positivity) hab).trans_le hbd)
  have hab' : (a : ℝ) < (b : ℝ) := hab
  have hgap : 0 < (b : ℝ) - (a : ℝ) := sub_pos.mpr hab'
  obtain ⟨n, hn⟩ := exists_nat_gt ((d : ℝ) / ((b : ℝ) - (a : ℝ)))
  have hp : 0 < (2 : ℝ) ^ n := by positivity
  have hlarge : (d : ℝ) / ((b : ℝ) - (a : ℝ)) < (2 : ℝ) ^ n := by
    apply hn.trans
    exact_mod_cast (Nat.lt_pow_self (n := n) (a := 2) (by decide))
  have hsmall : (d : ℝ) / (2 : ℝ) ^ n < (b : ℝ) - (a : ℝ) := by
    apply (div_lt_iff₀ hp).2
    rw [mul_comm]
    exact (div_lt_iff₀ hgap).1 hlarge
  let s := (d : ℝ) / (2 : ℝ) ^ n
  have hs : 0 < s := div_pos hd hp
  let k := ⌊(a : ℝ) / s⌋₊ + 1
  have hka : (a : ℝ) < (k : ℝ) * s := by
    apply (div_lt_iff₀ hs).1
    simpa [k] using Nat.lt_floor_add_one ((a : ℝ) / s)
  have hkb : (k : ℝ) * s < (b : ℝ) := by
    have hk : (k : ℝ) ≤ (a : ℝ) / s + 1 := by
      simpa [k] using add_le_add_right (Nat.floor_le (div_nonneg a.coe_nonneg hs.le)) 1
    have hks := mul_le_mul_of_nonneg_right hk hs.le
    have hcancel : (a : ℝ) / s * s = (a : ℝ) := div_mul_cancel₀ _ hs.ne'
    rw [add_mul, one_mul, hcancel] at hks
    dsimp [s] at hks
    linarith
  have hkb' : (k : ℝ) * s < (d : ℝ) := hkb.trans_le hbd
  have hks : (2 : ℝ) ^ n * s = (d : ℝ) := by
    dsimp [s]
    field_simp
  have hkpow : (k : ℝ) < (2 : ℝ) ^ n :=
    (mul_lt_mul_iff_of_pos_right hs).mp (hks ▸ hkb')
  refine ⟨n, k, le_of_lt ?_, ?_, ?_⟩
  · exact_mod_cast hkpow
  · change (a : ℝ) < (((k : ℝ≥0) * mesh d n : ℝ≥0) : ℝ)
    simpa only [mesh, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast,
      NNReal.coe_ofNat] using hka
  · change (((k : ℝ≥0) * mesh d n : ℝ≥0) : ℝ) < (b : ℝ)
    simpa only [mesh, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast,
      NNReal.coe_ofNat] using hkb

noncomputable def dyadicGrid (d : ℝ≥0) (n : ℕ) : Set Ω := grid P (mesh d n) (2 ^ n)

lemma dyadicGrid_anti (d : ℝ≥0) : Antitone (dyadicGrid P d) := by
  apply antitone_nat_of_succ_le
  intro n ω hω
  apply (grid_mem P _ _ ω).2
  intro k hk
  have hidx : 2 * k ≤ 2 ^ (n + 1) := by
    rw [pow_succ, mul_comm (2 ^ n)]
    exact Nat.mul_le_mul_left 2 hk
  have hx := (grid_mem P _ _ ω).1 hω (2 * k) hidx
  suffices htime : ((↑(2 * k) : ℝ≥0) * mesh d (n + 1)) = (k : ℝ≥0) * mesh d n by
    rwa [htime] at hx
  apply NNReal.eq
  push_cast [mesh, pow_succ]
  have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp

-- Right continuity makes any exit before the endpoint visible on some dyadic grid.
lemma exit_detected (d : ℝ≥0) (ω : Ω)
    (hr : ∀ s, ContinuousWithinAt (fun t => P.X t ω) (Ioi s) s)
    (he : ExitsImmediately (fun t => P.X t ω)) (hd : 0 < d) :
    ω ∉ ⋂ n, dyadicGrid P d n := by
  intro h
  obtain ⟨a, ha, hxa⟩ := he d hd
  have hopen : IsOpen ({origin} : Set E)ᶜ := isClosed_singleton.isOpen_compl
  have hnear : {t : ℝ≥0 | P.X t ω ≠ origin} ∈ 𝓝[>] a :=
    (hr a) (hopen.mem_nhds hxa)
  obtain ⟨ε, hε, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  let b := min d (a + ε.toNNReal)
  have hab : a < b := lt_min ha.2 (lt_add_of_pos_right _ (Real.toNNReal_pos.mpr hε))
  obtain ⟨n, k, hk, hak, hkb⟩ := mesh_hit d a b hab (min_le_left _ _)
  have htime : (k : ℝ≥0) * mesh d n ∈ Metric.ball a ε ∩ Ioi a := by
    refine ⟨?_, hak⟩
    have hak' : (a : ℝ) ≤ (((k : ℝ≥0) * mesh d n : ℝ≥0) : ℝ) := hak.le
    rw [Metric.mem_ball, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr hak')]
    have hlt := hkb.trans_le (min_le_right d (a + ε.toNNReal))
    change (((k : ℝ≥0) * mesh d n : ℝ≥0) : ℝ) < ((a + ε.toNNReal : ℝ≥0) : ℝ) at hlt
    rw [NNReal.coe_add, Real.coe_toNNReal _ hε.le] at hlt
    linarith
  exact hδ htime ((grid_mem P _ _ ω).1 (mem_iInter.1 h n) k hk)

lemma bounded_not_instant_of_marginals (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ t : ℝ≥0, 1 - (law0 P).real (atZero P t) ≤ C * (t : ℝ)) :
    ¬ P.instantaneousAtZero := by
  intro hi
  let d : ℝ≥0 := ⟨1 / (2 * (C + 1)), by positivity⟩
  have hd : 0 < d := by exact NNReal.coe_pos.mp (by change 0 < 1 / (2 * (C + 1)); positivity)
  have hbound : C * (d : ℝ) ≤ 1 / 2 := by
    change C * (1 / (2 * (C + 1))) ≤ 1 / 2
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hm (n : ℕ) : (1 / 2 : ℝ) ≤ (law0 P).real (dyadicGrid P d n) := by
    let p := (law0 P).real (atZero P (mesh d n))
    have h := hb (mesh d n)
    have hn : (0 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by positivity
    have hp : 0 ≤ p := (stayBounds P _).1
    have hpow := one_add_mul_le_pow (show (-2 : ℝ) ≤ p - 1 by linarith) (2 ^ n)
    have heq : ((2 ^ n : ℕ) : ℝ) * (mesh d n : ℝ) = (d : ℝ) := by
      simp only [mesh, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat, Nat.cast_pow,
        Nat.cast_ofNat]
      have hn' : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp
    have he : ((2 ^ n : ℕ) : ℝ) * (1 - p) ≤ C * (d : ℝ) := by
      calc
        _ ≤ ((2 ^ n : ℕ) : ℝ) * (C * (mesh d n : ℝ)) := mul_le_mul_of_nonneg_left h hn
        _ = _ := by rw [mul_left_comm, heq]
    rw [show 1 + (p - 1) = p by ring] at hpow
    rw [dyadicGrid, gridProb]
    change (1 / 2 : ℝ) ≤ p ^ (2 ^ n)
    linarith
  have hz : law0 P (⋂ n, dyadicGrid P d n) = 0 := by
    have ha : ∀ᵐ ω ∂law0 P, ω ∉ ⋂ n, dyadicGrid P d n := by
      filter_upwards [hi, P.right_continuous origin] with ω he hr
      exact exit_detected P d ω hr he hd
    rw [ae_iff] at ha
    simpa only [not_not, ofPred_mem_eq] using ha
  rw [(dyadicGrid_anti P d).measure_iInter
    (fun n => (grid_meas P _ _).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩] at hz
  have hl : ENNReal.ofReal (1 / 2) ≤ ⨅ n, law0 P (dyadicGrid P d n) :=
    le_iInf (fun n => (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 (hm n))
  rw [hz] at hl
  exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (by norm_num))) hl

noncomputable def stepTime (d : ℝ≥0) (n : ℕ) : ℝ≥0 := d / ((n : ℝ≥0) + 1)

lemma stepTime_pos {d : ℝ≥0} (hd : 0 < d) (n : ℕ) : 0 < stepTime d n := by
  unfold stepTime
  positivity

lemma stepTime_tendsto (d : ℝ≥0) : Tendsto (stepTime d) atTop (𝓝 0) := by
  apply NNReal.tendsto_coe.mp
  have h := (tendsto_const_nhds (x := (d : ℝ))).mul
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa [stepTime, div_eq_mul_inv] using h

def holds (d : ℝ≥0) : Set Ω := {ω | ∀ t ∈ Ioo (0 : ℝ≥0) d, P.X t ω = origin}

lemma positive_hold (hi : ¬ P.instantaneousAtZero) :
    ∃ d : ℝ≥0, 0 < d ∧ 0 < (law0 P).real (holds P d) := by
  by_contra h
  have hn (n : ℕ) : ((law0 P) (holds P (stepTime 1 n))) = 0 := by
    apply (measureReal_eq_zero_iff (μ := law0 P)).mp
    exact le_antisymm
      (le_of_not_gt (fun hp => h ⟨_, stepTime_pos (by norm_num) n, hp⟩)) measureReal_nonneg
  have ha (n : ℕ) : ∀ᵐ ω ∂law0 P, ω ∉ holds P (stepTime 1 n) := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hn n
  apply hi
  filter_upwards [ae_all_iff.2 ha] with ω hω
  intro ε hε
  obtain ⟨n, hn'⟩ := ((tendsto_order.mp (stepTime_tendsto 1)).2 ε hε).exists
  have hnot := hω n
  unfold holds at hnot
  simp only [mem_ofPred_eq, not_forall] at hnot
  obtain ⟨t, ht, hx⟩ := hnot
  exact ⟨t, ⟨ht.1, ht.2.trans hn'⟩, hx⟩

lemma power_rate {p c : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 < c)
    (n : ℕ) (h : c ≤ p ^ n) : (n : ℝ) * (1 - p) ≤ 1 / c := by
  have haux (m : ℕ) : (m : ℝ) * (1 - p) * p ^ m ≤ 1 - p ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm : 0 ≤ p ^ m := pow_nonneg hp0 _
      have hp : p ^ (m + 1) ≤ p ^ m := by
        rw [pow_succ]
        simpa using mul_le_mul_of_nonneg_left hp1 hm
      calc
        _ = (m : ℝ) * (1 - p) * p ^ (m + 1) + (1 - p) * p ^ (m + 1) := by
          push_cast
          ring
        _ ≤ (m : ℝ) * (1 - p) * p ^ m + (1 - p) * p ^ m := by
          exact add_le_add (mul_le_mul_of_nonneg_left hp (by positivity))
            (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hp1))
        _ ≤ (1 - p ^ m) + (1 - p) * p ^ m := add_le_add_left ih _
        _ = _ := by rw [pow_succ]; ring
  apply (le_div_iff₀ hc).2
  calc
    _ ≤ (n : ℝ) * (1 - p) * p ^ n := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ 1 - p ^ n := haux n
    _ ≤ 1 := by linarith [pow_nonneg hp0 n]

-- A positive probability of holding gives the same lower bound on every grid survival probability.
lemma noninstant_bounded (hi : ¬ P.instantaneousAtZero) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ P.localGenerator, |p.2| ≤ C * ‖p.1‖ := by
  obtain ⟨d, hd, hold_pos⟩ := positive_hold P hi
  let c := (law0 P).real (holds P d)
  have hc : 0 < c := hold_pos
  let b : ℝ≥0 := d / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hbd : b < d := by
    dsimp [b]
    exact (div_lt_iff₀ (by norm_num : (0 : ℝ≥0) < 2)).2 (by simpa [mul_two] using lt_add_of_pos_right d hd)
  let t := stepTime b
  have ht (n : ℕ) : 0 < t n := stepTime_pos hb n
  have ht_mul (n : ℕ) : ((n : ℝ≥0) + 1) * t n = b := by
    exact mul_div_cancel₀ _ (by positivity)
  have hsmall : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨stepTime_tendsto b, Filter.Eventually.of_forall ht⟩
  have hgrid (n : ℕ) : c ≤ ((law0 P).real (atZero P (t n))) ^ (n + 1) := by
    rw [← gridProb]
    have hh : ∀ᵐ ω ∂law0 P, ω ∈ holds P d → ω ∈ grid P (t n) (n + 1) := by
      filter_upwards [P.starts_at origin] with ω hω hh
      apply (grid_mem P _ _ ω).2
      intro k hk
      by_cases hk0 : k = 0
      · subst k
        simpa using hω
      · apply hh
        refine ⟨mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hk0) (ht n), ?_⟩
        calc
          (k : ℝ≥0) * t n ≤ ((n : ℝ≥0) + 1) * t n := by
            apply mul_le_mul_of_nonneg_right _ (ht n).le
            exact_mod_cast hk
          _ = b := ht_mul n
          _ < d := hbd
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hh)
  have hrate (n : ℕ) : 1 - (law0 P).real (atZero P (t n)) ≤ (1 / (c * (b : ℝ))) * (t n : ℝ) := by
    have hs := stayBounds P (t n)
    have h := power_rate hs.1 hs.2 hc (n + 1) (hgrid n)
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have he : ((n + 1 : ℕ) : ℝ) * (t n : ℝ) = (b : ℝ) := by exact_mod_cast ht_mul n
    apply (mul_le_mul_iff_of_pos_left hn).1
    calc
      _ ≤ 1 / c := h
      _ = ((n + 1 : ℕ) : ℝ) * ((1 / (c * (b : ℝ))) * (t n : ℝ)) := by
        rw [mul_left_comm, he]
        have hb' : (b : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hb).ne'
        field_simp
  let C := 2 * (1 / (c * (b : ℝ)))
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  rintro ⟨f, r⟩ ⟨g, hg, rfl⟩
  let ev := ContinuousMap.evalCLM ℝ (M := ℝ) origin
  have hlim : Tendsto (fun n : ℕ =>
      |(t n : ℝ)⁻¹ * (P.T (t n) f origin - f origin)|) atTop (𝓝 |g origin|) := by
    simpa only [Function.comp_def, ev, ContinuousMap.evalCLM_apply,
      ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul] using
      (continuous_abs.continuousAt.tendsto.comp
        (ev.continuous.continuousAt.tendsto.comp (hg.comp hsmall)))
  refine le_of_tendsto hlim (Filter.Eventually.of_forall fun n => ?_)
  have ht' : (0 : ℝ) < (t n : ℝ) := NNReal.coe_pos.mpr (ht n)
  have hr := (marginalEstimate P (t n) f).trans
    (mul_le_mul_of_nonneg_left (hrate n) (by positivity : 0 ≤ 2 * ‖f‖))
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr ht'.le)]
  calc
    _ ≤ (t n : ℝ)⁻¹ * ((2 * ‖f‖) * ((1 / (c * (b : ℝ))) * (t n : ℝ))) :=
      mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr ht'.le)
    _ = C * ‖f‖ := by
      dsimp [C]
      field_simp

end OMA.FellerDetection

open OMA.FellerDetection

theorem OMA.solution : type_of% @OMA.S_mo_426390.main := by
  refine ⟨fun graph => ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ graph, |p.2| ≤ C * ‖p.1‖, ?_⟩
  intro Ω _ P
  constructor
  · intro hu
    by_contra hi
    exact hu (noninstant_bounded P hi)
  · rintro hi ⟨C, hC, hb⟩
    exact bounded_not_instant_of_marginals P C hC (marginalBound P C hC hb) hi
