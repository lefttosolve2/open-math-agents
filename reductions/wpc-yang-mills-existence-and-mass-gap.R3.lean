import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap

-- Reduction wpc-yang-mills-existence-and-mass-gap.R3
-- Credit: @jangsa

/-!
# From sparse bounds on mixed Euclidean correlations to a spectral gap

The second forward difference at integer lags kills the stationary part.
This choice of filter and the use of a full-support phase mixture follow
the plan of @MedAmineMahmoud in LTS note #2365588.

The proof needs no phase atom, no lower bound on its weight, and no bound
uniform in the choice of probes except for a single positive exponent.
Even the subsequences can depend on the probe. A violation at a single
phase produces a continuous positive excess that grows relative to the
proposed bound at every subsequent lag.

Both the construction with the stated spectral identifications and the
infrared estimate on mixed correlations remain open. This is a sufficient
criterion. In particular the mixed estimate is asked for a whole class of
theories, and is not inferred from the ultraviolet asymptotic.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R3

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Filter Set
open scoped Topology

/-- Construct the continuum theory together with a total set of states seen by
two Euclidean blocks. Move only the second block forward. On each such probe
require nonnegative, log-convex second differences in each phase, and identify
the selected one with the filtered spectral moment. No decay rate is imposed. -/
def H1 : Prop :=
  ∀ g : GaugeGroup, g.IsSimple →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
    ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
      HasTranslationStressTensor T ∧ T.centeredTrace ≠ 0 ∧
      (∀ (k : ℕ) (a : Fin k → T.Tag) (x : Points k), x ∈ WilsonFamily.separated k →
        ∀ z : Spacetime, T.correlation none a (WithLp.toLp 2 fun i => x i + z) =
          T.correlation none a x) ∧
      Dense (↑(Submodule.span ℂ {ψ : T.H.carrier |
        ∃ (k : ℕ) (a : Fin (k+k) → T.Tag) (x : Points (k+k)) (c : ℂ),
          let u : ℕ → Points (k+k) := fun n => WithLp.toLp 2 fun i =>
            if i.val < k then x i else x i + EuclideanSpace.single timeAxis (n : ℝ)
          (∀ n, u n ∈ WilsonFamily.separated (k+k)) ∧
          let f := fun n i => (c * T.correlation (some i) a (u n)).re
          let D := fun (n : ℕ) i => f n i - 2 * f (n+1) i + f (n+2) i
          (∀ n i, 0 ≤ D n i) ∧
          (∀ n i, D (n+1) i ^ 2 ≤ D n i * D (n+2) i) ∧
          ∀ n, D n T.selected =
            ∫ p in {p | 0 < time p}, (1 - Real.exp (-time p)) ^ 2 * Real.exp (-time p) ^ n
              ∂T.theory.energyMomentum.diagonal ψ}) : Set T.H.carrier)

/-- Bound the unselected Euclidean second difference at arbitrarily large integer
lags for each positive probe. Only the exponent is shared between probes.
This is a sufficient uniformity requirement on the class of theories below. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    T.centeredTrace ≠ 0 →
    (∀ (k : ℕ) (a : Fin k → T.Tag) (x : Points k), x ∈ WilsonFamily.separated k →
      ∀ z : Spacetime, T.correlation none a (WithLp.toLp 2 fun i => x i + z) =
        T.correlation none a x) →
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (k : ℕ) (a : Fin (k+k) → T.Tag) (x : Points (k+k)) (c : ℂ),
        let u : ℕ → Points (k+k) := fun n => WithLp.toLp 2 fun i =>
          if i.val < k then x i else x i + EuclideanSpace.single timeAxis (n : ℝ)
        (∀ n, u n ∈ WilsonFamily.separated (k+k)) →
        let f := fun n i => (c * T.correlation i a (u n)).re
        let D := fun (n : ℕ) i => f n i - 2 * f (n+1) i + f (n+2) i
        (∀ n i, 0 ≤ D n (some i)) →
        (∀ n i, D (n+1) (some i) ^ 2 ≤ D n (some i) * D (n+2) (some i)) →
        ∃ A : ℝ, ∃ᶠ n : ℕ in atTop, D n none ≤ A * Real.exp (-δ) ^ n

/-- A positive excess over ratio r propagates at least geometrically.
No division by a possibly vanishing term is needed. -/
lemma excess_step {a b c r : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hl : b ^ 2 ≤ a * c) (hr : 0 < r) :
    r * max 0 (b - r * a) ≤ max 0 (c - r * b) := by
  rw [mul_max_of_nonneg _ _ hr.le, mul_zero]
  apply max_le_max le_rfl
  rcases ha.eq_or_lt with hz | hp
  · rw [← hz, zero_mul] at hl
    have hb : b = 0 := by nlinarith
    simp [← hz, hb, hc]
  · apply le_of_mul_le_mul_left _ hp
    nlinarith [sq_nonneg (b - r * a)]

/-- On a compact space of phases with a full-support measure, a common rate for
the average of continuous nonnegative log-convex sequences controls every phase.
The average needs the upper bound only along an unbounded sequence of lags. -/
lemma phase_bound {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (D : ℕ → X → ℝ) (hc : ∀ n, Continuous (D n)) (hn : ∀ n x, 0 ≤ D n x)
    (hl : ∀ n x, D (n+1) x ^ 2 ≤ D n x * D (n+2) x)
    {q : ℝ} (hq : 0 < q)
    (he : ∃ A : ℝ, ∃ᶠ n : ℕ in atTop, (∫ x, D n x ∂μ) ≤ A * q ^ n)
    (x : X) (n : ℕ) : D n x ≤ D 0 x * q ^ n := by
  obtain ⟨A, hA⟩ := he
  have step : ∀ k : ℕ, D (k+1) x ≤ q * D k x := by
    intro k
    by_contra! ht
    have hp : 0 < D k x := by
      rcases (hn k x).eq_or_lt with hz | hp
      · have h := hl k x
        rw [← hz, zero_mul] at h
        rw [← hz, mul_zero] at ht
        exact False.elim ((sq_pos_of_pos ht).not_ge h)
      · exact hp
    obtain ⟨r, hqr, hrx⟩ := exists_between ((lt_div_iff₀ hp).mpr ht)
    have hr := hq.trans hqr
    let F (j : ℕ) (y : X) := max 0 (D (j+1) y - r * D j y)
    have cont : Continuous (F k) :=
      continuous_const.max ((hc _).sub (continuous_const.mul (hc _)))
    have fi : Integrable (F k) μ := cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have pos : 0 < ∫ y, F k y ∂μ := by
      apply integral_pos_of_integrable_nonneg_nonzero (x := x) cont fi (fun y => le_max_left _ _)
      exact (lt_max_of_lt_right (sub_pos.mpr ((lt_div_iff₀ hp).mp hrx))).ne'
    have grow (m : ℕ) (y : X) : F k y * r ^ m ≤ F (k + m) y := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', ← mul_assoc, mul_comm (F k y), mul_assoc]
        exact (mul_le_mul_of_nonneg_left ih hr.le).trans
          (excess_step (hn (k+m) y) (hn (k+m+2) y) (hl (k+m) y) hr)
    have low (m : ℕ) :
        (∫ y, F k y ∂μ) * r ^ m ≤ ∫ y, D (k+m+1) y ∂μ := by
      rw [← integral_mul_const]
      apply integral_mono (fi.mul_const _) ((hc _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      intro y
      exact (grow m y).trans (max_le (hn _ y)
        (sub_le_self _ (mul_nonneg hr.le (hn _ y))))
    have freq : ∃ᶠ m : ℕ in atTop, (∫ y, D (k+m+1) y ∂μ) ≤ A * q ^ (k+m+1) := by
      apply frequently_atTop.mpr
      intro a
      obtain ⟨b, hb, h⟩ := frequently_atTop.mp hA (k+a+1)
      refine ⟨b-(k+1), by omega, ?_⟩
      rwa [show k+(b-(k+1))+1 = b by omega]
    have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hq.le hr.le)
      ((div_lt_one hr).mpr hqr)).const_mul (A * q ^ (k+1))
    rw [mul_zero] at lim
    apply pos.not_ge
    apply ge_of_tendsto_of_frequently lim
    refine freq.mono fun m hm => ?_
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hr m), mul_assoc, ← pow_add,
      show k+1+m = k+m+1 by omega]
    exact (low m).trans hm
  induction n with
  | zero => simp
  | succ n ih =>
    calc D (n+1) x ≤ q * D n x := step n
         _ ≤ q * (D 0 x * q ^ n) := mul_le_mul_of_nonneg_left ih hq.le
         _ = D 0 x * q ^ (n+1) := by rw [pow_succ]; ring

/-- Taking the two forward differences commutes with the phase average.
The compact character space gives integrability at each of the three lags. -/
lemma mixed_difference {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hr : T.Reconstructed) {m : ℕ} (a : Fin m → T.Tag) (u : ℕ → Points m)
    (hu : ∀ n, u n ∈ WilsonFamily.separated m) (c : ℂ) :
    let f := fun n i => (c * T.correlation i a (u n)).re
    let D := fun (n : ℕ) i => f n i - 2 * f (n+1) i + f (n+2) i
    (∀ n, Continuous fun i => D n (some i)) ∧
    ∀ n, (∫ i, D n (some i) ∂T.phaseMeasure) = D n none := by
  let _ := hr.normalized
  let f := fun n i => (c * T.correlation i a (u n)).re
  have hc (n : ℕ) : Continuous fun i => c * T.correlation (some i) a (u n) :=
    continuous_const.mul (hr.characterContinuity a (u n) (hu n))
  have hreal (n : ℕ) : Continuous fun i => f n (some i) :=
    Complex.continuous_re.comp (hc n)
  have hi (n : ℕ) : Integrable (fun i => f n (some i)) T.phaseMeasure :=
    (hreal n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq (n : ℕ) : (∫ i, f n (some i) ∂T.phaseMeasure) = f n none := by
    have hi' : Integrable (fun i => c * T.correlation (some i) a (u n)) T.phaseMeasure :=
      (hc n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine (integral_re hi').trans ?_
    rw [integral_const_mul, hr.mixture a (u n) (hu n)]
    rfl
  constructor
  · intro n
    exact ((hreal n).sub (continuous_const.mul (hreal (n+1)))).add (hreal (n+2))
  · intro n
    change (∫ i, f n (some i) - 2 * f (n+1) (some i) + f (n+2) (some i) ∂T.phaseMeasure) =
      f n none - 2 * f (n+1) none + f (n+2) none
    have hi2 := (hi (n+1)).const_mul 2
    have hi12 : Integrable (fun i => f n (some i) - 2 * f (n+1) (some i)) T.phaseMeasure :=
      (hi n).sub hi2
    rw [integral_add hi12 (hi (n+2)), integral_sub (hi n) hi2,
        integral_const_mul, heq, heq, heq]

lemma measurable_time : Measurable time :=
  (EuclideanSpace.proj (𝕜 := ℝ) timeAxis).continuous.measurable

lemma band_measurable (b : ℝ) : MeasurableSet {p | 0 < time p ∧ time p < b} :=
  (measurableSet_lt measurable_const measurable_time).inter
    (measurableSet_lt measurable_time measurable_const)

lemma filter_integrable (μ : Measure Spacetime) [IsFiniteMeasure μ] (n : ℕ) :
    IntegrableOn (fun p => (1 - Real.exp (-time p)) ^ 2 * Real.exp (-time p) ^ n)
      {p | 0 < time p} μ := by
  have hm : Measurable (fun p => Real.exp (-time p)) :=
    Real.measurable_exp.comp measurable_time.neg
  apply (integrable_const (1 : ℝ)).mono' ((measurable_const.sub hm).pow_const 2 |>.mul
    (hm.pow_const n)).aestronglyMeasurable
  apply (ae_restrict_iff' (measurableSet_lt measurable_const measurable_time)).2
  refine Eventually.of_forall fun p hp => ?_
  have hx := Real.exp_pos (-time p)
  have hu : Real.exp (-time p) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp.le)
  change ‖(1 - Real.exp (-time p)) ^ 2 * Real.exp (-time p) ^ n‖ ≤ (1 : ℝ)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hx.le n))]
  exact mul_le_one₀ (pow_le_one₀ (sub_nonneg.mpr hu) (sub_le_self _ hx.le))
    (by positivity) (pow_le_one₀ hx.le hu)

/-- A positive amount of mass on [a,b] would force a lower bound at every lag.
The prefactor suppresses the vacuum but stays positive away from zero. -/
lemma band_lower (μ : Measure Spacetime) [IsFiniteMeasure μ] {a b : ℝ}
    (ha : 0 < a) (n : ℕ) :
    μ.real {p | a ≤ time p ∧ time p ≤ b} * (1 - Real.exp (-a)) ^ 2 *
        Real.exp (-b) ^ n ≤
      ∫ p in {p | 0 < time p}, (1 - Real.exp (-time p)) ^ 2 * Real.exp (-time p) ^ n ∂μ := by
  let S := {p | a ≤ time p ∧ time p ≤ b}
  have hs : MeasurableSet S := (measurableSet_le measurable_const measurable_time).inter
    (measurableSet_le measurable_time measurable_const)
  have hsub : S ⊆ {p | 0 < time p} := fun _ hp => ha.trans_le hp.1
  have hi := filter_integrable μ n
  rw [mul_assoc, ← smul_eq_mul, ← setIntegral_const]
  refine le_trans ?_ (setIntegral_mono_set hi
    (Eventually.of_forall fun _ => by dsimp; positivity) (Eventually.of_forall hsub))
  apply setIntegral_mono_on (integrableOn_const (by finiteness)) (hi.mono_set hsub) hs
  intro p hp
  exact mul_le_mul
    (pow_le_pow_left₀ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha.le)))
      (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hp.1)) _) _)
    (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (neg_le_neg hp.2)) _)
    (by positivity) (sq_nonneg _)

/-- A single rate suffices, even along a subsequence depending on the measure. -/
lemma filtered_support (μ : Measure Spacetime) [IsFiniteMeasure μ] (δ : ℝ)
    (h : ∃ A : ℝ, ∃ᶠ n : ℕ in atTop,
      (∫ p in {p | 0 < time p}, (1 - Real.exp (-time p)) ^ 2 * Real.exp (-time p) ^ n ∂μ)
        ≤ A * Real.exp (-δ) ^ n) :
    μ {p | 0 < time p ∧ time p < δ} = 0 := by
  obtain ⟨A,hA⟩ := h
  have compact_null : ∀ a b : ℝ, 0 < a → b < δ → μ {p | a ≤ time p ∧ time p ≤ b} = 0 := by
    intro a b ha hb
    have decay := tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (Real.exp_pos (-δ)).le (Real.exp_pos (-b)).le)
      ((div_lt_one (Real.exp_pos _)).mpr (Real.exp_lt_exp.mpr (neg_lt_neg hb)))
    have limit := decay.const_mul A
    rw [mul_zero] at limit
    have hle : μ.real {p | a ≤ time p ∧ time p ≤ b} * (1 - Real.exp (-a)) ^ 2 ≤ 0 := by
      apply ge_of_tendsto_of_frequently limit
      refine hA.mono fun n hn => ?_
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      exact (band_lower μ ha n).trans hn
    have hpos : 0 < 1 - Real.exp (-a) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
    apply (measureReal_eq_zero_iff (by finiteness)).mp
    exact le_antisymm (nonpos_of_mul_nonpos_left hle (pow_pos hpos 2)) measureReal_nonneg
  let S (k : ℕ) := {p | 1 / ((k:ℝ)+1) ≤ time p ∧ time p ≤ δ - 1 / ((k:ℝ)+1)}
  have hz : μ (⋃ k, S k) = 0 :=
    measure_iUnion_null fun k => compact_null _ _ (by positivity) (sub_lt_self _ (by positivity))
  refine measure_mono_null ?_ hz
  intro p hp
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (lt_min hp.1 (sub_pos.mpr hp.2))
  exact mem_iUnion.mpr ⟨k,(lt_min_iff.mp hk).1.le,le_sub_comm.mpr (lt_min_iff.mp hk).2.le⟩

/-- A continuous linear map that kills a total set is zero. -/
lemma total_projection {H : YangMills.HilbertSpace} (P : H.Operator) (V : Set H.carrier)
    (hd : Dense (↑(Submodule.span ℂ V) : Set H.carrier)) (hv : ∀ v ∈ V, P v = 0) :
    P = 0 := by
  have hsub : Submodule.span ℂ V ≤ LinearMap.ker P.toLinearMap :=
    Submodule.span_le.mpr fun v h => hv v h
  have closed : IsClosed {v | P v = 0} := isClosed_eq P.continuous continuous_const
  ext v
  exact closure_minimal (show (↑(Submodule.span ℂ V) : Set H.carrier) ⊆ {v | P v = 0} from
    fun _ h => hsub h) closed (hd v)

/-- Diagonal vanishing on individual vectors suffices by orthogonality. -/
lemma gap_of_total {H : YangMills.HilbertSpace} {L : FieldLabels} (W : WightmanTheory H L)
    (δ : ℝ) {V : Set H.carrier} (hd : Dense (↑(Submodule.span ℂ V) : Set H.carrier))
    (decay : ∀ ψ ∈ V, ∃ A : ℝ, ∃ᶠ n : ℕ in atTop,
      (∫ p in {p | 0 < time p}, (1 - Real.exp (-time p)) ^ 2 * Real.exp (-time p) ^ n
        ∂W.energyMomentum.diagonal ψ) ≤ A * Real.exp (-δ) ^ n) :
    W.energyMomentum.projection {p | 0 < time p ∧ time p < δ} = 0 := by
  let S := {p | 0 < time p ∧ time p < δ}
  let P := W.energyMomentum.projection S
  have hs : MeasurableSet S := band_measurable δ
  have adj : P.adjoint = P := W.energyMomentum.selfAdjoint hs
  have idem : P.comp P = P := (W.energyMomentum.intersection hs hs).trans (by rw [inter_self])
  apply total_projection P V hd
  intro ψ hψ
  have hz : W.energyMomentum.diagonal ψ S = 0 := filtered_support _ δ (decay ψ hψ)
  have hp : P (P ψ) = P ψ := DFunLike.congr_fun idem ψ
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [← ContinuousLinearMap.adjoint_inner_right, adj, hp]
  exact (W.energyMomentum.diagonalIdentity hs ψ).symm.trans
    (by simp only [Measure.real, hz, ENNReal.toReal_zero, Complex.ofReal_zero])

-- Adapted from Efim S. Markov's YMVacuumCollapseProof. Use countable subadditivity
-- for the diagonal measure in place of disjoint spectral shells.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3.R1.H1.lean#L78-L88 (via LTS Wiki)
lemma diag_apply_eq_zero_of_proj {H : YangMills.HilbertSpace} {L : FieldLabels}
    (W : WightmanTheory H L) (ψ : H.carrier) {S : Set Spacetime} (hmeas : MeasurableSet S)
    (hproj : W.energyMomentum.projection S = 0) :
    W.energyMomentum.diagonal ψ S = 0 := by
  have hid := W.energyMomentum.diagonalIdentity hmeas ψ
  rw [hproj, zero_apply, inner_zero_right] at hid
  have hreal : (W.energyMomentum.diagonal ψ).real S = 0 := Complex.ofReal_eq_zero.mp hid
  rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal
  rcases hreal with h0 | htop
  · exact h0
  · exact absurd htop (measure_ne_top (W.energyMomentum.diagonal ψ) S)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3.R1.H1.lean#L90-L125 (via LTS Wiki)
lemma diag_compl_zero_eq_zero {H : YangMills.HilbertSpace} {L : FieldLabels}
    (W : WightmanTheory H L) (hw0 : W.W0) (ψ : H.carrier)
    (hband : ∀ m : ℕ, W.energyMomentum.projection {p | 0 < time p ∧ time p < (m : ℝ) + 1} = 0) :
    (W.energyMomentum.diagonal ψ) ({0}ᶜ) = 0 := by
  have hcont : Continuous time := (EuclideanSpace.proj timeAxis).continuous
  have hsub : ({0} : Set Spacetime)ᶜ ⊆ forwardConeᶜ ∪ {p | 0 < time p} := by
    intro p hp
    simp only [mem_compl_iff, mem_singleton_iff, mem_union, forwardCone, mem_ofPred_eq] at hp ⊢
    by_cases hgt : 0 < time p
    · exact Or.inr hgt
    · left
      push Not at hgt
      by_cases hlt : time p < 0
      · have hnorm : 0 ≤ ‖spatial p‖ := norm_nonneg _
        linarith
      · have htime0 : time p = 0 := le_antisymm hgt (not_lt.mp hlt)
        have hsp_ne : spatial p ≠ 0 := by
          intro hsp0
          apply hp
          ext i
          fin_cases i
          · exact congr_fun (congr_arg WithLp.ofLp hsp0) 0
          · exact congr_fun (congr_arg WithLp.ofLp hsp0) 1
          · exact congr_fun (congr_arg WithLp.ofLp hsp0) 2
          · exact htime0
        have hsp_pos : 0 < ‖spatial p‖ := norm_pos_iff.mpr hsp_ne
        linarith
  have hmeas_fc : MeasurableSet forwardConeᶜ := by
    dsimp [forwardCone]
    have hsp_cont : Continuous spatial := by unfold spatial; fun_prop
    exact (isClosed_le (continuous_norm.comp hsp_cont) hcont).isOpen_compl.measurableSet
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · exact diag_apply_eq_zero_of_proj W ψ hmeas_fc hw0.positiveEnergy
  · refine measure_mono_null (t := ⋃ m : ℕ, {p | 0 < time p ∧ time p < (m : ℝ) + 1})
      ?_ (measure_iUnion_null fun m => diag_apply_eq_zero_of_proj W ψ
        ((measurableSet_lt measurable_const hcont.measurable).inter
          (measurableSet_lt hcont.measurable measurable_const)) (hband m))
    intro p hp
    exact mem_iUnion.mpr ⟨⌊time p⌋₊, hp, Nat.lt_floor_add_one _⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3.R1.H1.lean#L127-L161 (via LTS Wiki)
lemma state_eq_scalar_vacuum {H : YangMills.HilbertSpace} {L : FieldLabels}
    (W : WightmanTheory H L) (hw0 : W.W0)
    (hband : ∀ m : ℕ, W.energyMomentum.projection {p | 0 < time p ∧ time p < (m : ℝ) + 1} = 0)
    (ψ : H.carrier) :
    ∃ scalar : ℂ, scalar • W.fields.vacuum.1 = ψ := by
  have hzero := diag_compl_zero_eq_zero W hw0 ψ hband
  apply hw0.uniqueVacuum
  intro x
  let μ := W.energyMomentum.diagonal ψ
  have hint : ∀ y, Integrable (fun p : Spacetime =>
      Complex.exp ((inner ℝ p y : ℂ) * Complex.I)) μ := fun y =>
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun p => by
      have := Complex.norm_exp_ofReal_mul_I (inner ℝ p y)
      linarith)
  have hchar : charFun μ x = charFun μ 0 := by
    rw [charFun_apply, charFun_apply,
        ← integral_add_compl (measurableSet_singleton 0) (hint x),
        ← integral_add_compl (measurableSet_singleton 0) (hint 0)]
    have hz1 : ∫ p in ({0} : Set Spacetime)ᶜ, Complex.exp ((inner ℝ p x : ℂ) * Complex.I) ∂μ = 0 := by
      rw [Measure.restrict_eq_zero.mpr hzero, integral_zero_measure]
    have hz2 : ∫ p in ({0} : Set Spacetime)ᶜ, Complex.exp ((inner ℝ p 0 : ℂ) * Complex.I) ∂μ = 0 := by
      rw [Measure.restrict_eq_zero.mpr hzero, integral_zero_measure]
    rw [hz1, hz2, add_zero, add_zero]
    simp
  have hinner : inner ℂ ψ (W.translations.operator x ψ) = inner ℂ ψ ψ := by
    rw [← hw0.spectralRepresentation ψ x, hchar,
        hw0.spectralRepresentation ψ 0, W.translations.identity,
        ContinuousLinearMap.id_apply]
  have hsub0 : W.translations.operator x ψ - ψ = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right,
        ← inner_conj_symm (W.translations.operator x ψ) ψ, hinner, inner_self_eq_norm_sq_to_K,
        W.translations.unitary x ψ]
    simp
  exact sub_eq_zero.mp hsub0

/-- A nonzero centered trace forces some bounded positive energy band to be occupied.
If the state space collapsed to the vacuum line, centering would make every smearing
of the trace vanish on that line, contradicting faithfulness. -/
lemma excitation_of_trace {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    {order : ℕ → ℕ} (h : T.Properties order) (hne : T.centeredTrace ≠ 0) :
    ∃ m : ℕ, T.theory.energyMomentum.projection
      {p | 0 < time p ∧ time p < (m : ℝ) + 1} ≠ 0 := by
  by_contra! hband
  have collapse := state_eq_scalar_vacuum T.theory h.reconstruction.wightman.w0 hband
  have hlabel : T.toLabel 4 T.centeredTrace ≠ 0 := by
    intro hz
    exact hne (h.reconstruction.injective 4 (hz.trans (map_zero _).symm))
  obtain ⟨f, hf⟩ := h.reconstruction.faithful _ hlabel
  let A := T.theory.fields.field (T.toLabel 4 T.centeredTrace) f
  let Ω := T.theory.fields.vacuum
  have kill : A Ω = 0 := by
    obtain ⟨c, hc⟩ := collapse (A Ω).1
    apply Subtype.ext
    change (A Ω).1 = 0
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    calc
      inner ℂ (A Ω).1 (A Ω).1 = inner ℂ (c • Ω.1) (A Ω).1 := by rw [hc]
      _ = 0 := (inner_smul_left _ _ _).trans (by rw [show inner ℂ Ω.1 (A Ω).1 = 0 from
        h.nonfree.centered f, mul_zero])
  apply hf
  change A = 0
  refine LinearMap.ext fun ψ => ?_
  obtain ⟨c, hc⟩ := collapse ψ.1
  have heq : c • Ω = ψ := Subtype.ext hc
  rw [← heq, map_smul, kill, smul_zero, LinearMap.zero_apply]

theorem main : H1 → H2 → type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  intro hbuild hbound g hg
  obtain ⟨C, hC, order, hord, T, ht, hcurv, hstress, hne, hinv, hd⟩ := hbuild g hg
  obtain ⟨δ, hδ, hdec⟩ := hbound g C order T hg hC hord ht hcurv hstress hne hinv
  obtain ⟨m, hm⟩ := excitation_of_trace T ht hne
  refine ⟨C, hC, order, hord, T, ht, hcurv, hstress, δ, (m : ℝ)+1, hδ, by positivity, ?_, hm⟩
  apply gap_of_total T.theory δ hd
  rintro ψ ⟨k, a, x, c, hu, hn, hl, heq⟩
  let u : ℕ → Points (k+k) := fun n => WithLp.toLp 2 fun i =>
    if i.val < k then x i else x i + EuclideanSpace.single timeAxis (n : ℝ)
  let f := fun n i => (c * T.correlation i a (u n)).re
  let D := fun (n : ℕ) i => f n i - 2 * f (n+1) i + f (n+2) i
  let _ := ht.reconstruction.normalized
  let _ := ht.reconstruction.fullSupport
  obtain ⟨hc, havg⟩ := mixed_difference T ht.reconstruction a u hu c
  obtain ⟨A, hA⟩ := hdec k a x c hu hn hl
  have hb : ∃ B : ℝ, ∃ᶠ n : ℕ in atTop,
      (∫ i, D n (some i) ∂T.phaseMeasure) ≤ B * Real.exp (-δ) ^ n := by
    refine ⟨A, hA.mono fun n h => ?_⟩
    exact (havg n).le.trans h
  refine ⟨D 0 (some T.selected), (Eventually.of_forall fun n => ?_).frequently⟩
  exact (heq n).symm.le.trans (phase_bound T.phaseMeasure (fun j i => D j (some i))
    hc hn hl (Real.exp_pos _) hb T.selected n)

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R3
