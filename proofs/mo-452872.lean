import OMAStatements.S_mo_452872

-- Problem: Regularity of solutions to an integral ODE
-- Upstream: formal-conjectures statements/mo-452872.lean:0 (declaration OMA.S_mo_452872.main)
-- Credit: @Lzum1Guce (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo_452872

open MeasureTheory Filter Topology Set
open scoped ContDiff NNReal
open OMA.S_mo_452872

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Section 1: Geometry and translation-invariant measure on the torus -/

private def proj (d : ℕ) : E d →+ Torus d where
  toFun z i := (z i : AddCircle (1 : ℝ))
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

private lemma continuous_proj (d : ℕ) : Continuous (proj d) := by
  refine continuous_pi fun i => ?_
  exact (QuotientAddGroup.continuous_mk).comp (EuclideanSpace.proj i).continuous

private lemma proj_surjective (d : ℕ) : Function.Surjective (proj d) := by
  intro x
  choose r hr using fun i => QuotientAddGroup.mk_surjective (x i)
  refine ⟨WithLp.toLp 2 r, ?_⟩
  ext i
  exact hr i

private lemma proj_cube_surjective (d : ℕ) :
    proj d '' {z : E d | ∀ i, z i ∈ Icc (0 : ℝ) 1} = univ := by
  ext x
  simp only [mem_image, mem_univ, iff_true]
  choose r hr using fun i => QuotientAddGroup.mk_surjective (x i)
  let r' : Fin d → ℝ := fun i => r i - ⌊r i⌋
  refine ⟨WithLp.toLp 2 r', fun i => ?_, ?_⟩
  · constructor
    · exact Int.fract_nonneg (r i)
    · exact le_of_lt (Int.fract_lt_one (r i))
  · ext i
    change ((r i - (⌊r i⌋ : ℝ) : ℝ) : AddCircle (1 : ℝ)) = x i
    have hsub : ((r i - (⌊r i⌋ : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (r i : AddCircle (1 : ℝ)) := by
      rw [QuotientAddGroup.eq_iff_sub_mem]
      have h1 : (r i - (⌊r i⌋ : ℝ)) - r i = (-⌊r i⌋ : ℤ) • (1 : ℝ) := by simp
      rw [h1]
      exact AddSubgroup.zsmul_mem_zmultiples (1 : ℝ) (-⌊r i⌋)
    exact hsub.trans (hr i)

private lemma isCompact_unitCube (d : ℕ) :
    IsCompact {z : E d | ∀ i, z i ∈ Icc (0 : ℝ) 1} := by
  have hpi : IsCompact (Set.univ.pi fun _ : Fin d => Icc (0 : ℝ) 1) :=
    isCompact_univ_pi (fun _ : Fin d => isCompact_Icc (a := (0 : ℝ)) (b := 1))
  have heq : {z : E d | ∀ i, z i ∈ Icc (0 : ℝ) 1} =
      (EuclideanSpace.equiv (Fin d) ℝ).symm '' (Set.univ.pi fun _ : Fin d => Icc (0 : ℝ) 1) := by
    ext z
    constructor
    · intro hz
      exact ⟨z.ofLp, fun i _ => hz i, rfl⟩
    · rintro ⟨x, hx, rfl⟩ i
      exact hx i (mem_univ i)
  rw [heq]
  exact hpi.image (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous

private lemma continuous_of_comp_proj {d : ℕ} {Y : Type*} [TopologicalSpace Y]
    {f : Torus d → Y} (hf : Continuous (fun x : E d => f (proj d x))) :
    Continuous f := by
  rw [continuous_iff_isClosed]
  intro s hs
  have hK : IsCompact ((fun x : E d => f (proj d x)) ⁻¹' s ∩
      {z : E d | ∀ i, z i ∈ Icc (0 : ℝ) 1}) :=
    (isCompact_unitCube d).inter_left (hs.preimage hf)
  have himg : f ⁻¹' s = proj d '' ((fun x : E d => f (proj d x)) ⁻¹' s ∩
      {z : E d | ∀ i, z i ∈ Icc (0 : ℝ) 1}) := by
    ext x
    constructor
    · intro hx
      have : x ∈ proj d '' {z : E d | ∀ i, z i ∈ Icc (0 : ℝ) 1} := by
        rw [proj_cube_surjective]; trivial
      rcases this with ⟨z, hz, rfl⟩
      exact ⟨z, ⟨hx, hz⟩, rfl⟩
    · rintro ⟨z, ⟨hz, _⟩, rfl⟩
      exact hz
  rw [himg]
  exact (hK.image (continuous_proj d)).isClosed

private lemma measurePreserving_add_left_torus (d : ℕ) (x : Torus d) :
    MeasurePreserving (fun z : Torus d => x + z) volume volume := by
  change MeasurePreserving (fun z : Fin d → AddCircle (1 : ℝ) => fun i => x i + z i)
    (Measure.pi fun _ => volume) (Measure.pi fun _ => volume)
  exact MeasureTheory.measurePreserving_pi _ _ (fun i =>
    MeasureTheory.measurePreserving_add_left (volume : Measure (AddCircle (1 : ℝ))) (x i))

private lemma isClosed_interactionBall (d : ℕ) (ε : ℝ) (x : Torus d) :
    IsClosed (interactionBall d ε x) := by
  unfold interactionBall
  refine isClosed_le ?_ continuous_const
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).dist continuous_const).pow 2

private lemma measurableSet_interactionBall (d : ℕ) (ε : ℝ) (x : Torus d) :
    MeasurableSet (interactionBall d ε x) :=
  (isClosed_interactionBall d ε x).measurableSet

private noncomputable def ballMeasure (d : ℕ) (ε : ℝ) : Measure (Torus d) :=
  (volume : Measure (Torus d)).restrict (interactionBall d ε 0)

private instance instIsFiniteMeasureBall (d : ℕ) (ε : ℝ) :
    IsFiniteMeasure (ballMeasure d ε) := by
  unfold ballMeasure
  infer_instance

private lemma preimage_add_left_interactionBall (d : ℕ) (ε : ℝ) (x : Torus d) :
    (fun z : Torus d => x + z) ⁻¹' interactionBall d ε x = interactionBall d ε 0 := by
  ext z
  change (∑ i : Fin d, (dist (x i + z i) (x i)) ^ 2 ≤ ε ^ 2) ↔
    (∑ i : Fin d, (dist (z i) 0) ^ 2 ≤ ε ^ 2)
  have hterm : ∀ i : Fin d, dist (x i + z i) (x i) = dist (z i) 0 := fun i => by
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, sub_zero]
  simp only [hterm]

private lemma setIntegral_interactionBall (d : ℕ) (ε : ℝ) (x : Torus d) (f : Torus d → ℝ) :
    ∫ y in interactionBall d ε x, f y = ∫ z, f (x + z) ∂(ballMeasure d ε) := by
  have h1 := (measurePreserving_add_left_torus d x).setIntegral_preimage_emb
    (Homeomorph.addLeft x).toMeasurableEquiv.measurableEmbedding f (interactionBall d ε x)
  rw [preimage_add_left_interactionBall d ε x] at h1
  exact h1.symm

/-! ### Section 2: General analytic utilities (clamping, continuity, Gronwall, fixed point) -/

private def clampT {T : ℝ} (hT : 0 ≤ T) (s : ℝ) : Icc (0 : ℝ) T :=
  ⟨min (max s 0) T, le_min (le_max_right s 0) hT, min_le_right _ _⟩

private lemma continuous_clampT {T : ℝ} (hT : 0 ≤ T) : Continuous (clampT hT) := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_id.max continuous_const).min continuous_const

private lemma clampT_of_mem {T : ℝ} (hT : 0 ≤ T) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    (clampT hT s : ℝ) = s := by
  simp [clampT, max_eq_left hs.1, min_eq_left hs.2]

private lemma clampT_val {T : ℝ} (hT : 0 ≤ T) (t : Icc (0 : ℝ) T) :
    clampT hT t.1 = t := by
  ext
  exact clampT_of_mem hT t.2

private lemma continuous_integral_param {P Z V : Type*}
    [MetricSpace P] [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {μ : Measure Z} [IsFiniteMeasure μ]
    {H : P × Z → V} (hH : Continuous H) :
    Continuous (fun p : P => ∫ z, H (p, z) ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [Metric.continuousAt_iff]
  intro η hη
  by_cases hμ : μ.real univ = 0
  · refine ⟨1, zero_lt_one, fun p _ => ?_⟩
    have hμ0 : μ = 0 := by
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hμ
      rcases hμ with h0 | htop
      · exact Measure.measure_univ_eq_zero.mp h0
      · exact absurd htop (measure_ne_top μ univ)
    simp [hμ0, hη]
  · have hμpos : 0 < μ.real univ := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hμ)
    let δ₀ := η / (2 * μ.real univ)
    have hδ₀ : 0 < δ₀ := by positivity
    have hopen : IsOpen {q : P × Z | ‖H q - H (p₀, q.2)‖ < δ₀} :=
      isOpen_lt ((hH.sub (hH.comp (continuous_const.prodMk continuous_snd))).norm) continuous_const
    have hsub : {p₀} ×ˢ (univ : Set Z) ⊆ {q : P × Z | ‖H q - H (p₀, q.2)‖ < δ₀} := by
      rintro ⟨p, z⟩ ⟨hp, _⟩
      simp only [mem_singleton_iff] at hp
      subst hp
      simpa using hδ₀
    obtain ⟨U, Vz, hUo, _, hpU, hunivV, hUV⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ hopen hsub
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hUo p₀ (hpU rfl)
    refine ⟨δ, hδpos, fun p hp => ?_⟩
    have hp_in_U : p ∈ U := hball hp
    have hpt : ∀ z : Z, ‖H (p, z) - H (p₀, z)‖ ≤ δ₀ := fun z =>
      le_of_lt (hUV ⟨hp_in_U, hunivV (mem_univ z)⟩)
    have hint1 : Integrable (fun z => H (p, z)) μ :=
      (hH.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint0 : Integrable (fun z => H (p₀, z)) μ :=
      (hH.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [dist_eq_norm, ← integral_sub hint1 hint0]
    calc ‖∫ z, (H (p, z) - H (p₀, z)) ∂μ‖
        ≤ ∫ z, ‖H (p, z) - H (p₀, z)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _z, δ₀ ∂μ := integral_mono (hint1.sub hint0).norm (integrable_const δ₀) hpt
      _ = μ.real univ * δ₀ := by simp [Measure.real, mul_comm]
      _ = η / 2 := by dsimp [δ₀]; field_simp
      _ < η := half_lt_self hη

private lemma continuous_intervalIntegral_param {T : ℝ} (hT : 0 ≤ T) {P V : Type*}
    [MetricSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {h : Icc (0 : ℝ) T × P → V} (hh : Continuous h) :
    Continuous (fun q : Icc (0 : ℝ) T × P =>
      ∫ s in (0 : ℝ)..(q.1 : ℝ), h (clampT hT s, q.2)) := by
  rw [continuous_iff_continuousAt]
  intro ⟨t₀, p₀⟩
  rw [Metric.continuousAt_iff]
  intro η hη
  have hopenM : IsOpen {q : Icc (0 : ℝ) T × P | ‖h q - h (q.1, p₀)‖ < η / (4 * (T + 1))} :=
    isOpen_lt ((hh.sub (hh.comp (continuous_fst.prodMk continuous_const))).norm) continuous_const
  have hsubM : (univ : Set (Icc (0 : ℝ) T)) ×ˢ {p₀} ⊆
      {q : Icc (0 : ℝ) T × P | ‖h q - h (q.1, p₀)‖ < η / (4 * (T + 1))} := by
    rintro ⟨s, p⟩ ⟨_, hp⟩
    simp only [mem_singleton_iff] at hp
    subst hp
    have : 0 < η / (4 * (T + 1)) := by positivity
    simpa using this
  obtain ⟨Us, Up, _, hUpo, hunivUs, hpUp, hUsUp⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hopenM hsubM
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ s : Icc (0 : ℝ) T, ‖h (s, p₀)‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_univ.image
      (hh.comp (continuous_id.prodMk continuous_const)).norm).isBounded.subset_closedBall 0
    refine ⟨max M 0, le_max_right _ _, fun s => ?_⟩
    have hs := hM ⟨s, mem_univ s, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)] at hs
    exact hs.trans (le_max_left _ _)
  rcases hbdd with ⟨M, hM0, hM⟩
  obtain ⟨δ₁, hδ₁pos, hballp⟩ := Metric.isOpen_iff.mp hUpo p₀ (hpUp rfl)
  let δ₂ := η / (4 * (M + η / (4 * (T + 1)) + 1))
  have hδ₂pos : 0 < δ₂ := by positivity
  refine ⟨min δ₁ δ₂, lt_min hδ₁pos hδ₂pos, fun ⟨t, p⟩ htp => ?_⟩
  have ht_dist : |t.1 - t₀.1| < δ₂ := by
    have := lt_of_le_of_lt (le_max_left (dist t t₀) (dist p p₀)) htp
    exact lt_of_lt_of_le (by simpa [Subtype.dist_eq, Real.dist_eq] using this) (min_le_right _ _)
  have hp_in : p ∈ Up := by
    have := lt_of_le_of_lt (le_max_right (dist t t₀) (dist p p₀)) htp
    exact hballp (lt_of_lt_of_le this (min_le_left _ _))
  have hdiff : ∀ s : Icc (0 : ℝ) T, ‖h (s, p) - h (s, p₀)‖ ≤ η / (4 * (T + 1)) := fun s =>
    le_of_lt (hUsUp ⟨hunivUs (mem_univ s), hp_in⟩)
  have hbound_p : ∀ s : Icc (0 : ℝ) T, ‖h (s, p)‖ ≤ M + η / (4 * (T + 1)) := fun s => by
    calc ‖h (s, p)‖ = ‖(h (s, p) - h (s, p₀)) + h (s, p₀)‖ := by abel_nf
      _ ≤ ‖h (s, p) - h (s, p₀)‖ + ‖h (s, p₀)‖ := norm_add_le _ _
      _ ≤ η / (4 * (T + 1)) + M := add_le_add (hdiff s) (hM s)
      _ = M + η / (4 * (T + 1)) := add_comm _ _
  have hint_p : ∀ a b : ℝ, IntervalIntegrable (fun s => h (clampT hT s, p)) volume a b := fun a b =>
    (hh.comp ((continuous_clampT hT).prodMk continuous_const)).intervalIntegrable a b
  have hint_p0 : ∀ a b : ℝ, IntervalIntegrable (fun s => h (clampT hT s, p₀)) volume a b := fun a b =>
    (hh.comp ((continuous_clampT hT).prodMk continuous_const)).intervalIntegrable a b
  have hsplit : (∫ s in (0 : ℝ)..t.1, h (clampT hT s, p)) -
      (∫ s in (0 : ℝ)..t₀.1, h (clampT hT s, p₀)) =
      (∫ s in t₀.1..t.1, h (clampT hT s, p)) +
      (∫ s in (0 : ℝ)..t₀.1, (h (clampT hT s, p) - h (clampT hT s, p₀))) := by
    rw [intervalIntegral.integral_sub (hint_p 0 t₀.1) (hint_p0 0 t₀.1)]
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hint_p 0 t₀.1) (hint_p t₀.1 t.1)
    rw [← hadd]
    abel
  rw [dist_eq_norm, hsplit]
  have hterm1 : ‖∫ s in t₀.1..t.1, h (clampT hT s, p)‖ ≤ (M + η / (4 * (T + 1))) * |t.1 - t₀.1| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ => hbound_p (clampT hT s))
  have hterm2 : ‖∫ s in (0 : ℝ)..t₀.1, (h (clampT hT s, p) - h (clampT hT s, p₀))‖ ≤
      (η / (4 * (T + 1))) * |t₀.1 - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ => hdiff (clampT hT s))
  have ht1_lt : (M + η / (4 * (T + 1))) * |t.1 - t₀.1| < η / 4 := by
    have hpos1 : 0 < M + η / (4 * (T + 1)) + 1 := by positivity
    calc (M + η / (4 * (T + 1))) * |t.1 - t₀.1|
        ≤ (M + η / (4 * (T + 1)) + 1) * |t.1 - t₀.1| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (M + η / (4 * (T + 1)) + 1) * δ₂ := mul_lt_mul_of_pos_left ht_dist hpos1
      _ = η / 4 := by dsimp [δ₂]; field_simp [hpos1.ne']
  have ht2_le : (η / (4 * (T + 1))) * |t₀.1 - 0| ≤ η / 4 := by
    rw [sub_zero, abs_of_nonneg t₀.2.1]
    have ht0T : t₀.1 ≤ T + 1 := by linarith [t₀.2.2]
    have hpos : 0 ≤ η / (4 * (T + 1)) := by positivity
    calc (η / (4 * (T + 1))) * t₀.1
        ≤ (η / (4 * (T + 1))) * (T + 1) := mul_le_mul_of_nonneg_left ht0T hpos
      _ = η / 4 := by field_simp
  calc ‖(∫ s in t₀.1..t.1, h (clampT hT s, p)) +
          (∫ s in (0 : ℝ)..t₀.1, (h (clampT hT s, p) - h (clampT hT s, p₀)))‖
      ≤ ‖∫ s in t₀.1..t.1, h (clampT hT s, p)‖ +
          ‖∫ s in (0 : ℝ)..t₀.1, (h (clampT hT s, p) - h (clampT hT s, p₀))‖ := norm_add_le _ _
    _ ≤ (M + η / (4 * (T + 1))) * |t.1 - t₀.1| + (η / (4 * (T + 1))) * |t₀.1 - 0| :=
        add_le_add hterm1 hterm2
    _ < η / 4 + η / 4 := add_lt_add_of_lt_of_le ht1_lt ht2_le
    _ < η := by linarith

private lemma continuous_curry_compact {P Z V : Type*}
    [MetricSpace P] [TopologicalSpace Z] [CompactSpace Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : P × Z → V} (hF : Continuous F) :
    Continuous (fun p : P =>
      (⟨fun z => F (p, z), hF.comp (continuous_const.prodMk continuous_id)⟩ : C(Z, V))) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [Metric.continuousAt_iff]
  intro η hη
  have hopen : IsOpen {q : P × Z | ‖F q - F (p₀, q.2)‖ < η / 2} :=
    isOpen_lt ((hF.sub (hF.comp (continuous_const.prodMk continuous_snd))).norm) continuous_const
  have hsub : {p₀} ×ˢ (univ : Set Z) ⊆ {q : P × Z | ‖F q - F (p₀, q.2)‖ < η / 2} := by
    rintro ⟨p, z⟩ ⟨hp, _⟩
    simp only [mem_singleton_iff] at hp; subst hp; simpa using half_pos hη
  obtain ⟨U, Vz, hUo, _, hpU, hunivV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hopen hsub
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hUo p₀ (hpU rfl)
  refine ⟨δ, hδpos, fun p hp => ?_⟩
  rw [dist_eq_norm]
  have hle : ‖(⟨fun z => F (p, z), hF.comp (continuous_const.prodMk continuous_id)⟩ : C(Z, V)) -
      ⟨fun z => F (p₀, z), hF.comp (continuous_const.prodMk continuous_id)⟩‖ ≤ η / 2 := by
    rw [ContinuousMap.norm_le _ (le_of_lt (half_pos hη))]
    intro z
    exact le_of_lt (hUV ⟨hball hp, hunivV (mem_univ z)⟩)
  exact lt_of_le_of_lt hle (half_lt_self hη)

private lemma exists_norm_bound_compact {Z V : Type*}
    [TopologicalSpace Z] [CompactSpace Z] [NormedAddCommGroup V]
    {f : Z → V} (hf : Continuous f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : Z, ‖f z‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_univ.image hf.norm).isBounded.subset_closedBall 0
  refine ⟨max M 0, le_max_right _ _, fun z => ?_⟩
  have hz := hM ⟨z, mem_univ z, rfl⟩
  simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)] at hz
  exact hz.trans (le_max_left _ _)

private lemma integral_exp_const_mul {lam t : ℝ} (hlam : 0 < lam) :
    ∫ s in (0 : ℝ)..t, Real.exp (lam * s) = (Real.exp (lam * t) - 1) / lam := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun x => Real.exp (lam * x) / lam) (Real.exp (lam * s)) s := fun s _ => by
    have h1 : HasDerivAt (fun x => lam * x) lam s := by simpa using (hasDerivAt_id s).const_mul lam
    have h2 : HasDerivAt (fun x => Real.exp (lam * x) / lam) (Real.exp (lam * s) * lam / lam) s :=
      h1.exp.div_const lam
    rw [mul_div_cancel_right₀ _ hlam.ne'] at h2
    exact h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul continuous_id).rexp.intervalIntegrable 0 t)]
  simp [sub_div]

/-- Elementary weighted-sup Gronwall inequality on `[0, T]`. -/
private lemma weighted_sup_gronwall {T : ℝ} (hT : 0 ≤ T) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {e : ℝ → ℝ} (he_cont : ContinuousOn e (Icc 0 T))
    (he_nonneg : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ e t)
    (he_le : ∀ t ∈ Icc (0 : ℝ) T, e t ≤ A + B * ∫ s in (0 : ℝ)..t, e s) :
    ∀ t ∈ Icc (0 : ℝ) T, e t ≤ 2 * Real.exp ((2 * B + 1) * T) * A := by
  let lam : ℝ := 2 * B + 1
  have hlam : 0 < lam := by dsimp [lam]; linarith
  let g : ℝ → ℝ := fun t => Real.exp (-lam * t) * e t
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    ((continuous_const.mul continuous_id).rexp.continuousOn).mul he_cont
  have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, left_mem_Icc.mpr hT⟩
  obtain ⟨tstar, htstar, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hg_cont
  let S : ℝ := g tstar
  have hS_nonneg : 0 ≤ S := mul_nonneg (Real.exp_nonneg _) (he_nonneg tstar htstar)
  have he_bound_S : ∀ s ∈ Icc (0 : ℝ) tstar, e s ≤ S * Real.exp (lam * s) := fun s hs => by
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans htstar.2⟩
    have hgs : g s ≤ S := hmax hsT
    have hmul := mul_le_mul_of_nonneg_right hgs (Real.exp_nonneg (lam * s))
    calc e s = (Real.exp (-lam * s) * e s) * Real.exp (lam * s) := by
          rw [mul_comm (Real.exp (-lam * s)), mul_assoc, ← Real.exp_add]; simp
      _ ≤ S * Real.exp (lam * s) := hmul
  have hint_e : IntervalIntegrable e volume 0 tstar :=
    (he_cont.mono (Icc_subset_Icc_right htstar.2)).intervalIntegrable_of_Icc htstar.1
  have hint_exp : IntervalIntegrable (fun s => S * Real.exp (lam * s)) volume 0 tstar :=
    (continuous_const.mul ((continuous_const.mul continuous_id).rexp)).intervalIntegrable 0 tstar
  have hint_le : ∫ s in (0 : ℝ)..tstar, e s ≤ ∫ s in (0 : ℝ)..tstar, S * Real.exp (lam * s) :=
    intervalIntegral.integral_mono_on htstar.1 hint_e hint_exp (fun s hs => he_bound_S s hs)
  have hexp_eval : ∫ s in (0 : ℝ)..tstar, S * Real.exp (lam * s) =
      S * ((Real.exp (lam * tstar) - 1) / lam) := by
    rw [intervalIntegral.integral_const_mul, integral_exp_const_mul hlam]
  have hS_ineq : S ≤ A + (B / lam) * S := by
    have h1 := he_le tstar htstar
    have h2 : e tstar ≤ A + B * (S * ((Real.exp (lam * tstar) - 1) / lam)) := by
      calc e tstar ≤ A + B * ∫ s in (0 : ℝ)..tstar, e s := h1
        _ ≤ A + B * (S * ((Real.exp (lam * tstar) - 1) / lam)) := by rw [← hexp_eval]; gcongr
    have h3 : B * (S * ((Real.exp (lam * tstar) - 1) / lam)) ≤
        (B / lam) * S * Real.exp (lam * tstar) := by
      have hsub : Real.exp (lam * tstar) - 1 ≤ Real.exp (lam * tstar) := by linarith
      have : 0 ≤ B * S / lam := by positivity
      calc B * (S * ((Real.exp (lam * tstar) - 1) / lam))
          = (B * S / lam) * (Real.exp (lam * tstar) - 1) := by ring
        _ ≤ (B * S / lam) * Real.exp (lam * tstar) := by gcongr
        _ = (B / lam) * S * Real.exp (lam * tstar) := by ring
    have h4 : e tstar ≤ A + (B / lam) * S * Real.exp (lam * tstar) :=
      h2.trans (add_le_add le_rfl h3)
    have h5 := mul_le_mul_of_nonneg_left h4 (Real.exp_nonneg (-lam * tstar))
    have hexp_le1 : Real.exp (-lam * tstar) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [htstar.1])
    calc S = Real.exp (-lam * tstar) * e tstar := rfl
      _ ≤ Real.exp (-lam * tstar) * (A + (B / lam) * S * Real.exp (lam * tstar)) := h5
      _ = Real.exp (-lam * tstar) * A +
            (B / lam) * S * (Real.exp (-lam * tstar) * Real.exp (lam * tstar)) := by ring
      _ = Real.exp (-lam * tstar) * A + (B / lam) * S := by rw [← Real.exp_add]; simp
      _ ≤ 1 * A + (B / lam) * S := by gcongr
      _ = A + (B / lam) * S := by ring
  have hBlam : B / lam ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hlam zero_lt_two]; dsimp [lam]; linarith
  have hS_le : S ≤ 2 * A := by
    have : (B / lam) * S ≤ (1 / 2) * S := mul_le_mul_of_nonneg_right hBlam hS_nonneg
    linarith
  intro t ht
  have hgt : g t ≤ S := hmax ht
  have hmul := mul_le_mul_of_nonneg_right hgt (Real.exp_nonneg (lam * t))
  have hexp_mono : Real.exp (lam * t) ≤ Real.exp (lam * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hlam.le)
  calc e t = (Real.exp (-lam * t) * e t) * Real.exp (lam * t) := by
        rw [mul_comm (Real.exp (-lam * t)), mul_assoc, ← Real.exp_add]; simp
    _ ≤ S * Real.exp (lam * t) := hmul
    _ ≤ (2 * A) * Real.exp (lam * T) :=
        mul_le_mul hS_le hexp_mono (Real.exp_nonneg _) (by positivity)
    _ = 2 * Real.exp ((2 * B + 1) * T) * A := by ring

/-- Weighted Banach fixed-point theorem on `C(Icc 0 T × Torus d, V)` via exponential conjugation. -/
private lemma exists_fixedPoint_weighted {d : ℕ} {T : ℝ} (_hT : 0 ≤ T) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (op : C(Icc (0 : ℝ) T × Torus d, V) → C(Icc (0 : ℝ) T × Torus d, V))
    (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ (f g : C(Icc (0 : ℝ) T × Torus d, V)) (lam : ℝ), 0 < lam →
      ∀ (C : ℝ), 0 ≤ C →
      (∀ (s : Icc (0 : ℝ) T) (y : Torus d), ‖f (s, y) - g (s, y)‖ ≤ C * Real.exp (lam * s.1)) →
      ∀ (t : Icc (0 : ℝ) T) (x : Torus d),
        ‖op f (t, x) - op g (t, x)‖ ≤ K * C * ((Real.exp (lam * t.1) - 1) / lam)) :
    ∃ f : C(Icc (0 : ℝ) T × Torus d, V), op f = f := by
  let lam : ℝ := 2 * K + 1
  have hlam : 0 < lam := by dsimp [lam]; linarith
  let scale : ℝ → C(Icc (0 : ℝ) T × Torus d, V) → C(Icc (0 : ℝ) T × Torus d, V) :=
    fun c f => ⟨fun p => Real.exp (c * p.1.1) • f p,
      ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).rexp).smul f.continuous⟩
  let conjOp : C(Icc (0 : ℝ) T × Torus d, V) → C(Icc (0 : ℝ) T × Torus d, V) :=
    fun g => scale (-lam) (op (scale lam g))
  have hcontract : ContractingWith (1 / 2 : ℝ≥0) conjOp := by
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro g₁ g₂
    rw [dist_eq_norm, dist_eq_norm, ContinuousMap.norm_le _ (by positivity)]
    intro ⟨t, x⟩
    have hpre : ∀ (s : Icc (0 : ℝ) T) (y : Torus d),
        ‖scale lam g₁ (s, y) - scale lam g₂ (s, y)‖ ≤ ‖g₁ - g₂‖ * Real.exp (lam * s.1) := by
      intro s y
      change ‖Real.exp (lam * s.1) • g₁ (s, y) - Real.exp (lam * s.1) • g₂ (s, y)‖ ≤ _
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm (g₁ - g₂) (s, y))
        (Real.exp_nonneg _)
    have hstep := hbound (scale lam g₁) (scale lam g₂) lam hlam ‖g₁ - g₂‖ (norm_nonneg _) hpre t x
    change ‖Real.exp (-lam * t.1) • op (scale lam g₁) (t, x) -
        Real.exp (-lam * t.1) • op (scale lam g₂) (t, x)‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hKlam : K / lam ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hlam zero_lt_two]; dsimp [lam]; linarith
    have hexp_sub : Real.exp (lam * t.1) - 1 ≤ Real.exp (lam * t.1) := by linarith
    calc Real.exp (-lam * t.1) * ‖op (scale lam g₁) (t, x) - op (scale lam g₂) (t, x)‖
        ≤ Real.exp (-lam * t.1) * (K * ‖g₁ - g₂‖ * ((Real.exp (lam * t.1) - 1) / lam)) :=
          mul_le_mul_of_nonneg_left hstep (Real.exp_nonneg _)
      _ ≤ Real.exp (-lam * t.1) * (K * ‖g₁ - g₂‖ * (Real.exp (lam * t.1) / lam)) := by gcongr
      _ = (K / lam) * ‖g₁ - g₂‖ * (Real.exp (-lam * t.1) * Real.exp (lam * t.1)) := by ring
      _ = (K / lam) * ‖g₁ - g₂‖ := by rw [← Real.exp_add]; simp
      _ ≤ (1 / 2 : ℝ) * ‖g₁ - g₂‖ := mul_le_mul_of_nonneg_right hKlam (norm_nonneg _)
      _ = ((1 / 2 : ℝ≥0) : ℝ) * ‖g₁ - g₂‖ := by norm_num
  obtain ⟨gstar, hgstar, _, _⟩ := hcontract.exists_fixedPoint 0 (edist_ne_top _ _)
  refine ⟨scale lam gstar, ?_⟩
  ext ⟨t, x⟩
  have hpt : conjOp gstar (t, x) = gstar (t, x) := by rw [hgstar]
  change Real.exp (-lam * t.1) • op (scale lam gstar) (t, x) = gstar (t, x) at hpt
  have hsmul := congrArg (fun v => Real.exp (lam * t.1) • v) hpt
  rw [smul_smul, ← Real.exp_add] at hsmul
  simpa [scale] using hsmul

private lemma ftc_segment_sub {W V : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {f : W → V} (hf : ContDiff ℝ 1 f) (p q : W) :
    f q - f p = ∫ τ in (0 : ℝ)..1, (fderiv ℝ f (p + τ • (q - p))) (q - p) := by
  let γ : ℝ → W := fun τ => p + τ • (q - p)
  have hγ_deriv : ∀ τ : ℝ, HasDerivAt γ (q - p) τ := fun τ => by
    have h1 : HasDerivAt (fun t : ℝ => t • (q - p)) ((1 : ℝ) • (q - p)) τ :=
      (hasDerivAt_id τ).smul_const (q - p)
    simpa [γ] using h1.const_add p
  have hcomp_deriv : ∀ τ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (f ∘ γ) ((fderiv ℝ f (γ τ)) (q - p)) τ := fun τ _ =>
    (hf.differentiable one_ne_zero (γ τ)).hasFDerivAt.comp_hasDerivAt τ (hγ_deriv τ)
  have hγ_cont : Continuous γ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hf'_cont : Continuous (fun τ : ℝ => (fderiv ℝ f (γ τ)) (q - p)) :=
    ((hf.continuous_fderiv one_ne_zero).comp hγ_cont).clm_apply continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv
    (hf'_cont.intervalIntegrable 0 1)
  have hγ1 : γ 1 = q := by simp [γ]
  have hγ0 : γ 0 = p := by simp [γ]
  simpa [Function.comp, hγ1, hγ0] using hftc.symm

private lemma ftc_diff_sub_linear {W V : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {G : W → V} (hG : ContDiff ℝ 1 G) (p q Lvec Rvec : W)
    (hqp : q - p = Lvec + Rvec) :
    G q - G p - (fderiv ℝ G p) Lvec =
      (fderiv ℝ G p) Rvec +
        ∫ τ in (0 : ℝ)..1, (fderiv ℝ G (p + τ • (q - p)) - fderiv ℝ G p) (q - p) := by
  have hftc := ftc_segment_sub hG p q
  have hcont : Continuous (fun τ : ℝ => (fderiv ℝ G (p + τ • (q - p))) (q - p)) :=
    ((hG.continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hsub_int : (∫ τ in (0 : ℝ)..1, (fderiv ℝ G (p + τ • (q - p))) (q - p)) -
      (fderiv ℝ G p) (q - p) =
      ∫ τ in (0 : ℝ)..1, (fderiv ℝ G (p + τ • (q - p)) - fderiv ℝ G p) (q - p) := by
    have hconst : (fderiv ℝ G p) (q - p) = ∫ _τ in (0 : ℝ)..1, (fderiv ℝ G p) (q - p) := by simp
    conv_lhs => rhs; rw [hconst]
    rw [← intervalIntegral.integral_sub (hcont.intervalIntegrable 0 1) intervalIntegrable_const]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp
  have hlin : (fderiv ℝ G p) (q - p) = (fderiv ℝ G p) Lvec + (fderiv ℝ G p) Rvec := by
    rw [hqp, map_add]
  rw [hftc, ← hsub_int, hlin]
  abel

/-! ### Section 3: Existence of continuous solution and L¹ uniqueness -/

private lemma sin_sub_lipschitz (a b c d : ℝ) :
    |Real.sin (a - b) - Real.sin (c - d)| ≤ |a - c| + |b - d| := by
  have h1 := Real.lipschitzWith_sin.dist_le_mul (a - b) (c - d)
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h1
  have h2 : (a - b) - (c - d) = (a - c) - (b - d) := by ring
  rw [h2] at h1
  exact h1.trans (abs_sub (a - c) (b - d))

private lemma interaction_lipschitz_L1 {d : ℕ} {ε σ : ℝ}
    (u₁ u₂ v₁ v₂ : State d)
    (hv₁ : ∀ᵐ x ∂(volume : Measure (Torus d)), v₁ x = interaction d ε σ u₁ x)
    (hv₂ : ∀ᵐ x ∂(volume : Measure (Torus d)), v₂ x = interaction d ε σ u₂ x) :
    ‖v₁ - v₂‖ ≤
      (2 * |(σ * ε ^ (d + 2))⁻¹| * (volume : Measure (Torus d)).real univ) * ‖u₁ - u₂‖ := by
  set C := |(σ * ε ^ (d + 2))⁻¹|
  set V := (volume : Measure (Torus d)).real univ
  have hC : 0 ≤ C := abs_nonneg _
  have hu12_int : Integrable (fun y => ‖u₁ y - u₂ y‖) (volume : Measure (Torus d)) :=
    ((L1.integrable_coeFn u₁).sub (L1.integrable_coeFn u₂)).norm
  have hu12_norm : ‖u₁ - u₂‖ = ∫ y, ‖u₁ y - u₂ y‖ := by
    rw [L1.norm_sub_eq_lintegral]
    exact (integral_norm_eq_lintegral_enorm
      ((L1.integrable_coeFn u₁).sub (L1.integrable_coeFn u₂)).aestronglyMeasurable).symm
  have hv12_norm : ‖v₁ - v₂‖ = ∫ x, ‖v₁ x - v₂ x‖ := by
    rw [L1.norm_sub_eq_lintegral]
    exact (integral_norm_eq_lintegral_enorm
      ((L1.integrable_coeFn v₁).sub (L1.integrable_coeFn v₂)).aestronglyMeasurable).symm
  have hpt : ∀ᵐ x ∂(volume : Measure (Torus d)),
      ‖v₁ x - v₂ x‖ ≤ C * ‖u₁ - u₂‖ + C * V * ‖u₁ x - u₂ x‖ := by
    filter_upwards [hv₁, hv₂] with x hx₁ hx₂
    rw [hx₁, hx₂]
    unfold interaction
    rw [← mul_sub, Real.norm_eq_abs, abs_mul]
    have hint_sin : ∀ u : State d,
        Integrable (fun y => Real.sin (u y - u x))
          ((volume : Measure (Torus d)).restrict (interactionBall d ε x)) := by
      intro u
      refine Integrable.of_bound ?_ 1 (ae_of_all _ fun y => ?_)
      · exact (Real.continuous_sin.comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable u).sub aestronglyMeasurable_const)).restrict
      · exact Real.abs_sin_le_one _
    rw [← integral_sub (hint_sin u₁) (hint_sin u₂)]
    have hinner : |∫ y in interactionBall d ε x,
        (Real.sin (u₁ y - u₁ x) - Real.sin (u₂ y - u₂ x))| ≤
        ∫ y in interactionBall d ε x, (‖u₁ y - u₂ y‖ + ‖u₁ x - u₂ x‖) := by
      calc |∫ y in interactionBall d ε x, (Real.sin (u₁ y - u₁ x) - Real.sin (u₂ y - u₂ x))|
          ≤ ∫ y in interactionBall d ε x, |Real.sin (u₁ y - u₁ x) - Real.sin (u₂ y - u₂ x)| := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (μ := (volume : Measure (Torus d)).restrict (interactionBall d ε x))
              (fun y => Real.sin (u₁ y - u₁ x) - Real.sin (u₂ y - u₂ x))
        _ ≤ ∫ y in interactionBall d ε x, (‖u₁ y - u₂ y‖ + ‖u₁ x - u₂ x‖) := by
            refine integral_mono ((hint_sin u₁).sub (hint_sin u₂)).norm
              (hu12_int.restrict.add (integrable_const _)) (fun y => ?_)
            simpa [Real.norm_eq_abs] using sin_sub_lipschitz (u₁ y) (u₁ x) (u₂ y) (u₂ x)
    have hsplit : ∫ y in interactionBall d ε x, (‖u₁ y - u₂ y‖ + ‖u₁ x - u₂ x‖) ≤
        ‖u₁ - u₂‖ + V * ‖u₁ x - u₂ x‖ := by
      rw [integral_add hu12_int.restrict (integrable_const _)]
      have h1 : ∫ y in interactionBall d ε x, ‖u₁ y - u₂ y‖ ≤ ∫ y, ‖u₁ y - u₂ y‖ :=
        setIntegral_le_integral hu12_int (ae_of_all _ fun y => norm_nonneg _)
      have h2 : ∫ _y in interactionBall d ε x, ‖u₁ x - u₂ x‖ ≤ V * ‖u₁ x - u₂ x‖ := by
        rw [setIntegral_const, smul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
      linarith [hu12_norm]
    calc C * |∫ y in interactionBall d ε x, (Real.sin (u₁ y - u₁ x) - Real.sin (u₂ y - u₂ x))|
        ≤ C * (‖u₁ - u₂‖ + V * ‖u₁ x - u₂ x‖) :=
          mul_le_mul_of_nonneg_left (hinner.trans hsplit) hC
      _ = C * ‖u₁ - u₂‖ + C * V * ‖u₁ x - u₂ x‖ := by ring
  rw [hv12_norm]
  calc ∫ x, ‖v₁ x - v₂ x‖
      ≤ ∫ x, (C * ‖u₁ - u₂‖ + C * V * ‖u₁ x - u₂ x‖) :=
        integral_mono_ae (((L1.integrable_coeFn v₁).sub (L1.integrable_coeFn v₂)).norm)
          ((integrable_const _).add (hu12_int.const_mul _)) hpt
    _ = (∫ _x : Torus d, C * ‖u₁ - u₂‖) + ∫ x, C * V * ‖u₁ x - u₂ x‖ :=
        integral_add (integrable_const _) (hu12_int.const_mul _)
    _ = V * (C * ‖u₁ - u₂‖) + (C * V) * ‖u₁ - u₂‖ := by
        rw [integral_const, smul_eq_mul, integral_const_mul, ← hu12_norm]
    _ = (2 * C * V) * ‖u₁ - u₂‖ := by ring

private noncomputable def sinRhs (d : ℕ) (ε σ : ℝ) (f : C(Torus d, ℝ)) : C(Torus d, ℝ) where
  toFun x := (σ * ε ^ (d + 2))⁻¹ * ∫ z, Real.sin (f (x + z) - f x) ∂(ballMeasure d ε)
  continuous_toFun := by
    refine continuous_const.mul ?_
    exact continuous_integral_param
      (H := fun p : Torus d × Torus d => Real.sin (f (p.1 + p.2) - f p.1))
      (Real.continuous_sin.comp
        ((f.continuous.comp continuous_add).sub (f.continuous.comp continuous_fst)))

private noncomputable def sinKer {d : ℕ} {ε σ T : ℝ} (f : C(Icc (0 : ℝ) T × Torus d, ℝ))
    (q : (Icc (0 : ℝ) T × Torus d) × Torus d) : ℝ :=
  (σ * ε ^ (d + 2))⁻¹ * Real.sin (f (q.1.1, q.1.2 + q.2) - f (q.1.1, q.1.2))

private lemma continuous_sinKer {d : ℕ} {ε σ T : ℝ} (f : C(Icc (0 : ℝ) T × Torus d, ℝ)) :
    Continuous (sinKer (ε := ε) (σ := σ) f) :=
  continuous_const.mul (Real.continuous_sin.comp
    ((f.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).add continuous_snd))).sub
      (f.continuous.comp continuous_fst)))

private noncomputable def sinOp {d : ℕ} {ε σ T : ℝ} (hT : 0 ≤ T) (v₀ : C(Torus d, ℝ))
    (f : C(Icc (0 : ℝ) T × Torus d, ℝ)) : C(Icc (0 : ℝ) T × Torus d, ℝ) where
  toFun q := v₀ q.2 +
    ∫ s in (0 : ℝ)..q.1.1,
      ∫ z, sinKer (ε := ε) (σ := σ) f ((clampT hT s, q.2), z) ∂(ballMeasure d ε)
  continuous_toFun :=
    (v₀.continuous.comp continuous_snd).add
      (continuous_intervalIntegral_param hT
        (continuous_integral_param (continuous_sinKer (ε := ε) (σ := σ) f)))

private lemma sinOp_apply {d : ℕ} {ε σ T : ℝ} (hT : 0 ≤ T) (v₀ : C(Torus d, ℝ))
    (f : C(Icc (0 : ℝ) T × Torus d, ℝ)) (t : Icc (0 : ℝ) T) (x : Torus d) :
    sinOp (ε := ε) (σ := σ) hT v₀ f (t, x) = v₀ x +
      ∫ s in (0 : ℝ)..t.1,
        ∫ z, sinKer (ε := ε) (σ := σ) f ((clampT hT s, x), z) ∂(ballMeasure d ε) :=
  rfl

private lemma exists_cont_solution_on_Icc {d : ℕ} {ε σ T : ℝ} (hT : 0 ≤ T) (v₀ : C(Torus d, ℝ)) :
    ∃ w : C(Icc (0 : ℝ) T × Torus d, ℝ),
      ∀ (t : Icc (0 : ℝ) T) (x : Torus d),
        w (t, x) = v₀ x +
          ∫ s in (0 : ℝ)..t.1,
            ∫ z, ((σ * ε ^ (d + 2))⁻¹ *
              Real.sin (w (clampT hT s, x + z) - w (clampT hT s, x))) ∂(ballMeasure d ε) := by
  let c : ℝ := (σ * ε ^ (d + 2))⁻¹
  let K : ℝ := 2 * |c| * (ballMeasure d ε).real univ
  have hK : 0 ≤ K := by positivity
  obtain ⟨w, hw⟩ := exists_fixedPoint_weighted hT (sinOp (ε := ε) (σ := σ) hT v₀) K hK
    (fun f g lam hlam C hC hfg t x => by
      have hinner : ∀ s : Icc (0 : ℝ) T,
          ‖(∫ z, sinKer (ε := ε) (σ := σ) f ((s, x), z) ∂(ballMeasure d ε)) -
            (∫ z, sinKer (ε := ε) (σ := σ) g ((s, x), z) ∂(ballMeasure d ε))‖ ≤
            K * C * Real.exp (lam * s.1) := by
        intro s
        have hi_f : Integrable (fun z => sinKer (ε := ε) (σ := σ) f ((s, x), z))
            (ballMeasure d ε) :=
          ((continuous_sinKer (ε := ε) (σ := σ) f).comp
            ((continuous_const (y := (s, x))).prodMk continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hi_g : Integrable (fun z => sinKer (ε := ε) (σ := σ) g ((s, x), z))
            (ballMeasure d ε) :=
          ((continuous_sinKer (ε := ε) (σ := σ) g).comp
            ((continuous_const (y := (s, x))).prodMk continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [← integral_sub hi_f hi_g]
        calc ‖∫ z, (sinKer (ε := ε) (σ := σ) f ((s, x), z) -
                sinKer (ε := ε) (σ := σ) g ((s, x), z)) ∂(ballMeasure d ε)‖
            ≤ ∫ z, ‖sinKer (ε := ε) (σ := σ) f ((s, x), z) -
                sinKer (ε := ε) (σ := σ) g ((s, x), z)‖ ∂(ballMeasure d ε) :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _z, (2 * |c| * C * Real.exp (lam * s.1)) ∂(ballMeasure d ε) := by
              refine integral_mono (hi_f.sub hi_g).norm (integrable_const _) (fun z => ?_)
              dsimp only [sinKer]
              rw [← mul_sub, Real.norm_eq_abs, abs_mul]
              have h1 := sin_sub_lipschitz (f (s, x + z)) (f (s, x)) (g (s, x + z)) (g (s, x))
              have h2 := hfg s (x + z)
              have h3 := hfg s x
              rw [Real.norm_eq_abs] at h2 h3
              calc |c| * |Real.sin (f (s, x + z) - f (s, x)) - Real.sin (g (s, x + z) - g (s, x))|
                  ≤ |c| * (|f (s, x + z) - g (s, x + z)| + |f (s, x) - g (s, x)|) :=
                    mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
                _ ≤ |c| * (C * Real.exp (lam * s.1) + C * Real.exp (lam * s.1)) :=
                    mul_le_mul_of_nonneg_left (add_le_add h2 h3) (abs_nonneg _)
                _ = 2 * |c| * C * Real.exp (lam * s.1) := by ring
          _ = K * C * Real.exp (lam * s.1) := by
              rw [integral_const, smul_eq_mul]; dsimp [K]; ring
      have hc_f : Continuous (fun s : ℝ =>
          ∫ z, sinKer (ε := ε) (σ := σ) f ((clampT hT s, x), z) ∂(ballMeasure d ε)) :=
        (continuous_integral_param (continuous_sinKer (ε := ε) (σ := σ) f)).comp
          ((continuous_clampT hT).prodMk continuous_const)
      have hc_g : Continuous (fun s : ℝ =>
          ∫ z, sinKer (ε := ε) (σ := σ) g ((clampT hT s, x), z) ∂(ballMeasure d ε)) :=
        (continuous_integral_param (continuous_sinKer (ε := ε) (σ := σ) g)).comp
          ((continuous_clampT hT).prodMk continuous_const)
      rw [sinOp_apply, sinOp_apply, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (hc_f.intervalIntegrable 0 t.1) (hc_g.intervalIntegrable 0 t.1)]
      have hmono : ∫ s in (0 : ℝ)..t.1,
          ‖(∫ z, sinKer (ε := ε) (σ := σ) f ((clampT hT s, x), z) ∂(ballMeasure d ε)) -
           (∫ z, sinKer (ε := ε) (σ := σ) g ((clampT hT s, x), z) ∂(ballMeasure d ε))‖ ≤
          ∫ s in (0 : ℝ)..t.1, K * C * Real.exp (lam * s) := by
        refine intervalIntegral.integral_mono_on t.2.1
          ((hc_f.sub hc_g).norm.intervalIntegrable 0 t.1)
          ((continuous_const.mul ((continuous_const.mul continuous_id).rexp)).intervalIntegrable 0 t.1)
          (fun s hs => ?_)
        have hcl : (clampT hT s : ℝ) = s := clampT_of_mem hT ⟨hs.1, hs.2.trans t.2.2⟩
        simpa [hcl] using hinner (clampT hT s)
      calc ‖∫ s in (0 : ℝ)..t.1, _‖
          ≤ ∫ s in (0 : ℝ)..t.1, ‖_‖ := intervalIntegral.norm_integral_le_integral_norm t.2.1
        _ ≤ ∫ s in (0 : ℝ)..t.1, K * C * Real.exp (lam * s) := hmono
        _ = K * C * ((Real.exp (lam * t.1) - 1) / lam) := by
            rw [intervalIntegral.integral_const_mul, integral_exp_const_mul hlam])
  refine ⟨w, fun t x => ?_⟩
  have hpt : sinOp (ε := ε) (σ := σ) hT v₀ w (t, x) = w (t, x) := by rw [hw]
  exact hpt.symm

private lemma cont_solution_eq_L1_solution {d : ℕ} {ε σ T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → State d} (hsol : IsSolution d ε σ u)
    {v₀ : C(Torus d, ℝ)} (hv₀ : ∀ᵐ x ∂(volume : Measure (Torus d)), v₀ x = u 0 x)
    {w : C(Icc (0 : ℝ) T × Torus d, ℝ)}
    (hw : ∀ (t : Icc (0 : ℝ) T) (x : Torus d),
      w (t, x) = v₀ x +
        ∫ s in (0 : ℝ)..t.1,
          ∫ z, ((σ * ε ^ (d + 2))⁻¹ *
            Real.sin (w (clampT hT s, x + z) - w (clampT hT s, x))) ∂(ballMeasure d ε)) :
    ∀ t : Icc (0 : ℝ) T,
      ∀ᵐ x ∂(volume : Measure (Torus d)), w (t, x) = u t.1 x := by
  let wCurve : ℝ → C(Torus d, ℝ) := fun s =>
    ⟨fun x => w (clampT hT s, x), w.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let rhsCurve : ℝ → C(Torus d, ℝ) := fun s => sinRhs d ε σ (wCurve s)
  have hwCurve_cont : Continuous wCurve :=
    continuous_curry_compact (F := fun q : ℝ × Torus d => w (clampT hT q.1, q.2))
      (w.continuous.comp (((continuous_clampT hT).comp continuous_fst).prodMk continuous_snd))
  have hrhsCurve_cont : Continuous rhsCurve := by
    let F : ℝ × Torus d → ℝ := fun p => rhsCurve p.1 p.2
    have hF : Continuous F := by
      dsimp [F, rhsCurve, sinRhs, wCurve]
      refine continuous_const.mul ?_
      exact continuous_integral_param (H := fun q : (ℝ × Torus d) × Torus d =>
        Real.sin (w (clampT hT q.1.1, q.1.2 + q.2) - w (clampT hT q.1.1, q.1.2)))
        (Real.continuous_sin.comp
          ((w.continuous.comp (((continuous_clampT hT).comp
              (continuous_fst.comp continuous_fst)).prodMk
              ((continuous_snd.comp continuous_fst).add continuous_snd))).sub
            (w.continuous.comp (((continuous_clampT hT).comp
              (continuous_fst.comp continuous_fst)).prodMk
              (continuous_snd.comp continuous_fst)))))
    exact continuous_curry_compact hF
  have hwCurve_deriv : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt wCurve (rhsCurve t) (Ici t) t := by
    intro t ht
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
    intro η hη
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp
      (hrhsCurve_cont.continuousAt (x := t)) (η / 2) (half_pos hη)
    rw [Filter.eventually_iff_exists_mem]
    refine ⟨Ioo t (min (t + δ) T), ?_, fun s hs => ?_⟩
    · refine mem_nhdsWithin.mpr ⟨Ioo (t - 1) (min (t + δ) T), isOpen_Ioo,
        ⟨by linarith, lt_min (by linarith) ht.2⟩, ?_⟩
      rintro r ⟨⟨_, hr2⟩, hr1⟩
      exact ⟨lt_of_le_of_ne hr1.1 (Ne.symm hr1.2), hr2⟩
    · have hst : t < s := hs.1
      have hsT : s < T := lt_of_lt_of_le hs.2 (min_le_right _ _)
      have hsδ : s - t < δ := by linarith [lt_of_lt_of_le hs.2 (min_le_left _ _)]
      have hpos : 0 < s - t := sub_pos.mpr hst
      rw [slope_def_module, dist_eq_norm]
      have hnorm : ‖(s - t)⁻¹ • (wCurve s - wCurve t) - rhsCurve t‖ ≤ η / 2 := by
        rw [ContinuousMap.norm_le _ (le_of_lt (half_pos hη))]
        intro x
        have hcont_x : Continuous (fun r : ℝ => rhsCurve r x) :=
          (ContinuousMap.evalCLM ℝ x).continuous.comp hrhsCurve_cont
        have hdiff_x : wCurve s x - wCurve t x = ∫ r in t..s, rhsCurve r x := by
          have hs_eq := hw (clampT hT s) x
          have ht_eq := hw (clampT hT t) x
          have hcls : (clampT hT s : ℝ) = s := clampT_of_mem hT ⟨by linarith [ht.1], le_of_lt hsT⟩
          have hclt : (clampT hT t : ℝ) = t := clampT_of_mem hT ⟨ht.1, le_of_lt ht.2⟩
          have hpull : ∀ r : ℝ, ∫ z, ((σ * ε ^ (d + 2))⁻¹ *
              Real.sin (w (clampT hT r, x + z) - w (clampT hT r, x))) ∂(ballMeasure d ε) =
              rhsCurve r x := fun r => by
            dsimp [rhsCurve, sinRhs, wCurve]
            exact integral_const_mul _ _
          change w (clampT hT s, x) - w (clampT hT t, x) = _
          rw [hs_eq, ht_eq, hcls, hclt]
          simp only [hpull, add_sub_add_left_eq_sub]
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (hcont_x.intervalIntegrable (μ := volume) 0 t)
            (hcont_x.intervalIntegrable (μ := volume) t s)
          exact (eq_sub_of_add_eq' hadd).symm
        have hconst : rhsCurve t x = (s - t)⁻¹ * ∫ _r in t..s, rhsCurve t x := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          field_simp [hpos.ne']
        change ‖(s - t)⁻¹ * (wCurve s x - wCurve t x) - rhsCurve t x‖ ≤ η / 2
        rw [hdiff_x, hconst, ← mul_sub, ← intervalIntegral.integral_sub
          (hcont_x.intervalIntegrable t s) intervalIntegrable_const,
          norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
        have hbd : ‖∫ r in t..s, (rhsCurve r x - rhsCurve t x)‖ ≤ (η / 2) * |s - t| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const (fun r hr => ?_)
          rw [Set.uIoc_of_le hst.le] at hr
          have hrδ : dist r t < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1.le)]
            linarith [hr.2]
          have := hδ hrδ
          rw [dist_eq_norm] at this
          exact (ContinuousMap.norm_coe_le_norm (rhsCurve r - rhsCurve t) x).trans (le_of_lt this)
        rw [abs_of_pos hpos] at hbd
        calc (s - t)⁻¹ * ‖∫ r in t..s, (rhsCurve r x - rhsCurve t x)‖
            ≤ (s - t)⁻¹ * ((η / 2) * (s - t)) :=
              mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hpos.le)
          _ = η / 2 := by field_simp [hpos.ne']
      exact lt_of_le_of_lt hnorm (half_lt_self hη)
  let toL1 : C(Torus d, ℝ) →L[ℝ] State d :=
    ContinuousMap.toLp (E := ℝ) 1 (volume : Measure (Torus d)) ℝ
  let uW : ℝ → State d := fun s => toL1 (wCurve s)
  have huW_cont : ContinuousOn uW (Icc 0 T) :=
    (toL1.continuous.comp hwCurve_cont).continuousOn
  have hu_cont : ContinuousOn u (Icc 0 T) :=
    hsol.1.mono (fun s hs => hs.1)
  have hdiff0 : (u - uW) 0 = 0 := by
    change u 0 - uW 0 = 0
    rw [sub_eq_zero]
    apply Lp.ext
    filter_upwards [hv₀, ContinuousMap.coeFn_toLp (E := ℝ) (p := 1)
      (μ := (volume : Measure (Torus d))) (𝕜 := ℝ) (wCurve 0)] with x hx0 hxw
    rw [hxw]
    have hw0 := hw (clampT hT 0) x
    have hcl0 : (clampT hT 0 : ℝ) = 0 := clampT_of_mem hT ⟨le_rfl, hT⟩
    change u 0 x = w (clampT hT 0, x)
    rw [hw0, hcl0, intervalIntegral.integral_same, add_zero, hx0]
  choose vU hvU_deriv hvU_ae using hsol.2
  let f' : ℝ → State d := fun s =>
    if hs : 0 ≤ s then vU s hs - toL1 (rhsCurve s) else 0
  have hf'_deriv : ∀ s ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt (u - uW) (f' s) (Ici s) s := by
    intro s hs
    have hd1 : HasDerivWithinAt u (vU s hs.1) (Ici s) s :=
      (hvU_deriv s hs.1).mono (Ici_subset_Ici.mpr hs.1)
    have hd2 : HasDerivWithinAt uW (toL1 (rhsCurve s)) (Ici s) s :=
      toL1.hasFDerivAt.comp_hasDerivWithinAt s (hwCurve_deriv s hs)
    simpa [f', hs.1] using hd1.sub hd2
  let K : ℝ := 2 * |(σ * ε ^ (d + 2))⁻¹| * (volume : Measure (Torus d)).real univ
  have hf'_bound : ∀ s ∈ Ico (0 : ℝ) T, ‖f' s‖ ≤ K * ‖(u - uW) s‖ := by
    intro s hs
    simp only [f', hs.1, dif_pos]
    refine interaction_lipschitz_L1 (u s) (uW s) (vU s hs.1) (toL1 (rhsCurve s))
      (hvU_ae s hs.1) ?_
    filter_upwards [ContinuousMap.coeFn_toLp (E := ℝ) (p := 1)
        (μ := (volume : Measure (Torus d))) (𝕜 := ℝ) (rhsCurve s),
      ContinuousMap.coeFn_toLp (E := ℝ) (p := 1)
        (μ := (volume : Measure (Torus d))) (𝕜 := ℝ) (wCurve s)] with x hxr hxw
    rw [hxr]
    change (σ * ε ^ (d + 2))⁻¹ *
        ∫ z, Real.sin (wCurve s (x + z) - wCurve s x) ∂(ballMeasure d ε) =
      (σ * ε ^ (d + 2))⁻¹ * ∫ y in interactionBall d ε x, Real.sin (uW s y - uW s x)
    congr 1
    rw [← setIntegral_interactionBall d ε x (fun y => Real.sin (wCurve s y - wCurve s x))]
    refine setIntegral_congr_ae (measurableSet_interactionBall d ε x) ?_
    filter_upwards [ContinuousMap.coeFn_toLp (E := ℝ) (p := 1)
      (μ := (volume : Measure (Torus d))) (𝕜 := ℝ) (wCurve s)] with y hy _
    rw [hy, hxw]
  have heq_zero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (hu_cont.sub huW_cont) hf'_deriv hdiff0 hf'_bound
  intro t
  have hut : u t.1 = uW t.1 := sub_eq_zero.mp (heq_zero t.1 t.2)
  have hcl : clampT hT t.1 = t := clampT_val hT t
  rw [hut]
  filter_upwards [ContinuousMap.coeFn_toLp (E := ℝ) (p := 1)
    (μ := (volume : Measure (Torus d))) (𝕜 := ℝ) (wCurve t.1)] with x hx
  have hwx : wCurve t.1 x = w (t, x) := by simp [wCurve, hcl]
  exact hwx.symm.trans hx.symm

/-! ### Section 4: One-step Banach-space bootstrap for C∞ spatial regularity -/

private structure SmoothIntEq (d : ℕ) (ε T : ℝ) (hT : 0 ≤ T) (V : Type)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] where
  G : V × V → V
  hG : ContDiff ℝ ∞ G
  u₀ : C(Torus d, V)
  hu₀ : ContDiff ℝ ∞ (fun x : E d => u₀ (proj d x))
  u : C(Icc (0 : ℝ) T × Torus d, V)
  heq : ∀ (t : Icc (0 : ℝ) T) (x : Torus d),
    u (t, x) = u₀ x +
      ∫ s in (0 : ℝ)..t.1,
        ∫ z, G (u (clampT hT s, x + z), u (clampT hT s, x)) ∂(ballMeasure d ε)

private lemma opNorm_prod_le_max {W V : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A B : W →L[ℝ] V) :
    ‖A.prod B‖ ≤ max ‖A‖ ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (le_trans (norm_nonneg A) (le_max_left _ _)) ?_
  intro v
  change max ‖A v‖ ‖B v‖ ≤ max ‖A‖ ‖B‖ * ‖v‖
  exact max_le
    ((A.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v)))
    ((B.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v)))

private lemma continuous_clm_prod_pair {X W V : Type*}
    [TopologicalSpace X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A B : X → (W →L[ℝ] V)} (hA : Continuous A) (hB : Continuous B) :
    Continuous (fun x => (A x).prod (B x)) := by
  have heq : (fun x => (A x).prod (B x)) =
      fun x => (ContinuousLinearMap.inl ℝ V V).comp (A x) +
        (ContinuousLinearMap.inr ℝ V V).comp (B x) := by
    ext x v <;> simp
  rw [heq]
  have h1 := ((ContinuousLinearMap.compL ℝ W V (V × V)) (ContinuousLinearMap.inl ℝ V V)).continuous.comp hA
  have h2 := ((ContinuousLinearMap.compL ℝ W V (V × V)) (ContinuousLinearMap.inr ℝ V V)).continuous.comp hB
  exact h1.add h2

private lemma lift_fderiv_torus {d : ℕ} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u₀ : C(Torus d, V)) (hu₀ : ContDiff ℝ ∞ (fun x : E d => u₀ (proj d x))) :
    ∃ u₀' : C(Torus d, E d →L[ℝ] V),
      (∀ x : E d, u₀' (proj d x) = fderiv ℝ (fun y : E d => u₀ (proj d y)) x) ∧
      ContDiff ℝ ∞ (fun x : E d => u₀' (proj d x)) := by
  let f₀ : E d → V := fun x => u₀ (proj d x)
  have hinv : ∀ y₁ y₂ : E d, proj d y₁ = proj d y₂ → fderiv ℝ f₀ y₁ = fderiv ℝ f₀ y₂ := by
    intro y₁ y₂ hproj
    let k : E d := y₂ - y₁
    have hsum : y₁ + k = y₂ := by dsimp [k]; abel
    have hshift : (f₀ ∘ fun y : E d => y + k) = f₀ := by
      funext y
      change u₀ (proj d (y + (y₂ - y₁))) = u₀ (proj d y)
      rw [map_add, map_sub, hproj, sub_self, add_zero]
    have hdiff : HasFDerivAt f₀ (fderiv ℝ f₀ y₂) (y₁ + k) := by
      rw [hsum]
      exact (hu₀.differentiable (by simp) y₂).hasFDerivAt
    have h1 : HasFDerivAt (fun y : E d => y + k) (ContinuousLinearMap.id ℝ (E d)) y₁ :=
      (hasFDerivAt_id y₁).add_const k
    have hcomp := hdiff.comp y₁ h1
    rw [ContinuousLinearMap.comp_id, hshift] at hcomp
    exact hcomp.fderiv
  let gFun : Torus d → (E d →L[ℝ] V) := fun x =>
    fderiv ℝ f₀ (Classical.choose (proj_surjective d x))
  have hg_eq : ∀ x : E d, gFun (proj d x) = fderiv ℝ f₀ x := fun x =>
    hinv _ x (Classical.choose_spec (proj_surjective d (proj d x)))
  have hg_smooth : ContDiff ℝ ∞ (fun x : E d => gFun (proj d x)) := by
    have heq : (fun x : E d => gFun (proj d x)) = fderiv ℝ f₀ := funext hg_eq
    rw [heq]
    exact hu₀.fderiv_right (by simp)
  have hg_cont : Continuous gFun := continuous_of_comp_proj hg_smooth.continuous
  exact ⟨⟨gFun, hg_cont⟩, hg_eq, hg_smooth⟩

private noncomputable def linKer {d : ℕ} {ε T : ℝ} {hT : 0 ≤ T} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (S : SmoothIntEq d ε T hT V) (F : C(Icc (0 : ℝ) T × Torus d, E d →L[ℝ] V))
    (q : (Icc (0 : ℝ) T × Torus d) × Torus d) : E d →L[ℝ] V :=
  (fderiv ℝ S.G (S.u (q.1.1, q.1.2 + q.2), S.u (q.1.1, q.1.2))).comp
    ((F (q.1.1, q.1.2 + q.2)).prod (F (q.1.1, q.1.2)))

private lemma continuous_linKer {d : ℕ} {ε T : ℝ} {hT : 0 ≤ T} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (S : SmoothIntEq d ε T hT V) (F : C(Icc (0 : ℝ) T × Torus d, E d →L[ℝ] V)) :
    Continuous (linKer S F) := by
  have hDG : Continuous (fun q : (Icc (0 : ℝ) T × Torus d) × Torus d =>
      fderiv ℝ S.G (S.u (q.1.1, q.1.2 + q.2), S.u (q.1.1, q.1.2))) :=
    (S.hG.continuous_fderiv (by simp)).comp
      ((S.u.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).add continuous_snd))).prodMk
        (S.u.continuous.comp continuous_fst))
  have hProd : Continuous (fun q : (Icc (0 : ℝ) T × Torus d) × Torus d =>
      (F (q.1.1, q.1.2 + q.2)).prod (F (q.1.1, q.1.2))) :=
    continuous_clm_prod_pair
      (F.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).add continuous_snd)))
      (F.continuous.comp continuous_fst)
  exact ((ContinuousLinearMap.compL ℝ (E d) (V × V) V).continuous₂).comp₂ hDG hProd

private noncomputable def linOp {d : ℕ} {ε T : ℝ} (hT : 0 ≤ T) {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (S : SmoothIntEq d ε T hT V) (u₀' : C(Torus d, E d →L[ℝ] V))
    (F : C(Icc (0 : ℝ) T × Torus d, E d →L[ℝ] V)) :
    C(Icc (0 : ℝ) T × Torus d, E d →L[ℝ] V) where
  toFun q := u₀' q.2 +
    ∫ s in (0 : ℝ)..q.1.1, ∫ z, linKer S F ((clampT hT s, q.2), z) ∂(ballMeasure d ε)
  continuous_toFun :=
    (u₀'.continuous.comp continuous_snd).add
      (continuous_intervalIntegral_param hT (continuous_integral_param (continuous_linKer S F)))

private lemma linOp_apply {d : ℕ} {ε T : ℝ} (hT : 0 ≤ T) {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (S : SmoothIntEq d ε T hT V) (u₀' : C(Torus d, E d →L[ℝ] V))
    (F : C(Icc (0 : ℝ) T × Torus d, E d →L[ℝ] V)) (t : Icc (0 : ℝ) T) (x : Torus d) :
    linOp hT S u₀' F (t, x) = u₀' x +
      ∫ s in (0 : ℝ)..t.1, ∫ z, linKer S F ((clampT hT s, x), z) ∂(ballMeasure d ε) :=
  rfl

private lemma exists_linear_deriv_solution {d : ℕ} {ε T : ℝ} (hT : 0 ≤ T) {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (S : SmoothIntEq d ε T hT V) (u₀' : C(Torus d, E d →L[ℝ] V)) :
    ∃ L : C(Icc (0 : ℝ) T × Torus d, E d →L[ℝ] V),
      ∀ (t : Icc (0 : ℝ) T) (x : Torus d),
        L (t, x) = u₀' x +
          ∫ s in (0 : ℝ)..t.1, ∫ z, linKer S L ((clampT hT s, x), z) ∂(ballMeasure d ε) := by
  have hDG_cont : Continuous (fun q : (Icc (0 : ℝ) T × Torus d) × Torus d =>
      fderiv ℝ S.G (S.u (q.1.1, q.1.2 + q.2), S.u (q.1.1, q.1.2))) :=
    (S.hG.continuous_fderiv (by simp)).comp
      ((S.u.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).add continuous_snd))).prodMk
        (S.u.continuous.comp continuous_fst))
  obtain ⟨M, hM0, hM⟩ := exists_norm_bound_compact hDG_cont
  let K : ℝ := M * (ballMeasure d ε).real univ
  have hK : 0 ≤ K := by positivity
  obtain ⟨L, hL⟩ := exists_fixedPoint_weighted hT (linOp hT S u₀') K hK
    (fun F₁ F₂ lam hlam C hC hF t x => by
      have hinner : ∀ s : Icc (0 : ℝ) T,
          ‖(∫ z, linKer S F₁ ((s, x), z) ∂(ballMeasure d ε)) -
            (∫ z, linKer S F₂ ((s, x), z) ∂(ballMeasure d ε))‖ ≤
            K * C * Real.exp (lam * s.1) := by
        intro s
        have hi1 : Integrable (fun z => linKer S F₁ ((s, x), z)) (ballMeasure d ε) :=
          ((continuous_linKer S F₁).comp
            (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hi2 : Integrable (fun z => linKer S F₂ ((s, x), z)) (ballMeasure d ε) :=
          ((continuous_linKer S F₂).comp
            (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [← integral_sub hi1 hi2]
        calc ‖∫ z, (linKer S F₁ ((s, x), z) - linKer S F₂ ((s, x), z)) ∂(ballMeasure d ε)‖
            ≤ ∫ z, ‖linKer S F₁ ((s, x), z) - linKer S F₂ ((s, x), z)‖ ∂(ballMeasure d ε) :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _z, (M * C * Real.exp (lam * s.1)) ∂(ballMeasure d ε) := by
              refine integral_mono (hi1.sub hi2).norm (integrable_const _) (fun z => ?_)
              have hsub : linKer S F₁ ((s, x), z) - linKer S F₂ ((s, x), z) =
                  (fderiv ℝ S.G (S.u (s, x + z), S.u (s, x))).comp
                    ((F₁ (s, x + z) - F₂ (s, x + z)).prod (F₁ (s, x) - F₂ (s, x))) := by
                ext v
                change (fderiv ℝ S.G (S.u (s, x + z), S.u (s, x))) (F₁ (s, x + z) v, F₁ (s, x) v) -
                    (fderiv ℝ S.G (S.u (s, x + z), S.u (s, x))) (F₂ (s, x + z) v, F₂ (s, x) v) =
                  (fderiv ℝ S.G (S.u (s, x + z), S.u (s, x)))
                    (F₁ (s, x + z) v - F₂ (s, x + z) v, F₁ (s, x) v - F₂ (s, x) v)
                exact (map_sub (fderiv ℝ S.G (S.u (s, x + z), S.u (s, x)))
                  (F₁ (s, x + z) v, F₁ (s, x) v) (F₂ (s, x + z) v, F₂ (s, x) v)).symm
              rw [hsub]
              calc ‖(fderiv ℝ S.G (S.u (s, x + z), S.u (s, x))).comp
                      ((F₁ (s, x + z) - F₂ (s, x + z)).prod (F₁ (s, x) - F₂ (s, x)))‖
                  ≤ ‖fderiv ℝ S.G (S.u (s, x + z), S.u (s, x))‖ *
                      ‖(F₁ (s, x + z) - F₂ (s, x + z)).prod (F₁ (s, x) - F₂ (s, x))‖ :=
                    ContinuousLinearMap.opNorm_comp_le _ _
                _ ≤ M * max ‖F₁ (s, x + z) - F₂ (s, x + z)‖ ‖F₁ (s, x) - F₂ (s, x)‖ :=
                    mul_le_mul (hM ((s, x), z)) (opNorm_prod_le_max _ _) (norm_nonneg _) hM0
                _ ≤ M * (C * Real.exp (lam * s.1)) :=
                    mul_le_mul_of_nonneg_left (max_le (hF s (x + z)) (hF s x)) hM0
                _ = M * C * Real.exp (lam * s.1) := by ring
          _ = K * C * Real.exp (lam * s.1) := by
              rw [integral_const, smul_eq_mul]; dsimp [K]; ring
      have hc1 : Continuous (fun s : ℝ =>
          ∫ z, linKer S F₁ ((clampT hT s, x), z) ∂(ballMeasure d ε)) :=
        (continuous_integral_param (continuous_linKer S F₁)).comp
          ((continuous_clampT hT).prodMk continuous_const)
      have hc2 : Continuous (fun s : ℝ =>
          ∫ z, linKer S F₂ ((clampT hT s, x), z) ∂(ballMeasure d ε)) :=
        (continuous_integral_param (continuous_linKer S F₂)).comp
          ((continuous_clampT hT).prodMk continuous_const)
      rw [linOp_apply, linOp_apply, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 t.1) (hc2.intervalIntegrable 0 t.1)]
      have hmono : ∫ s in (0 : ℝ)..t.1,
          ‖(∫ z, linKer S F₁ ((clampT hT s, x), z) ∂(ballMeasure d ε)) -
           (∫ z, linKer S F₂ ((clampT hT s, x), z) ∂(ballMeasure d ε))‖ ≤
          ∫ s in (0 : ℝ)..t.1, K * C * Real.exp (lam * s) := by
        refine intervalIntegral.integral_mono_on t.2.1
          ((hc1.sub hc2).norm.intervalIntegrable 0 t.1)
          ((continuous_const.mul ((continuous_const.mul continuous_id).rexp)).intervalIntegrable 0 t.1)
          (fun s hs => ?_)
        have hcl : (clampT hT s : ℝ) = s := clampT_of_mem hT ⟨hs.1, hs.2.trans t.2.2⟩
        simpa [hcl] using hinner (clampT hT s)
      calc ‖∫ s in (0 : ℝ)..t.1, _‖
          ≤ ∫ s in (0 : ℝ)..t.1, ‖_‖ := intervalIntegral.norm_integral_le_integral_norm t.2.1
        _ ≤ ∫ s in (0 : ℝ)..t.1, K * C * Real.exp (lam * s) := hmono
        _ = K * C * ((Real.exp (lam * t.1) - 1) / lam) := by
            rw [intervalIntegral.integral_const_mul, integral_exp_const_mul hlam])
  refine ⟨L, fun t x => ?_⟩
  have hpt : linOp hT S u₀' L (t, x) = L (t, x) := by rw [hL]
  exact hpt.symm

private lemma eval_lin_integral_eq {d : ℕ} {ε T : ℝ} (hT : 0 ≤ T) {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (S : SmoothIntEq d ε T hT V) (u₀' : C(Torus d, E d →L[ℝ] V))
    (L : C(Icc (0 : ℝ) T × Torus d, E d →L[ℝ] V))
    (hL_eq : ∀ (t : Icc (0 : ℝ) T) (x : Torus d),
      L (t, x) = u₀' x +
        ∫ s in (0 : ℝ)..t.1, ∫ z, linKer S L ((clampT hT s, x), z) ∂(ballMeasure d ε))
    (t : Icc (0 : ℝ) T) (x : Torus d) (h : E d) :
    L (t, x) h = u₀' x h +
      ∫ s in (0 : ℝ)..t.1,
        ∫ z, (fderiv ℝ S.G (S.u (clampT hT s, x + z), S.u (clampT hT s, x)))
          (L (clampT hT s, x + z) h, L (clampT hT s, x) h) ∂(ballMeasure d ε) := by
  let ev : (E d →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V h
  have houter : Continuous (fun s : ℝ =>
      ∫ z, linKer S L ((clampT hT s, x), z) ∂(ballMeasure d ε)) :=
    (continuous_integral_param (continuous_linKer S L)).comp
      ((continuous_clampT hT).prodMk continuous_const)
  have hinner : ∀ s : ℝ, Integrable (fun z => linKer S L ((clampT hT s, x), z)) (ballMeasure d ε) :=
    fun s => ((continuous_linKer S L).comp
      (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change ev (L (t, x)) = _
  rw [hL_eq t x, map_add]
  congr 1
  rw [← ev.intervalIntegral_comp_comm (houter.intervalIntegrable 0 t.1)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [← ev.integral_comp_comm (hinner s)]
  rfl

private lemma hasFDerivAt_of_linear_deriv_eq {d : ℕ} {ε T : ℝ} (hT : 0 ≤ T) {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (S : SmoothIntEq d ε T hT V) (u₀' : C(Torus d, E d →L[ℝ] V))
    (hu₀'_eq : ∀ x : E d, u₀' (proj d x) = fderiv ℝ (fun y : E d => S.u₀ (proj d y)) x)
    (L : C(Icc (0 : ℝ) T × Torus d, E d →L[ℝ] V))
    (hL_eq : ∀ (t : Icc (0 : ℝ) T) (x : Torus d),
      L (t, x) = u₀' x +
        ∫ s in (0 : ℝ)..t.1, ∫ z, linKer S L ((clampT hT s, x), z) ∂(ballMeasure d ε)) :
    ∀ (t : Icc (0 : ℝ) T) (x₀ : E d),
      HasFDerivAt (fun x : E d => S.u (t, proj d x)) (L (t, proj d x₀)) x₀ := by
  have hDG_cont : Continuous (fderiv ℝ S.G) := S.hG.continuous_fderiv (by simp)
  have hDG_comp_cont : Continuous (fun q : (Icc (0 : ℝ) T × Torus d) × Torus d =>
      fderiv ℝ S.G (S.u (q.1.1, q.1.2 + q.2), S.u (q.1.1, q.1.2))) :=
    hDG_cont.comp ((S.u.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).add continuous_snd))).prodMk
      (S.u.continuous.comp continuous_fst))
  obtain ⟨M, hM0, hM⟩ := exists_norm_bound_compact hDG_comp_cont
  obtain ⟨Ru, hRu0, hRu⟩ := exists_norm_bound_compact S.u.continuous
  obtain ⟨RL, hRL0, hRL⟩ := exists_norm_bound_compact L.continuous
  have hDG_uc : UniformContinuousOn (fderiv ℝ S.G) (Metric.closedBall (0 : V × V) Ru) :=
    (isCompact_closedBall (0 : V × V) Ru).uniformContinuousOn_of_continuous hDG_cont.continuousOn
  have hu₀'_uc : UniformContinuous u₀' := CompactSpace.uniformContinuous_of_continuous u₀'.continuous
  have hu_uc : UniformContinuous S.u := CompactSpace.uniformContinuous_of_continuous S.u.continuous
  have hunif_rem : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ (h : E d), ‖h‖ < δ → ∀ (t : Icc (0 : ℝ) T) (x : Torus d),
        ‖S.u (t, x + proj d h) - S.u (t, x) - L (t, x) h‖ ≤ η * ‖h‖ := by
    intro η hη
    set μtot := (ballMeasure d ε).real univ
    have hμtot : 0 ≤ μtot := ENNReal.toReal_nonneg
    set B : ℝ := (M + 1) * μtot
    have hB : 0 ≤ B := by positivity
    set Cgron : ℝ := 2 * Real.exp ((2 * B + 1) * T)
    have hCgron : 0 < Cgron := by positivity
    set ε₁ : ℝ := min 1 (η / (Cgron * (1 + T * μtot * RL + 1)))
    have hε₁_pos : 0 < ε₁ := lt_min zero_lt_one (by positivity)
    have hε₁_le1 : ε₁ ≤ 1 := min_le_left _ _
    obtain ⟨δG, hδG_pos, hδG⟩ := Metric.uniformContinuousOn_iff.mp hDG_uc ε₁ hε₁_pos
    obtain ⟨δu, hδu_pos, hδu⟩ := Metric.uniformContinuous_iff.mp hu_uc δG hδG_pos
    obtain ⟨δ0, hδ0_pos, hδ0⟩ := Metric.uniformContinuous_iff.mp hu₀'_uc ε₁ hε₁_pos
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      ((continuous_proj d).continuousAt (x := 0)) (min δu δ0) (lt_min hδu_pos hδ0_pos)
    refine ⟨δ, hδ_pos, fun h hh => ?_⟩
    have hproj_lt : ∀ τ ∈ Icc (0 : ℝ) 1, dist (proj d (τ • h)) 0 < min δu δ0 := by
      intro τ hτ
      have hτh : dist (τ • h) 0 < δ := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hτ.1]
        calc τ * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg h)
          _ = ‖h‖ := one_mul _
          _ < δ := hh
      simpa [map_zero] using hδ hτh
    have hproj_h_lt_u : dist (proj d h) 0 < δu := by
      have := hproj_lt 1 ⟨zero_le_one, le_rfl⟩
      rw [one_smul] at this
      exact lt_of_lt_of_le this (min_le_left _ _)
    have hu₀_rem : ∀ x : Torus d, ‖S.u₀ (x + proj d h) - S.u₀ x - u₀' x h‖ ≤ ε₁ * ‖h‖ := by
      intro x
      obtain ⟨x_lift, hx_lift⟩ := proj_surjective d x
      have hftc := ftc_segment_sub (S.hu₀.of_le (by simp)) x_lift (x_lift + h)
      have hsub_eq : S.u₀ (x + proj d h) - S.u₀ x =
          ∫ τ in (0 : ℝ)..1, u₀' (x + proj d (τ • h)) h := by
        rw [← hx_lift, ← (proj d).map_add]
        convert hftc using 1
        refine intervalIntegral.integral_congr fun τ _ => ?_
        have h1 : x_lift + h - x_lift = h := add_sub_cancel_left x_lift h
        rw [h1, ← hu₀'_eq (x_lift + τ • h), (proj d).map_add, hx_lift]
      have hconst : u₀' x h = ∫ _τ in (0 : ℝ)..1, u₀' x h := by simp
      have hcont_τ : Continuous (fun τ : ℝ => u₀' (x + proj d (τ • h)) h) :=
        ((u₀'.continuous.comp (continuous_const.add
          ((continuous_proj d).comp (continuous_id.smul continuous_const)))).clm_apply
          continuous_const)
      rw [hsub_eq, hconst, ← intervalIntegral.integral_sub (hcont_τ.intervalIntegrable 0 1)
        intervalIntegrable_const]
      have hbd : ‖∫ τ in (0 : ℝ)..1, (u₀' (x + proj d (τ • h)) h - u₀' x h)‖ ≤
          (ε₁ * ‖h‖) * |(1 : ℝ) - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const (fun τ hτ => ?_)
        rw [Set.uIoc_of_le zero_le_one] at hτ
        have hdist : dist (x + proj d (τ • h)) x < δ0 := by
          have h1 := lt_of_lt_of_le (hproj_lt τ ⟨hτ.1.le, hτ.2⟩) (min_le_right _ _)
          simpa [dist_eq_norm] using h1
        have hdu := hδ0 hdist
        rw [dist_eq_norm] at hdu
        change ‖(u₀' (x + proj d (τ • h)) - u₀' x) h‖ ≤ ε₁ * ‖h‖
        exact ((u₀' (x + proj d (τ • h)) - u₀' x).le_opNorm h).trans
          (mul_le_mul_of_nonneg_right hdu.le (norm_nonneg h))
      simpa using hbd
    let remF : ℝ × Torus d → V := fun q =>
      S.u (clampT hT q.1, q.2 + proj d h) - S.u (clampT hT q.1, q.2) -
        L (clampT hT q.1, q.2) h
    have hremF_cont : Continuous remF :=
      ((S.u.continuous.comp (((continuous_clampT hT).comp continuous_fst).prodMk
        (continuous_snd.add continuous_const))).sub
        (S.u.continuous.comp (((continuous_clampT hT).comp continuous_fst).prodMk
          continuous_snd))).sub
        ((L.continuous.comp (((continuous_clampT hT).comp continuous_fst).prodMk
          continuous_snd)).clm_apply continuous_const)
    let remCurve : ℝ → C(Torus d, V) := fun s =>
      ⟨fun x => remF (s, x), hremF_cont.comp (continuous_const.prodMk continuous_id)⟩
    have hremCurve_cont : Continuous remCurve := continuous_curry_compact hremF_cont
    let e : ℝ → ℝ := fun s => ‖remCurve s‖
    have he_cont : ContinuousOn e (Icc 0 T) := hremCurve_cont.norm.continuousOn
    have he_nonneg : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ e s := fun s _ => norm_nonneg _
    set A : ℝ := (ε₁ + T * μtot * ε₁ * RL) * ‖h‖
    have hA : 0 ≤ A := by positivity
    have he_le : ∀ t ∈ Icc (0 : ℝ) T, e t ≤ A + B * ∫ s in (0 : ℝ)..t, e s := by
      intro t ht
      have hint_e : IntervalIntegrable e volume 0 t :=
        (hremCurve_cont.norm).intervalIntegrable 0 t
      have hrhs_nonneg : 0 ≤ A + B * ∫ s in (0 : ℝ)..t, e s := by
        have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, e s :=
          intervalIntegral.integral_nonneg ht.1 (fun s _ => norm_nonneg _)
        positivity
      rw [ContinuousMap.norm_le _ hrhs_nonneg]
      intro x
      set tc : Icc (0 : ℝ) T := clampT hT t
      have htc : tc.1 = t := clampT_of_mem hT ht
      change ‖S.u (tc, x + proj d h) - S.u (tc, x) - L (tc, x) h‖ ≤ _
      let I1 : ℝ → V := fun s =>
        ∫ z, S.G (S.u (clampT hT s, x + proj d h + z), S.u (clampT hT s, x + proj d h)) ∂(ballMeasure d ε)
      let I2 : ℝ → V := fun s =>
        ∫ z, S.G (S.u (clampT hT s, x + z), S.u (clampT hT s, x)) ∂(ballMeasure d ε)
      let I3 : ℝ → V := fun s =>
        ∫ z, (fderiv ℝ S.G (S.u (clampT hT s, x + z), S.u (clampT hT s, x)))
          (L (clampT hT s, x + z) h, L (clampT hT s, x) h) ∂(ballMeasure d ε)
      have hG_comp_cont : Continuous (fun q : (Icc (0 : ℝ) T × Torus d) × Torus d =>
          S.G (S.u (q.1.1, q.1.2 + q.2), S.u (q.1.1, q.1.2))) :=
        S.hG.continuous.comp ((S.u.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).add continuous_snd))).prodMk
          (S.u.continuous.comp continuous_fst))
      have hI1_cont : Continuous I1 :=
        (continuous_integral_param hG_comp_cont).comp ((continuous_clampT hT).prodMk continuous_const)
      have hI2_cont : Continuous I2 :=
        (continuous_integral_param hG_comp_cont).comp ((continuous_clampT hT).prodMk continuous_const)
      have hI3_cont : Continuous I3 :=
        (continuous_integral_param (H := fun q : (Icc (0 : ℝ) T × Torus d) × Torus d =>
          (fderiv ℝ S.G (S.u (q.1.1, q.1.2 + q.2), S.u (q.1.1, q.1.2)))
            (L (q.1.1, q.1.2 + q.2) h, L (q.1.1, q.1.2) h))
          (hDG_comp_cont.clm_apply
            (((L.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
              ((continuous_snd.comp continuous_fst).add continuous_snd))).clm_apply continuous_const).prodMk
              ((L.continuous.comp continuous_fst).clm_apply continuous_const)))).comp
          ((continuous_clampT hT).prodMk continuous_const)
      have hrem_eq : S.u (tc, x + proj d h) - S.u (tc, x) - L (tc, x) h =
          (S.u₀ (x + proj d h) - S.u₀ x - u₀' x h) +
          ∫ s in (0 : ℝ)..t, (I1 s - I2 s - I3 s) := by
        have h1 : S.u (tc, x + proj d h) = S.u₀ (x + proj d h) + ∫ s in (0 : ℝ)..t, I1 s := by
          simpa [htc, I1] using S.heq tc (x + proj d h)
        have h2 : S.u (tc, x) = S.u₀ x + ∫ s in (0 : ℝ)..t, I2 s := by
          simpa [htc, I2] using S.heq tc x
        have h3 : L (tc, x) h = u₀' x h + ∫ s in (0 : ℝ)..t, I3 s := by
          simpa [htc, I3] using eval_lin_integral_eq hT S u₀' L hL_eq tc x h
        have hsub1 : (∫ s in (0 : ℝ)..t, I1 s) - (∫ s in (0 : ℝ)..t, I2 s) =
            ∫ s in (0 : ℝ)..t, (I1 s - I2 s) :=
          (intervalIntegral.integral_sub (hI1_cont.intervalIntegrable 0 t)
            (hI2_cont.intervalIntegrable 0 t)).symm
        have hsub2 : (∫ s in (0 : ℝ)..t, (I1 s - I2 s)) - (∫ s in (0 : ℝ)..t, I3 s) =
            ∫ s in (0 : ℝ)..t, (I1 s - I2 s - I3 s) :=
          (intervalIntegral.integral_sub (f := fun s => I1 s - I2 s)
            ((hI1_cont.sub hI2_cont).intervalIntegrable 0 t)
            (hI3_cont.intervalIntegrable 0 t)).symm
        rw [h1, h2, h3, ← hsub2, ← hsub1]
        abel
      have hI_bd : ∀ s ∈ Icc (0 : ℝ) t,
          ‖I1 s - I2 s - I3 s‖ ≤ μtot * ε₁ * RL * ‖h‖ + B * e s := by
        intro s _
        set sc := clampT hT s
        let f1 : Torus d → V := fun z => S.G (S.u (sc, x + proj d h + z), S.u (sc, x + proj d h))
        let f2 : Torus d → V := fun z => S.G (S.u (sc, x + z), S.u (sc, x))
        let f3 : Torus d → V := fun z =>
          (fderiv ℝ S.G (S.u (sc, x + z), S.u (sc, x))) (L (sc, x + z) h, L (sc, x) h)
        have hi1 : Integrable f1 (ballMeasure d ε) :=
          (hG_comp_cont.comp ((continuous_const (y := (sc, x + proj d h))).prodMk continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hi2 : Integrable f2 (ballMeasure d ε) :=
          (hG_comp_cont.comp ((continuous_const (y := (sc, x))).prodMk continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hi3 : Integrable f3 (ballMeasure d ε) :=
          ((hDG_comp_cont.comp ((continuous_const (y := (sc, x))).prodMk continuous_id)).clm_apply
            (((L.continuous.comp ((continuous_const (y := sc)).prodMk
              (continuous_const.add continuous_id))).clm_apply continuous_const).prodMk
              continuous_const)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hsub_int : I1 s - I2 s - I3 s = ∫ z, (f1 z - f2 z - f3 z) ∂(ballMeasure d ε) := by
          change (∫ z, f1 z ∂(ballMeasure d ε)) - (∫ z, f2 z ∂(ballMeasure d ε)) -
              (∫ z, f3 z ∂(ballMeasure d ε)) = _
          have hi12 : Integrable (fun z => f1 z - f2 z) (ballMeasure d ε) := hi1.sub hi2
          rw [← integral_sub hi1 hi2, ← integral_sub hi12 hi3]
        rw [hsub_int]
        calc ‖∫ z, (f1 z - f2 z - f3 z) ∂(ballMeasure d ε)‖
            ≤ ∫ z, ‖f1 z - f2 z - f3 z‖ ∂(ballMeasure d ε) := norm_integral_le_integral_norm _
          _ ≤ ∫ _z, (ε₁ * RL * ‖h‖ + (M + 1) * e s) ∂(ballMeasure d ε) := by
              refine integral_mono ((hi1.sub hi2).sub hi3).norm (integrable_const _) (fun z => ?_)
              set p : V × V := (S.u (sc, x + z), S.u (sc, x))
              set q : V × V := (S.u (sc, x + proj d h + z), S.u (sc, x + proj d h))
              set Lvec : V × V := (L (sc, x + z) h, L (sc, x) h)
              set Rvec : V × V := (q.1 - p.1 - Lvec.1, q.2 - p.2 - Lvec.2)
              have hqp_split : q - p = Lvec + Rvec := by ext <;> simp [Lvec, Rvec]
              have hR_norm : ‖Rvec‖ ≤ e s := by
                have h1 : ‖q.1 - p.1 - Lvec.1‖ ≤ e s := by
                  have hxz : x + proj d h + z = (x + z) + proj d h := by abel
                  simpa [q, p, Lvec, hxz, e, remCurve, remF, sc] using
                    ContinuousMap.norm_coe_le_norm (remCurve s) (x + z)
                have h2 : ‖q.2 - p.2 - Lvec.2‖ ≤ e s := by
                  simpa [q, p, Lvec, e, remCurve, remF, sc] using
                    ContinuousMap.norm_coe_le_norm (remCurve s) x
                exact max_le h1 h2
              have hL_norm : ‖Lvec‖ ≤ RL * ‖h‖ :=
                max_le
                  (((L (sc, x + z)).le_opNorm h).trans
                    (mul_le_mul_of_nonneg_right (hRL (sc, x + z)) (norm_nonneg h)))
                  (((L (sc, x)).le_opNorm h).trans
                    (mul_le_mul_of_nonneg_right (hRL (sc, x)) (norm_nonneg h)))
              have hqp_norm : ‖q - p‖ ≤ RL * ‖h‖ + e s := by
                rw [hqp_split]; exact (norm_add_le Lvec Rvec).trans (add_le_add hL_norm hR_norm)
              have hrew := ftc_diff_sub_linear (S.hG.of_le (by simp)) p q Lvec Rvec hqp_split
              have hp_mem : p ∈ Metric.closedBall (0 : V × V) Ru := by
                rw [Metric.mem_closedBall, dist_zero_right]
                exact max_le (hRu _) (hRu _)
              have hq_mem : q ∈ Metric.closedBall (0 : V × V) Ru := by
                rw [Metric.mem_closedBall, dist_zero_right]
                exact max_le (hRu _) (hRu _)
              have hdist_qp : dist q p < δG := by
                have hd1 : dist q.1 p.1 < δG := by
                  have hxz : x + proj d h + z = (x + z) + proj d h := by abel
                  have hpair : dist (sc, (x + z) + proj d h) (sc, x + z) < δu := by
                    change max (dist sc sc) (dist ((x + z) + proj d h) (x + z)) < δu
                    simpa [dist_eq_norm, hδu_pos] using hproj_h_lt_u
                  simpa [q, p, hxz] using hδu hpair
                have hd2 : dist q.2 p.2 < δG := by
                  have hpair : dist (sc, x + proj d h) (sc, x) < δu := by
                    change max (dist sc sc) (dist (x + proj d h) x) < δu
                    simpa [dist_eq_norm, hδu_pos] using hproj_h_lt_u
                  exact hδu hpair
                exact max_lt hd1 hd2
              have hint_rem_bd : ‖∫ τ in (0 : ℝ)..1,
                  (fderiv ℝ S.G (p + τ • (q - p)) - fderiv ℝ S.G p) (q - p)‖ ≤
                  ε₁ * ‖q - p‖ := by
                have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
                  (b := 1) (C := ε₁ * ‖q - p‖)
                  (f := fun τ => (fderiv ℝ S.G (p + τ • (q - p)) - fderiv ℝ S.G p) (q - p))
                  (fun τ hτ => by
                    rw [Set.uIoc_of_le zero_le_one] at hτ
                    have hmem_τ : p + τ • (q - p) ∈ Metric.closedBall (0 : V × V) Ru := by
                      have hconv := convex_closedBall (0 : V × V) Ru
                      have hcomb : p + τ • (q - p) = (1 - τ) • p + τ • q := by
                        rw [sub_smul, one_smul, smul_sub]; abel
                      rw [hcomb]
                      exact hconv hp_mem hq_mem (by linarith [hτ.2]) hτ.1.le (by ring)
                    have hdist_τ : dist (p + τ • (q - p)) p < δG := by
                      rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
                        Real.norm_of_nonneg hτ.1.le]
                      calc τ * ‖q - p‖ ≤ 1 * ‖q - p‖ :=
                            mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg _)
                        _ = dist q p := by rw [one_mul, dist_eq_norm]
                        _ < δG := hdist_qp
                    have hdg_lt := hδG (p + τ • (q - p)) hmem_τ p hp_mem hdist_τ
                    rw [dist_eq_norm] at hdg_lt
                    exact ((fderiv ℝ S.G (p + τ • (q - p)) - fderiv ℝ S.G p).le_opNorm
                      (q - p)).trans (mul_le_mul_of_nonneg_right hdg_lt.le (norm_nonneg _)))
                simpa using hbd
              have hfirst_bd : ‖(fderiv ℝ S.G p) Rvec‖ ≤ M * e s :=
                ((fderiv ℝ S.G p).le_opNorm Rvec).trans
                  (mul_le_mul (hM ((sc, x), z)) hR_norm (norm_nonneg _) hM0)
              change ‖S.G q - S.G p - (fderiv ℝ S.G p) Lvec‖ ≤ _
              rw [hrew]
              calc ‖(fderiv ℝ S.G p) Rvec +
                      ∫ τ in (0 : ℝ)..1,
                        (fderiv ℝ S.G (p + τ • (q - p)) - fderiv ℝ S.G p) (q - p)‖
                  ≤ ‖(fderiv ℝ S.G p) Rvec‖ +
                      ‖∫ τ in (0 : ℝ)..1,
                        (fderiv ℝ S.G (p + τ • (q - p)) - fderiv ℝ S.G p) (q - p)‖ :=
                    norm_add_le _ _
                _ ≤ M * e s + ε₁ * ‖q - p‖ := add_le_add hfirst_bd hint_rem_bd
                _ ≤ M * e s + ε₁ * (RL * ‖h‖ + e s) :=
                    add_le_add le_rfl (mul_le_mul_of_nonneg_left hqp_norm hε₁_pos.le)
                _ ≤ M * e s + ε₁ * RL * ‖h‖ + 1 * e s := by
                    have : ε₁ * e s ≤ 1 * e s :=
                      mul_le_mul_of_nonneg_right hε₁_le1 (norm_nonneg _)
                    linarith
                _ = ε₁ * RL * ‖h‖ + (M + 1) * e s := by ring
          _ = μtot * ε₁ * RL * ‖h‖ + B * e s := by
              rw [integral_const, smul_eq_mul]; dsimp [μtot, B]; ring
      rw [hrem_eq]
      have hint_bd : ‖∫ s in (0 : ℝ)..t, (I1 s - I2 s - I3 s)‖ ≤
          T * μtot * ε₁ * RL * ‖h‖ + B * ∫ s in (0 : ℝ)..t, e s := by
        have h1 : ‖∫ s in (0 : ℝ)..t, (I1 s - I2 s - I3 s)‖ ≤
            ∫ s in (0 : ℝ)..t, ‖I1 s - I2 s - I3 s‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
        have h2 : ∫ s in (0 : ℝ)..t, ‖I1 s - I2 s - I3 s‖ ≤
            ∫ s in (0 : ℝ)..t, (μtot * ε₁ * RL * ‖h‖ + B * e s) :=
          intervalIntegral.integral_mono_on ht.1
            (((hI1_cont.sub hI2_cont).sub hI3_cont).norm.intervalIntegrable 0 t)
            (intervalIntegrable_const.add (hint_e.const_mul B)) hI_bd
        have h3 : ∫ s in (0 : ℝ)..t, (μtot * ε₁ * RL * ‖h‖ + B * e s) =
            t * (μtot * ε₁ * RL * ‖h‖) + B * ∫ s in (0 : ℝ)..t, e s := by
          rw [intervalIntegral.integral_add intervalIntegrable_const (hint_e.const_mul B),
            intervalIntegral.integral_const, sub_zero, smul_eq_mul,
            intervalIntegral.integral_const_mul]
        have h4 : t * (μtot * ε₁ * RL * ‖h‖) ≤ T * (μtot * ε₁ * RL * ‖h‖) :=
          mul_le_mul_of_nonneg_right ht.2 (by positivity)
        linarith
      calc ‖(S.u₀ (x + proj d h) - S.u₀ x - u₀' x h) +
              ∫ s in (0 : ℝ)..t, (I1 s - I2 s - I3 s)‖
          ≤ ‖S.u₀ (x + proj d h) - S.u₀ x - u₀' x h‖ +
              ‖∫ s in (0 : ℝ)..t, (I1 s - I2 s - I3 s)‖ := norm_add_le _ _
        _ ≤ ε₁ * ‖h‖ + (T * μtot * ε₁ * RL * ‖h‖ + B * ∫ s in (0 : ℝ)..t, e s) :=
            add_le_add (hu₀_rem x) hint_bd
        _ = A + B * ∫ s in (0 : ℝ)..t, e s := by dsimp [A]; ring
    have hgron := weighted_sup_gronwall hT hA hB he_cont he_nonneg he_le
    intro t x
    have h1 : ‖S.u (t, x + proj d h) - S.u (t, x) - L (t, x) h‖ ≤ e t.1 := by
      simpa [e, remCurve, remF, clampT_val hT t] using
        ContinuousMap.norm_coe_le_norm (remCurve t.1) x
    have h2 := hgron t.1 t.2
    have h3 : Cgron * A ≤ η * ‖h‖ := by
      have hε₁_le2 : ε₁ ≤ η / (Cgron * (1 + T * μtot * RL + 1)) := min_le_right _ _
      have hfac : 1 + T * μtot * RL ≤ 1 + T * μtot * RL + 1 := by linarith
      have hpos_den : 0 < Cgron * (1 + T * μtot * RL + 1) := by positivity
      calc Cgron * A = Cgron * (1 + T * μtot * RL) * ε₁ * ‖h‖ := by dsimp [A]; ring
        _ ≤ Cgron * (1 + T * μtot * RL + 1) * ε₁ * ‖h‖ := by gcongr
        _ ≤ Cgron * (1 + T * μtot * RL + 1) * (η / (Cgron * (1 + T * μtot * RL + 1))) * ‖h‖ := by
            gcongr
        _ = η * ‖h‖ := by field_simp [hpos_den.ne']
    exact h1.trans (h2.trans h3)
  intro t x₀
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif_rem c hc
  filter_upwards [Metric.ball_mem_nhds (0 : E d) hδ_pos] with h hh
  have hh_norm : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh
  simpa [(proj d).map_add] using hδ h hh_norm t (proj d x₀)

private lemma bootstrap_step {d : ℕ} {ε T : ℝ} (hT : 0 ≤ T) {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (S : SmoothIntEq d ε T hT V) :
    ∃ (S' : SmoothIntEq d ε T hT (V × (E d →L[ℝ] V))),
      (∀ p, (S'.u p).1 = S.u p) ∧
      (∀ (t : Icc (0 : ℝ) T) (x₀ : E d),
        HasFDerivAt (fun x : E d => S.u (t, proj d x)) (S'.u (t, proj d x₀)).2 x₀) := by
  obtain ⟨u₀', hu₀'_eq, hu₀'_smooth⟩ := lift_fderiv_torus S.u₀ S.hu₀
  obtain ⟨L, hL_eq⟩ := exists_linear_deriv_solution hT S u₀'
  have hHasFDeriv := hasFDerivAt_of_linear_deriv_eq hT S u₀' hu₀'_eq L hL_eq
  let G' : (V × (E d →L[ℝ] V)) × (V × (E d →L[ℝ] V)) → V × (E d →L[ℝ] V) :=
    fun q => (S.G (q.1.1, q.2.1), (fderiv ℝ S.G (q.1.1, q.2.1)).comp (q.1.2.prod q.2.2))
  have hG' : ContDiff ℝ ∞ G' := by
    refine ContDiff.prodMk ?_ ?_
    · exact S.hG.comp ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd))
    · have h1 : ContDiff ℝ ∞ (fun q : (V × (E d →L[ℝ] V)) × (V × (E d →L[ℝ] V)) =>
          fderiv ℝ S.G (q.1.1, q.2.1)) :=
        (S.hG.fderiv_right (by simp)).comp
          ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd))
      have h2 : ContDiff ℝ ∞ (fun q : (V × (E d →L[ℝ] V)) × (V × (E d →L[ℝ] V)) =>
          q.1.2.prod q.2.2) := by
        have heq : (fun q : (V × (E d →L[ℝ] V)) × (V × (E d →L[ℝ] V)) => q.1.2.prod q.2.2) =
            fun q => (ContinuousLinearMap.inl ℝ V V).comp q.1.2 +
              (ContinuousLinearMap.inr ℝ V V).comp q.2.2 := by
          ext q v <;> simp
        rw [heq]
        exact (contDiff_const.clm_comp (contDiff_snd.comp contDiff_fst)).add
          (contDiff_const.clm_comp (contDiff_snd.comp contDiff_snd))
      exact h1.clm_comp h2
  let u₀_aug : C(Torus d, V × (E d →L[ℝ] V)) :=
    ⟨fun x => (S.u₀ x, u₀' x), S.u₀.continuous.prodMk u₀'.continuous⟩
  let u_aug : C(Icc (0 : ℝ) T × Torus d, V × (E d →L[ℝ] V)) :=
    ⟨fun p => (S.u p, L p), S.u.continuous.prodMk L.continuous⟩
  have hprod_eq : ∀ (t : Icc (0 : ℝ) T) (x : Torus d),
      u_aug (t, x) = u₀_aug x +
        ∫ s in (0 : ℝ)..t.1,
          ∫ z, G' (u_aug (clampT hT s, x + z), u_aug (clampT hT s, x)) ∂(ballMeasure d ε) := by
    intro t x
    let fstCLM : (V × (E d →L[ℝ] V)) →L[ℝ] V := ContinuousLinearMap.fst ℝ V (E d →L[ℝ] V)
    let sndCLM : (V × (E d →L[ℝ] V)) →L[ℝ] (E d →L[ℝ] V) :=
      ContinuousLinearMap.snd ℝ V (E d →L[ℝ] V)
    have hG'_cont : Continuous (fun q : (Icc (0 : ℝ) T × Torus d) × Torus d =>
        G' (u_aug (q.1.1, q.1.2 + q.2), u_aug (q.1.1, q.1.2))) :=
      hG'.continuous.comp ((u_aug.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).add continuous_snd))).prodMk
        (u_aug.continuous.comp continuous_fst))
    have houter_cont : Continuous (fun s : ℝ =>
        ∫ z, G' (u_aug (clampT hT s, x + z), u_aug (clampT hT s, x)) ∂(ballMeasure d ε)) :=
      (continuous_integral_param hG'_cont).comp ((continuous_clampT hT).prodMk continuous_const)
    have hinner_int : ∀ s : ℝ,
        Integrable (fun z => G' (u_aug (clampT hT s, x + z), u_aug (clampT hT s, x)))
          (ballMeasure d ε) := fun s =>
      (hG'_cont.comp ((continuous_const (y := (clampT hT s, x))).prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    refine Prod.ext ?_ ?_
    · change S.u (t, x) = S.u₀ x + fstCLM (∫ s in (0 : ℝ)..t.1, _)
      rw [← fstCLM.intervalIntegral_comp_comm (houter_cont.intervalIntegrable 0 t.1)]
      rw [S.heq t x]
      congr 1
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [← fstCLM.integral_comp_comm (hinner_int s)]
      rfl
    · change L (t, x) = u₀' x + sndCLM (∫ s in (0 : ℝ)..t.1, _)
      rw [← sndCLM.intervalIntegral_comp_comm (houter_cont.intervalIntegrable 0 t.1)]
      rw [hL_eq t x]
      congr 1
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [← sndCLM.integral_comp_comm (hinner_int s)]
      rfl
  refine ⟨⟨G', hG', u₀_aug, S.hu₀.prodMk hu₀'_smooth, u_aug, hprod_eq⟩, fun _ => rfl, hHasFDeriv⟩

private lemma smoothIntEq_contDiff {d : ℕ} {ε T : ℝ} (hT : 0 ≤ T) :
    ∀ (k : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (S : SmoothIntEq d ε T hT V) (t : Icc (0 : ℝ) T),
      ContDiff ℝ (k : WithTop ℕ∞) (fun x : E d => S.u (t, proj d x)) := by
  intro k
  induction k with
  | zero =>
    intro V _ _ _ S t
    rw [Nat.cast_zero, contDiff_zero]
    exact S.u.continuous.comp (continuous_const.prodMk (continuous_proj d))
  | succ k ih =>
    intro V _ _ _ S t
    obtain ⟨S', _, hderiv⟩ := bootstrap_step hT S
    have hcast : ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 := by simp
    rw [hcast, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hderiv t x).differentiableAt, fun h => by simp at h, ?_⟩
    have hfderiv_eq : fderiv ℝ (fun x : E d => S.u (t, proj d x)) =
        fun x : E d => (S'.u (t, proj d x)).2 := by
      funext x
      exact (hderiv t x).fderiv
    rw [hfderiv_eq]
    exact contDiff_snd.comp (ih (V × (E d →L[ℝ] V)) S' t)

end OMA.P_mo_452872

/-! ### Section 5: Main Theorem -/

open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_452872.main := by
  intro d _hd ε σ _hε _hσ u hsol hu₀ t ht
  open MeasureTheory Set in
  open OMA.S_mo_452872 OMA.P_mo_452872 in
  rcases hu₀ with ⟨v₀, hv₀_smooth, hv₀_ae⟩
  let T : ℝ := t + 1
  have hT : 0 ≤ T := by dsimp [T]; linarith [show (0 : ℝ) ≤ t from ht]
  obtain ⟨w, hw⟩ := exists_cont_solution_on_Icc (d := d) (ε := ε) (σ := σ) hT v₀
  have hmatch := cont_solution_eq_L1_solution hT hsol hv₀_ae hw
  let G0 : ℝ × ℝ → ℝ := fun q => (σ * ε ^ (d + 2))⁻¹ * Real.sin (q.1 - q.2)
  have hG0 : ContDiff ℝ ∞ G0 :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_fst.sub contDiff_snd))
  let S0 : SmoothIntEq d ε T hT ℝ := ⟨G0, hG0, v₀, hv₀_smooth, w, hw⟩
  let tIcc : Icc (0 : ℝ) T := ⟨t, ht, by dsimp [T]; linarith⟩
  have hsmooth : ContDiff ℝ ∞ (fun z : E d => w (tIcc, proj d z)) := by
    rw [contDiff_infty]
    intro k
    exact smoothIntEq_contDiff hT k ℝ S0 tIcc
  refine ⟨⟨fun x => w (tIcc, x), w.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    hsmooth, hmatch tIcc⟩
