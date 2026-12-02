import OMAStatements.S_mo_381781

open Set MeasureTheory Filter Topology

namespace DisproofMo381781

open OMA.S_mo_381781

private def dot (u p : ℝ × ℝ) : ℝ := u.1 * p.1 + u.2 * p.2

private def proj (x₀ : ℝ) (p : ℝ × ℝ) : ℝ := p.1 + x₀ * p.2

private def slice (K : Set (ℝ × ℝ)) (x₀ t : ℝ) : Set ℝ :=
  {s : ℝ | (t - x₀ * s, s) ∈ K}

private noncomputable def sliceLen (K : Set (ℝ × ℝ)) (x₀ t : ℝ) : ℝ :=
  (volume (slice K x₀ t)).toReal

private noncomputable def tMin (K : Set (ℝ × ℝ)) (x₀ : ℝ) : ℝ :=
  sInf (proj x₀ '' K)

private noncomputable def tMax (K : Set (ℝ × ℝ)) (x₀ : ℝ) : ℝ :=
  sSup (proj x₀ '' K)

private lemma continuous_proj (x₀ : ℝ) : Continuous (proj x₀) := by
  unfold proj; fun_prop

private lemma isCompact_convexPolygon {K : Set (ℝ × ℝ)} (hK : IsConvexPolygon K) :
    IsCompact K := by
  rcases hK with ⟨S, rfl, _⟩
  exact S.finite_toSet.isCompact_convexHull ℝ

private lemma convex_convexPolygon {K : Set (ℝ × ℝ)} (hK : IsConvexPolygon K) :
    Convex ℝ K := by
  rcases hK with ⟨S, rfl, _⟩
  exact convex_convexHull ℝ (S : Set (ℝ × ℝ))

private lemma nonempty_of_int {K : Set (ℝ × ℝ)} (h : (interior K).Nonempty) : K.Nonempty :=
  h.mono interior_subset

private lemma tMin_lt_tMax {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K)
    (hK_int : (interior K).Nonempty) (x₀ : ℝ) :
    tMin K x₀ < tMax K x₀ := by
  rcases hK_int with ⟨p, hp⟩
  rcases Metric.isOpen_iff.mp isOpen_interior p hp with ⟨r, hr_pos, hball⟩
  have h1 : (p.1 - r / 2, p.2) ∈ K := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [sub_self, abs_zero]
    rw [show p.1 - r / 2 - p.1 = -(r / 2) by ring, abs_neg, abs_of_pos (half_pos hr_pos)]
    exact max_lt (half_lt_self hr_pos) hr_pos
  have h2 : (p.1 + r / 2, p.2) ∈ K := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [sub_self, abs_zero]
    rw [show p.1 + r / 2 - p.1 = r / 2 by ring, abs_of_pos (half_pos hr_pos)]
    exact max_lt (half_lt_self hr_pos) hr_pos
  have hImg_comp : IsCompact (proj x₀ '' K) := hK_comp.image (continuous_proj x₀)
  have hmin_le : tMin K x₀ ≤ proj x₀ (p.1 - r / 2, p.2) :=
    csInf_le hImg_comp.bddBelow ⟨_, h1, rfl⟩
  have hmax_ge : proj x₀ (p.1 + r / 2, p.2) ≤ tMax K x₀ :=
    le_csSup hImg_comp.bddAbove ⟨_, h2, rfl⟩
  have hlt : proj x₀ (p.1 - r / 2, p.2) < proj x₀ (p.1 + r / 2, p.2) := by
    simp only [proj]; linarith
  linarith

private lemma tMin_mem {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (x₀ : ℝ) :
    tMin K x₀ ∈ proj x₀ '' K :=
  (hK_comp.image (continuous_proj x₀)).sInf_mem (hK_ne.image _)

private lemma tMax_mem {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (x₀ : ℝ) :
    tMax K x₀ ∈ proj x₀ '' K :=
  (hK_comp.image (continuous_proj x₀)).sSup_mem (hK_ne.image _)

private lemma slice_isCompact {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K) (x₀ t : ℝ) :
    IsCompact (slice K x₀ t) := by
  have hcl : IsClosed (slice K x₀ t) :=
    hK_comp.isClosed.preimage (by fun_prop)
  have hbd : Bornology.IsBounded (slice K x₀ t) := by
    rcases hK_comp.isBounded.subset_closedBall (0 : ℝ × ℝ) with ⟨R, hR⟩
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨R, fun s hs => ?_⟩
    have hmem : (t - x₀ * s, s) ∈ Metric.closedBall (0 : ℝ × ℝ) R := hR hs
    rw [Metric.mem_closedBall, Prod.dist_eq] at hmem
    rw [Metric.mem_closedBall]
    exact le_trans (le_max_right _ _) hmem
  exact Metric.isCompact_of_isClosed_isBounded hcl hbd

private lemma slice_convex {K : Set (ℝ × ℝ)} (hK_conv : Convex ℝ K) (x₀ t : ℝ) :
    Convex ℝ (slice K x₀ t) := by
  intro s₁ hs₁ s₂ hs₂ a b ha hb hab
  change (t - x₀ * (a * s₁ + b * s₂), a * s₁ + b * s₂) ∈ K
  have heq : (t - x₀ * (a * s₁ + b * s₂), a * s₁ + b * s₂) =
      a • (t - x₀ * s₁, s₁) + b • (t - x₀ * s₂, s₂) := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      calc t - x₀ * (a * s₁ + b * s₂)
          = (a + b) * t - x₀ * (a * s₁ + b * s₂) := by rw [hab, one_mul]
        _ = a * (t - x₀ * s₁) + b * (t - x₀ * s₂) := by ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  rw [heq]
  exact hK_conv hs₁ hs₂ ha hb hab

private lemma slice_eq_empty_of_not_mem {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K) (x₀ t : ℝ)
    (ht : t ∉ Icc (tMin K x₀) (tMax K x₀)) : slice K x₀ t = ∅ := by
  ext s
  simp only [mem_empty_iff_false, iff_false]
  intro hs
  have hp : proj x₀ (t - x₀ * s, s) = t := by simp [proj]
  have hmem : t ∈ proj x₀ '' K := ⟨_, hs, hp⟩
  have hImg := hK_comp.image (continuous_proj x₀)
  exact ht ⟨csInf_le hImg.bddBelow hmem, le_csSup hImg.bddAbove hmem⟩

private lemma slice_nonempty_of_mem {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) (hK_ne : K.Nonempty) (x₀ t : ℝ)
    (ht : t ∈ Icc (tMin K x₀) (tMax K x₀)) : (slice K x₀ t).Nonempty := by
  rcases tMin_mem hK_comp hK_ne x₀ with ⟨p₁, hp₁, h1⟩
  rcases tMax_mem hK_comp hK_ne x₀ with ⟨p₂, hp₂, h2⟩
  by_cases h12 : tMin K x₀ = tMax K x₀
  · have ht1 : t = proj x₀ p₁ := by linarith [ht.1, ht.2]
    refine ⟨p₁.2, ?_⟩
    change (t - x₀ * p₁.2, p₁.2) ∈ K
    have : (t - x₀ * p₁.2, p₁.2) = p₁ := by
      ext
      · simp only [proj] at ht1; linarith
      · rfl
    rwa [this]
  · have hlt : tMin K x₀ < tMax K x₀ := lt_of_le_of_ne (ht.1.trans ht.2) h12
    let lam : ℝ := (t - tMin K x₀) / (tMax K x₀ - tMin K x₀)
    have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr hlt).le
    have hlam1 : lam ≤ 1 := by
      rw [div_le_one (sub_pos.mpr hlt)]; linarith [ht.2]
    let q := (1 - lam) • p₁ + lam • p₂
    have hqK : q ∈ K := hK_conv hp₁ hp₂ (by linarith) hlam0 (by ring)
    have hqproj : proj x₀ q = t := by
      have hd : tMax K x₀ - tMin K x₀ ≠ 0 := (sub_pos.mpr hlt).ne'
      simp only [q, proj, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have : (1 - lam) * p₁.1 + lam * p₂.1 + x₀ * ((1 - lam) * p₁.2 + lam * p₂.2) =
          (1 - lam) * proj x₀ p₁ + lam * proj x₀ p₂ := by simp only [proj]; ring
      rw [this, h1, h2]
      dsimp only [lam]
      field_simp [hd]
      ring
    refine ⟨q.2, ?_⟩
    change (t - x₀ * q.2, q.2) ∈ K
    have : (t - x₀ * q.2, q.2) = q := by
      ext
      · simp only [proj] at hqproj; linarith
      · rfl
    rwa [this]

private lemma slice_eq_Icc {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {x₀ t : ℝ} (hne : (slice K x₀ t).Nonempty) :
    slice K x₀ t = Icc (sInf (slice K x₀ t)) (sSup (slice K x₀ t)) := by
  have hsc := slice_isCompact hK_comp x₀ t
  have hcv := slice_convex hK_conv x₀ t
  ext s
  constructor
  · intro hs
    exact ⟨csInf_le hsc.bddBelow hs, le_csSup hsc.bddAbove hs⟩
  · intro hs
    exact hcv.ordConnected.out (hsc.sInf_mem hne) (hsc.sSup_mem hne) hs

private lemma sliceLen_eq_sub {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {x₀ t : ℝ} (hne : (slice K x₀ t).Nonempty) :
    sliceLen K x₀ t = sSup (slice K x₀ t) - sInf (slice K x₀ t) := by
  unfold sliceLen
  have hsc := slice_isCompact hK_comp x₀ t
  have hle : sInf (slice K x₀ t) ≤ sSup (slice K x₀ t) := by
    rcases hne with ⟨s, hs⟩
    exact (csInf_le hsc.bddBelow hs).trans (le_csSup hsc.bddAbove hs)
  conv_lhs => rw [slice_eq_Icc hK_comp hK_conv hne, Real.volume_Icc]
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr hle)

private lemma sliceLen_eq_zero_of_not_mem {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K)
    (x₀ t : ℝ) (ht : t ∉ Icc (tMin K x₀) (tMax K x₀)) :
    sliceLen K x₀ t = 0 := by
  unfold sliceLen
  rw [slice_eq_empty_of_not_mem hK_comp x₀ t ht, measure_empty, ENNReal.toReal_zero]

private lemma slice_interior_mem {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) (hK_ne : K.Nonempty) (x₀ t s : ℝ)
    (ht : t ∈ Ioo (tMin K x₀) (tMax K x₀))
    (hs : s ∈ Ioo (sInf (slice K x₀ t)) (sSup (slice K x₀ t))) :
    (t - x₀ * s, s) ∈ interior K := by
  have hne : (slice K x₀ t).Nonempty :=
    slice_nonempty_of_mem hK_comp hK_conv hK_ne x₀ t ⟨ht.1.le, ht.2.le⟩
  have hsc := slice_isCompact hK_comp x₀ t
  set a := sInf (slice K x₀ t)
  set b := sSup (slice K x₀ t)
  have ha : (t - x₀ * a, a) ∈ K := hsc.sInf_mem hne
  have hb : (t - x₀ * b, b) ∈ K := hsc.sSup_mem hne
  rcases tMin_mem hK_comp hK_ne x₀ with ⟨p₁, hp₁, h1⟩
  rcases tMax_mem hK_comp hK_ne x₀ with ⟨p₂, hp₂, h2⟩
  -- Build an open neighborhood U around (t - x₀ * s, s) contained in K
  set dt₁ := t - tMin K x₀
  set dt₂ := tMax K x₀ - t
  have hdt₁ : 0 < dt₁ := sub_pos.mpr ht.1
  have hdt₂ : 0 < dt₂ := sub_pos.mpr ht.2
  set ds := min (s - a) (b - s)
  have hds : 0 < ds := lt_min (sub_pos.mpr hs.1) (sub_pos.mpr hs.2)
  set M := |p₁.2| + |p₂.2| + |s| + 1
  have hM : 0 < M := by positivity
  set δ := min (dt₁ / 2) (min (dt₂ / 2) (min (ds / 4) (min (dt₁ * ds / (8 * M)) (dt₂ * ds / (8 * M)))))
  have hδ : 0 < δ := lt_min (half_pos hdt₁) (lt_min (half_pos hdt₂) (lt_min (by linarith)
    (lt_min (by positivity) (by positivity))))
  let U : Set (ℝ × ℝ) := {q | |proj x₀ q - t| < δ ∧ |q.2 - s| < δ}
  have hU_open : IsOpen U :=
    (isOpen_lt ((continuous_proj x₀).sub continuous_const).abs continuous_const).inter
      (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const)
  have hmemU : (t - x₀ * s, s) ∈ U := by
    refine ⟨?_, ?_⟩
    · simp only [proj]; rw [show t - x₀ * s + x₀ * s - t = 0 by ring, abs_zero]; exact hδ
    · simp only [sub_self, abs_zero]; exact hδ
  refine mem_interior.mpr ⟨U, ?_, hU_open, hmemU⟩
  intro q ⟨hqt, hqs⟩
  set t' := proj x₀ q
  have hq_eq : q = (t' - x₀ * q.2, q.2) := by
    ext
    · simp only [t', proj]; ring
    · rfl
  rcases le_total t t' with htt' | ht't
  · -- Use p₂ with proj x₀ p₂ = tMax > t
    set lam := (t' - t) / dt₂
    have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr htt') hdt₂.le
    have hlam_lt : lam < 1 / 2 := by
      have ht' : t' - t < δ := by rwa [abs_of_nonneg (sub_nonneg.mpr htt')] at hqt
      have hδ2 : δ ≤ dt₂ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      rw [div_lt_div_iff₀ hdt₂ (by norm_num : (0 : ℝ) < 2)]
      linarith
    have h1lam : 1 / 2 < 1 - lam := by linarith
    set s'' := (q.2 - lam * p₂.2) / (1 - lam)
    have hlam_mul : lam * (|p₂.2| + |s|) < ds / 4 := by
      have ht' : t' - t < δ := by rwa [abs_of_nonneg (sub_nonneg.mpr htt')] at hqt
      have hδm : δ ≤ dt₂ * ds / (8 * M) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have h1 : lam < ds / (8 * M) := by
        rw [div_lt_div_iff₀ hdt₂ (by positivity : 0 < 8 * M)]
        have : (t' - t) * (8 * M) < δ * (8 * M) := mul_lt_mul_of_pos_right ht' (by positivity)
        have h2 : δ * (8 * M) ≤ dt₂ * ds := by
          have := mul_le_mul_of_nonneg_right hδm (show 0 ≤ 8 * M by positivity)
          rwa [div_mul_cancel₀ _ (show (8 * M : ℝ) ≠ 0 by positivity)] at this
        linarith
      calc lam * (|p₂.2| + |s|) ≤ lam * M := by
            apply mul_le_mul_of_nonneg_left _ hlam0
            have : 0 ≤ |p₁.2| := abs_nonneg _
            dsimp only [M]; linarith
        _ < (ds / (8 * M)) * M := mul_lt_mul_of_pos_right h1 hM
        _ = ds / 8 := by field_simp [hM.ne']
        _ < ds / 4 := by linarith
    have hs''_diff : |s'' - s| < ds := by
      have hsub : s'' - s = ((q.2 - s) + lam * (s - p₂.2)) / (1 - lam) := by
        dsimp only [s'']; field_simp [show 1 - lam ≠ 0 by linarith]; ring
      rw [hsub, abs_div, abs_of_pos (show 0 < 1 - lam by linarith)]
      have hnum : |(q.2 - s) + lam * (s - p₂.2)| < ds / 2 := by
        have htri := abs_add_le (q.2 - s) (lam * (s - p₂.2))
        have hδs : δ ≤ ds / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        have h2 : |lam * (s - p₂.2)| ≤ lam * (|p₂.2| + |s|) := by
          rw [abs_mul, abs_of_nonneg hlam0]
          have := abs_sub s p₂.2
          have : |s - p₂.2| ≤ |p₂.2| + |s| := by linarith
          exact mul_le_mul_of_nonneg_left this hlam0
        linarith
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    have hs''_mem : s'' ∈ Icc a b := by
      rw [abs_lt] at hs''_diff
      have hdsa : ds ≤ s - a := min_le_left _ _
      have hdsb : ds ≤ b - s := min_le_right _ _
      exact ⟨by linarith, by linarith⟩
    have hq'' : (t - x₀ * s'', s'') ∈ K := by
      rw [← slice_eq_Icc hK_comp hK_conv hne] at hs''_mem
      exact hs''_mem
    have hcomb : q = (1 - lam) • (t - x₀ * s'', s'') + lam • p₂ := by
      have h1ne : 1 - lam ≠ 0 := by linarith
      have hd2ne : dt₂ ≠ 0 := hdt₂.ne'
      have hq2_eq : (1 - lam) * s'' + lam * p₂.2 = q.2 := by
        dsimp only [s'']; field_simp [h1ne]; ring
      have ht'_eq : (1 - lam) * t + lam * tMax K x₀ = t' := by
        have hd2ne' : tMax K x₀ - t ≠ 0 := hdt₂.ne'
        dsimp only [lam, dt₂]; field_simp [hd2ne']; ring
      rw [hq_eq]
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        have hp2_1 : p₂.1 = tMax K x₀ - x₀ * p₂.2 := by simp only [proj] at h2; linarith
        rw [hp2_1, ← ht'_eq, ← hq2_eq]
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        exact hq2_eq.symm
    rw [hcomb]
    exact hK_conv hq'' hp₂ (by linarith) hlam0 (by ring)
  · -- Symmetric case t' ≤ t, using p₁ with proj x₀ p₁ = tMin < t
    set lam := (t - t') / dt₁
    have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr ht't) hdt₁.le
    have hlam_lt : lam < 1 / 2 := by
      have ht' : t - t' < δ := by
        rw [show proj x₀ q - t = -(t - t') by ring, abs_neg,
          abs_of_nonneg (sub_nonneg.mpr ht't)] at hqt
        exact hqt
      have hδ1 : δ ≤ dt₁ / 2 := min_le_left _ _
      rw [div_lt_div_iff₀ hdt₁ (by norm_num : (0 : ℝ) < 2)]
      linarith
    set s'' := (q.2 - lam * p₁.2) / (1 - lam)
    have hlam_mul : lam * (|p₁.2| + |s|) < ds / 4 := by
      have ht' : t - t' < δ := by
        rw [show proj x₀ q - t = -(t - t') by ring, abs_neg,
          abs_of_nonneg (sub_nonneg.mpr ht't)] at hqt
        exact hqt
      have hδm : δ ≤ dt₁ * ds / (8 * M) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have h1 : lam < ds / (8 * M) := by
        rw [div_lt_div_iff₀ hdt₁ (by positivity : 0 < 8 * M)]
        have : (t - t') * (8 * M) < δ * (8 * M) := mul_lt_mul_of_pos_right ht' (by positivity)
        have h2 : δ * (8 * M) ≤ dt₁ * ds := by
          have := mul_le_mul_of_nonneg_right hδm (show 0 ≤ 8 * M by positivity)
          rwa [div_mul_cancel₀ _ (show (8 * M : ℝ) ≠ 0 by positivity)] at this
        linarith
      calc lam * (|p₁.2| + |s|) ≤ lam * M := by
            apply mul_le_mul_of_nonneg_left _ hlam0
            have : 0 ≤ |p₂.2| := abs_nonneg _
            dsimp only [M]; linarith
        _ < (ds / (8 * M)) * M := mul_lt_mul_of_pos_right h1 hM
        _ = ds / 8 := by field_simp [hM.ne']
        _ < ds / 4 := by linarith
    have hs''_diff : |s'' - s| < ds := by
      have hsub : s'' - s = ((q.2 - s) + lam * (s - p₁.2)) / (1 - lam) := by
        dsimp only [s'']; field_simp [show 1 - lam ≠ 0 by linarith]; ring
      rw [hsub, abs_div, abs_of_pos (show 0 < 1 - lam by linarith)]
      have hnum : |(q.2 - s) + lam * (s - p₁.2)| < ds / 2 := by
        have htri := abs_add_le (q.2 - s) (lam * (s - p₁.2))
        have hδs : δ ≤ ds / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        have h2 : |lam * (s - p₁.2)| ≤ lam * (|p₁.2| + |s|) := by
          rw [abs_mul, abs_of_nonneg hlam0]
          have := abs_sub s p₁.2
          have : |s - p₁.2| ≤ |p₁.2| + |s| := by linarith
          exact mul_le_mul_of_nonneg_left this hlam0
        linarith
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    have hs''_mem : s'' ∈ Icc a b := by
      rw [abs_lt] at hs''_diff
      have hdsa : ds ≤ s - a := min_le_left _ _
      have hdsb : ds ≤ b - s := min_le_right _ _
      exact ⟨by linarith, by linarith⟩
    have hq'' : (t - x₀ * s'', s'') ∈ K := by
      rw [← slice_eq_Icc hK_comp hK_conv hne] at hs''_mem
      exact hs''_mem
    have hcomb : q = (1 - lam) • (t - x₀ * s'', s'') + lam • p₁ := by
      have h1ne : 1 - lam ≠ 0 := by linarith
      have hd1ne : dt₁ ≠ 0 := hdt₁.ne'
      have hq2_eq : (1 - lam) * s'' + lam * p₁.2 = q.2 := by
        dsimp only [s'']; field_simp [h1ne]; ring
      have ht'_eq : (1 - lam) * t + lam * tMin K x₀ = t' := by
        have hd1ne' : t - tMin K x₀ ≠ 0 := hdt₁.ne'
        dsimp only [lam, dt₁]; field_simp [hd1ne']; ring
      rw [hq_eq]
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        have hp1_1 : p₁.1 = tMin K x₀ - x₀ * p₁.2 := by simp only [proj] at h1; linarith
        rw [hp1_1, ← ht'_eq, ← hq2_eq]
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        exact hq2_eq.symm
    rw [hcomb]
    exact hK_conv hq'' hp₁ (by linarith) hlam0 (by ring)

private lemma continuousOn_sSup_slice {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty) (x₀ : ℝ) :
    ContinuousOn (fun t => sSup (slice K x₀ t)) (Icc (tMin K x₀) (tMax K x₀)) := by
  have hK_ne := nonempty_of_int hK_int
  have hlt := tMin_lt_tMax hK_comp hK_int x₀
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  -- Upper bound: by compactness of {p ∈ K | p.2 ≥ b₀ + ε / 2}
  set b₀ := sSup (slice K x₀ t₀)
  have hne₀ := slice_nonempty_of_mem hK_comp hK_conv hK_ne x₀ t₀ ht₀
  have hb₀_mem : b₀ ∈ slice K x₀ t₀ := (slice_isCompact hK_comp x₀ t₀).sSup_mem hne₀
  let F : Set (ℝ × ℝ) := K ∩ {p | b₀ + ε / 2 ≤ p.2}
  have hF_comp : IsCompact F :=
    hK_comp.inter_right (isClosed_le continuous_const continuous_snd)
  have hF_img_closed : IsClosed (proj x₀ '' F) :=
    (hF_comp.image (continuous_proj x₀)).isClosed
  have ht₀_not : t₀ ∉ proj x₀ '' F := by
    rintro ⟨p, ⟨hpK, hp2⟩, hp_eq⟩
    have hps : p.2 ∈ slice K x₀ t₀ := by
      change (t₀ - x₀ * p.2, p.2) ∈ K
      have : (t₀ - x₀ * p.2, p.2) = p := by
        ext
        · simp only [proj] at hp_eq; linarith
        · rfl
      rwa [this]
    have hle : p.2 ≤ b₀ := le_csSup (slice_isCompact hK_comp x₀ t₀).bddAbove hps
    change b₀ + ε / 2 ≤ p.2 at hp2
    linarith
  rcases Metric.isOpen_iff.mp hF_img_closed.isOpen_compl t₀ ht₀_not with ⟨δ₁, hδ₁, hball₁⟩
  -- Lower bound: convexity toward tMin (if t < t₀) and tMax (if t > t₀)
  rcases tMin_mem hK_comp hK_ne x₀ with ⟨p₁, hp₁, hp₁_eq⟩
  rcases tMax_mem hK_comp hK_ne x₀ with ⟨p₂, hp₂, hp₂_eq⟩
  -- Pick δ₂ small enough for both sides
  have hlb_pos : ∃ δ₂ > 0, ∀ t ∈ Icc (tMin K x₀) (tMax K x₀),
      |t - t₀| < δ₂ → b₀ - ε < sSup (slice K x₀ t) := by
    -- On right (t > t₀): only relevant if t₀ < tMax
    -- On left (t < t₀): only relevant if tMin < t₀
    have hR : ∃ δR > 0, ∀ t ∈ Icc (tMin K x₀) (tMax K x₀),
        t₀ ≤ t → t - t₀ < δR → b₀ - ε < sSup (slice K x₀ t) := by
      by_cases htop : t₀ = tMax K x₀
      · refine ⟨1, zero_lt_one, fun t ht hge _ => ?_⟩
        have : t = t₀ := le_antisymm (ht.2.trans_eq htop.symm) hge
        subst this; linarith
      · have hltR : t₀ < tMax K x₀ := lt_of_le_of_ne ht₀.2 htop
        set dR := tMax K x₀ - t₀
        set C := |p₂.2 - b₀| + 1
        refine ⟨dR * (ε / 2) / C, by positivity, fun t ht hge hdiff => ?_⟩
        set lam := (t - t₀) / dR
        have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hge) (sub_pos.mpr hltR).le
        have hlam1 : lam ≤ 1 := by rw [div_le_one (sub_pos.mpr hltR)]; linarith [ht.2]
        set q := (1 - lam) • (t₀ - x₀ * b₀, b₀) + lam • p₂
        have hqK : q ∈ K := hK_conv hb₀_mem hp₂ (by linarith) hlam0 (by ring)
        have hqp : proj x₀ q = t := by
          have hd : dR ≠ 0 := (sub_pos.mpr hltR).ne'
          simp only [q, proj, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          have : (1 - lam) * (t₀ - x₀ * b₀) + lam * p₂.1 + x₀ * ((1 - lam) * b₀ + lam * p₂.2) =
              (1 - lam) * t₀ + lam * proj x₀ p₂ := by simp only [proj]; ring
          rw [this, hp₂_eq]
          dsimp only [lam, dR]; field_simp [hd]; ring
        have hqs : q.2 ∈ slice K x₀ t := by
          change (t - x₀ * q.2, q.2) ∈ K
          have : (t - x₀ * q.2, q.2) = q := by
            ext
            · simp only [proj] at hqp; linarith
            · rfl
          rwa [this]
        have hle := le_csSup (slice_isCompact hK_comp x₀ t).bddAbove hqs
        have hq2 : q.2 = b₀ + lam * (p₂.2 - b₀) := by
          simp only [q, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
        have hlam_small : lam * |p₂.2 - b₀| < ε / 2 := by
          have h1 : lam < (ε / 2) / C := by
            rw [div_lt_div_iff₀ (sub_pos.mpr hltR) (by positivity : 0 < C)]
            have hmul := mul_lt_mul_of_pos_right hdiff (show 0 < C by positivity)
            rw [div_mul_cancel₀ _ (show C ≠ 0 by positivity)] at hmul
            dsimp only [dR] at hmul
            linarith
          calc lam * |p₂.2 - b₀| ≤ lam * C := mul_le_mul_of_nonneg_left (by dsimp only [C]; linarith) hlam0
            _ < ((ε / 2) / C) * C := mul_lt_mul_of_pos_right h1 (by positivity)
            _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
        have hneg : -(lam * |p₂.2 - b₀|) ≤ lam * (p₂.2 - b₀) := by
          have := neg_abs_le (p₂.2 - b₀)
          nlinarith
        linarith
    have hL : ∃ δL > 0, ∀ t ∈ Icc (tMin K x₀) (tMax K x₀),
        t ≤ t₀ → t₀ - t < δL → b₀ - ε < sSup (slice K x₀ t) := by
      by_cases hbot : t₀ = tMin K x₀
      · refine ⟨1, zero_lt_one, fun t ht hle _ => ?_⟩
        have : t = t₀ := le_antisymm hle (hbot.symm ▸ ht.1)
        subst this; linarith
      · have hltL : tMin K x₀ < t₀ := lt_of_le_of_ne ht₀.1 (Ne.symm hbot)
        set dL := t₀ - tMin K x₀
        set C := |p₁.2 - b₀| + 1
        refine ⟨dL * (ε / 2) / C, by positivity, fun t ht hle hdiff => ?_⟩
        set lam := (t₀ - t) / dL
        have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hle) (sub_pos.mpr hltL).le
        have hlam1 : lam ≤ 1 := by rw [div_le_one (sub_pos.mpr hltL)]; linarith [ht.1]
        set q := (1 - lam) • (t₀ - x₀ * b₀, b₀) + lam • p₁
        have hqK : q ∈ K := hK_conv hb₀_mem hp₁ (by linarith) hlam0 (by ring)
        have hqp : proj x₀ q = t := by
          have hd : dL ≠ 0 := (sub_pos.mpr hltL).ne'
          simp only [q, proj, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          have : (1 - lam) * (t₀ - x₀ * b₀) + lam * p₁.1 + x₀ * ((1 - lam) * b₀ + lam * p₁.2) =
              (1 - lam) * t₀ + lam * proj x₀ p₁ := by simp only [proj]; ring
          rw [this, hp₁_eq]
          dsimp only [lam, dL]; field_simp [hd]; ring
        have hqs : q.2 ∈ slice K x₀ t := by
          change (t - x₀ * q.2, q.2) ∈ K
          have : (t - x₀ * q.2, q.2) = q := by
            ext
            · simp only [proj] at hqp; linarith
            · rfl
          rwa [this]
        have hle' := le_csSup (slice_isCompact hK_comp x₀ t).bddAbove hqs
        have hq2 : q.2 = b₀ + lam * (p₁.2 - b₀) := by
          simp only [q, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
        have hlam_small : lam * |p₁.2 - b₀| < ε / 2 := by
          have h1 : lam < (ε / 2) / C := by
            rw [div_lt_div_iff₀ (sub_pos.mpr hltL) (by positivity : 0 < C)]
            have hmul := mul_lt_mul_of_pos_right hdiff (show 0 < C by positivity)
            rw [div_mul_cancel₀ _ (show C ≠ 0 by positivity)] at hmul
            dsimp only [dL] at hmul
            linarith
          calc lam * |p₁.2 - b₀| ≤ lam * C := mul_le_mul_of_nonneg_left (by dsimp only [C]; linarith) hlam0
            _ < ((ε / 2) / C) * C := mul_lt_mul_of_pos_right h1 (by positivity)
            _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
        have hneg : -(lam * |p₁.2 - b₀|) ≤ lam * (p₁.2 - b₀) := by
          have := neg_abs_le (p₁.2 - b₀)
          nlinarith
        linarith
    rcases hR with ⟨δR, hδR, hR'⟩
    rcases hL with ⟨δL, hδL, hL'⟩
    refine ⟨min δR δL, lt_min hδR hδL, fun t ht hdiff => ?_⟩
    rw [abs_lt] at hdiff
    rcases le_total t₀ t with hge | hle
    · exact hR' t ht hge (lt_of_lt_of_le (by linarith) (min_le_left _ _))
    · exact hL' t ht hle (lt_of_lt_of_le (by linarith) (min_le_right _ _))
  rcases hlb_pos with ⟨δ₂, hδ₂, hlb⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have h1 : |t - t₀| < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have h2 : |t - t₀| < δ₂ := lt_of_lt_of_le hdist (min_le_right _ _)
  have hlo : b₀ - ε < sSup (slice K x₀ t) := hlb t ht h2
  have hhi : sSup (slice K x₀ t) ≤ b₀ + ε / 2 := by
    have hne := slice_nonempty_of_mem hK_comp hK_conv hK_ne x₀ t ht
    refine csSup_le hne fun s hs => ?_
    by_contra hgt
    push_neg at hgt
    have hmemF : (t - x₀ * s, s) ∈ F := ⟨hs, hgt.le⟩
    have hproj : proj x₀ (t - x₀ * s, s) = t := by simp [proj]
    have ht_in : t ∈ proj x₀ '' F := ⟨_, hmemF, hproj⟩
    have ht_ball : t ∈ Metric.ball t₀ δ₁ := by rwa [Metric.mem_ball, Real.dist_eq]
    exact hball₁ ht_ball ht_in
  rw [abs_lt]
  constructor <;> linarith

private lemma continuousOn_sInf_slice {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty) (x₀ : ℝ) :
    ContinuousOn (fun t => sInf (slice K x₀ t)) (Icc (tMin K x₀) (tMax K x₀)) := by
  -- Negate the second coordinate: sInf(slice K x₀ t) = -sSup(slice K' (-x₀) t) where K' = {(a, -b) | (a, b) ∈ K}
  let φ : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (p.1, -p.2)
      invFun := fun p => (p.1, -p.2)
      left_inv := fun p => by ext <;> simp
      right_inv := fun p => by ext <;> simp
      map_add' := fun p q => by ext <;> [simp; (simp; ring)]
      map_smul' := fun r p => by ext <;> simp }
  let K' : Set (ℝ × ℝ) := φ '' K
  have hφ_cont : Continuous φ := by
    change Continuous fun p : ℝ × ℝ => (p.1, -p.2)
    fun_prop
  have hK'_comp : IsCompact K' := hK_comp.image hφ_cont
  have hK'_conv : Convex ℝ K' := hK_conv.linear_image φ.toLinearMap
  have hK'_int : (interior K').Nonempty := by
    let hhe : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
      { toFun := φ
        invFun := φ
        left_inv := φ.left_inv
        right_inv := φ.right_inv
        continuous_toFun := hφ_cont
        continuous_invFun := hφ_cont }
    have h : φ '' interior K = interior (φ '' K) := hhe.image_interior K
    rw [← h]
    exact hK_int.image φ
  have hproj_eq : proj (-x₀) '' K' = proj x₀ '' K := by
    ext t
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨p, hp, ?_⟩
      simp [proj, φ]
    · rintro ⟨p, hp, rfl⟩
      refine ⟨φ p, ⟨p, hp, rfl⟩, ?_⟩
      simp [proj, φ]
  have htMin : tMin K' (-x₀) = tMin K x₀ := by simp [tMin, hproj_eq]
  have htMax : tMax K' (-x₀) = tMax K x₀ := by simp [tMax, hproj_eq]
  have hslice_eq : ∀ t, slice K' (-x₀) t = Neg.neg '' slice K x₀ t := by
    intro t
    ext s
    constructor
    · intro hs
      refine ⟨-s, ?_, neg_neg s⟩
      change (t - x₀ * (-s), -s) ∈ K
      rcases hs with ⟨p, hpK, hp_eq⟩
      have : p = (t - x₀ * (-s), -s) := by
        have h1 := congrArg Prod.fst hp_eq
        have h2 := congrArg Prod.snd hp_eq
        simp only [φ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk] at h1 h2
        ext
        · linarith
        · linarith
      rwa [← this]
    · rintro ⟨s', hs', rfl⟩
      refine ⟨(t - x₀ * s', s'), hs', ?_⟩
      ext
      · simp [φ]
      · simp [φ]
  have hcont := (continuousOn_sSup_slice hK'_comp hK'_conv hK'_int (-x₀)).neg
  rw [htMin, htMax] at hcont
  refine hcont.congr fun t ht => ?_
  dsimp only [Pi.neg_apply]
  rw [hslice_eq t]
  have h1 : sSup (Neg.neg '' slice K x₀ t) = -sInf (slice K x₀ t) := by
    have heq : Neg.neg '' slice K x₀ t = -(slice K x₀ t) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; simpa using hx
      · intro hy; exact ⟨-y, hy, neg_neg y⟩
    rw [heq]
    exact Real.sSup_neg (slice K x₀ t)
  simp [h1]

private lemma continuousOn_sliceLen {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty) (x₀ : ℝ) :
    ContinuousOn (sliceLen K x₀) (Icc (tMin K x₀) (tMax K x₀)) := by
  have hcont := (continuousOn_sSup_slice hK_comp hK_conv hK_int x₀).sub
    (continuousOn_sInf_slice hK_comp hK_conv hK_int x₀)
  refine hcont.congr fun t ht => ?_
  exact sliceLen_eq_sub hK_comp hK_conv
    (slice_nonempty_of_mem hK_comp hK_conv (nonempty_of_int hK_int) x₀ t ht)

private noncomputable def rLimVal (K : Set (ℝ × ℝ)) (x₀ t : ℝ) : ℝ :=
  if tMin K x₀ ≤ t ∧ t < tMax K x₀ then sliceLen K x₀ t else 0

private noncomputable def lLimVal (K : Set (ℝ × ℝ)) (x₀ t : ℝ) : ℝ :=
  if tMin K x₀ < t ∧ t ≤ tMax K x₀ then sliceLen K x₀ t else 0

private lemma tendsto_sliceLen_right {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty) (x₀ t₀ : ℝ) :
    Tendsto (sliceLen K x₀) (𝓝[>] t₀) (𝓝 (rLimVal K x₀ t₀)) := by
  unfold rLimVal
  split_ifs with h
  · have hcont := continuousOn_sliceLen hK_comp hK_conv hK_int x₀ t₀ ⟨h.1, h.2.le⟩
    have hle : 𝓝[>] t₀ ≤ 𝓝[Icc (tMin K x₀) (tMax K x₀)] t₀ := by
      rw [nhdsWithin_le_iff]
      have hmem : Ioo t₀ (tMax K x₀) ∈ 𝓝[>] t₀ := Ioo_mem_nhdsGT h.2
      filter_upwards [hmem] with t ht
      exact ⟨h.1.trans ht.1.le, ht.2.le⟩
    exact hcont.mono_left hle
  · refine tendsto_const_nhds.congr' ?_
    rcases lt_or_ge t₀ (tMin K x₀) with hlt | hge
    · filter_upwards [Ioo_mem_nhdsGT hlt] with t ht
      exact (sliceLen_eq_zero_of_not_mem hK_comp x₀ t (fun hm => by linarith [hm.1, ht.2])).symm
    · have hge_max : tMax K x₀ ≤ t₀ := by
        by_contra hlt'; push_neg at hlt'; exact h ⟨hge, hlt'⟩
      filter_upwards [self_mem_nhdsWithin] with t (ht : t₀ < t)
      exact (sliceLen_eq_zero_of_not_mem hK_comp x₀ t (fun hm => by linarith [hm.2, ht])).symm

private lemma tendsto_sliceLen_left {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty) (x₀ t₀ : ℝ) :
    Tendsto (sliceLen K x₀) (𝓝[<] t₀) (𝓝 (lLimVal K x₀ t₀)) := by
  unfold lLimVal
  split_ifs with h
  · have hcont := continuousOn_sliceLen hK_comp hK_conv hK_int x₀ t₀ ⟨h.1.le, h.2⟩
    have hle : 𝓝[<] t₀ ≤ 𝓝[Icc (tMin K x₀) (tMax K x₀)] t₀ := by
      rw [nhdsWithin_le_iff]
      have hmem : Ioo (tMin K x₀) t₀ ∈ 𝓝[<] t₀ := Ioo_mem_nhdsLT h.1
      filter_upwards [hmem] with t ht
      exact ⟨ht.1.le, ht.2.le.trans h.2⟩
    exact hcont.mono_left hle
  · refine tendsto_const_nhds.congr' ?_
    rcases lt_or_ge (tMax K x₀) t₀ with hgt | hle
    · filter_upwards [Ioo_mem_nhdsLT hgt] with t ht
      exact (sliceLen_eq_zero_of_not_mem hK_comp x₀ t (fun hm => by linarith [hm.2, ht.1])).symm
    · have hle_min : t₀ ≤ tMin K x₀ := by
        by_contra hgt'; push_neg at hgt'; exact h ⟨hgt', hle⟩
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < t₀)
      exact (sliceLen_eq_zero_of_not_mem hK_comp x₀ t (fun hm => by linarith [hm.1, ht])).symm

private lemma sum_jump_eq {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K)
    (hK_int : (interior K).Nonempty) (x₀ : ℝ) (T : Finset ℝ)
    (hmin : tMin K x₀ ∈ T) (hmax : tMax K x₀ ∈ T) :
    ∑ t ∈ T, (rLimVal K x₀ t - lLimVal K x₀ t) =
      sliceLen K x₀ (tMin K x₀) - sliceLen K x₀ (tMax K x₀) := by
  have hlt := tMin_lt_tMax hK_comp hK_int x₀
  have hpt : ∀ t, rLimVal K x₀ t - lLimVal K x₀ t =
      (if t = tMin K x₀ then sliceLen K x₀ (tMin K x₀) else 0) -
      (if t = tMax K x₀ then sliceLen K x₀ (tMax K x₀) else 0) := by
    intro t
    unfold rLimVal lLimVal
    by_cases h1 : t = tMin K x₀
    · subst h1
      rw [if_pos ⟨le_rfl, hlt⟩, if_neg (fun hm => lt_irrefl _ hm.1), if_pos rfl, if_neg hlt.ne]
    · by_cases h2 : t = tMax K x₀
      · subst h2
        rw [if_neg (fun hm => lt_irrefl _ hm.2), if_pos ⟨hlt, le_rfl⟩, if_neg hlt.ne', if_pos rfl]
      · rw [if_neg h1, if_neg h2, sub_zero]
        by_cases hm : tMin K x₀ < t ∧ t < tMax K x₀
        · rw [if_pos ⟨hm.1.le, hm.2⟩, if_pos ⟨hm.1, hm.2.le⟩, sub_self]
        · have hnot1 : ¬ (tMin K x₀ ≤ t ∧ t < tMax K x₀) := fun ha =>
            hm ⟨lt_of_le_of_ne ha.1 (Ne.symm h1), ha.2⟩
          have hnot2 : ¬ (tMin K x₀ < t ∧ t ≤ tMax K x₀) := fun ha =>
            hm ⟨ha.1, lt_of_le_of_ne ha.2 h2⟩
          rw [if_neg hnot1, if_neg hnot2, sub_self]
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos hmin, if_pos hmax]

private lemma sliceLen_symm_eq {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_int : (interior K).Nonempty) (hK_symm : IsCentrallySymmetric K) (x₀ : ℝ) :
    sliceLen K x₀ (tMin K x₀) = sliceLen K x₀ (tMax K x₀) := by
  rcases hK_symm with ⟨c, hc⟩
  set t_c := proj x₀ c
  have hproj_symm : ∀ t, t ∈ proj x₀ '' K ↔ 2 * t_c - t ∈ proj x₀ '' K := by
    intro t
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(2 : ℝ) • c - p, hc p hp, ?_⟩
      simp [proj, t_c]; ring
    · rintro ⟨p, hp, hp_eq⟩
      refine ⟨(2 : ℝ) • c - p, hc p hp, ?_⟩
      simp only [proj, t_c, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hp_eq ⊢
      linarith
  have hK_ne := nonempty_of_int hK_int
  have hImg := hK_comp.image (continuous_proj x₀)
  have ht_sum : tMin K x₀ + tMax K x₀ = 2 * t_c := by
    have h1 : 2 * t_c - tMax K x₀ ∈ proj x₀ '' K :=
      (hproj_symm (tMax K x₀)).mp (tMax_mem hK_comp hK_ne x₀)
    have h2 : 2 * t_c - tMin K x₀ ∈ proj x₀ '' K :=
      (hproj_symm (tMin K x₀)).mp (tMin_mem hK_comp hK_ne x₀)
    have hle1 : tMin K x₀ ≤ 2 * t_c - tMax K x₀ := csInf_le hImg.bddBelow h1
    have hle2 : 2 * t_c - tMin K x₀ ≤ tMax K x₀ := le_csSup hImg.bddAbove h2
    linarith
  have hslice_ref : slice K x₀ (tMin K x₀) =
      (fun s => 2 * c.2 - s) '' slice K x₀ (tMax K x₀) := by
    ext s
    constructor
    · intro hs
      refine ⟨2 * c.2 - s, ?_, by ring⟩
      change (tMax K x₀ - x₀ * (2 * c.2 - s), 2 * c.2 - s) ∈ K
      have hmem := hc (tMin K x₀ - x₀ * s, s) hs
      have heq : (2 : ℝ) • c - (tMin K x₀ - x₀ * s, s) =
          (tMax K x₀ - x₀ * (2 * c.2 - s), 2 * c.2 - s) := by
        ext
        · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
          simp only [t_c, proj] at ht_sum; linarith
        · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
      rwa [← heq]
    · rintro ⟨s', hs', rfl⟩
      change (tMin K x₀ - x₀ * (2 * c.2 - s'), 2 * c.2 - s') ∈ K
      have hmem := hc (tMax K x₀ - x₀ * s', s') hs'
      have heq : (2 : ℝ) • c - (tMax K x₀ - x₀ * s', s') =
          (tMin K x₀ - x₀ * (2 * c.2 - s'), 2 * c.2 - s') := by
        ext
        · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
          simp only [t_c, proj] at ht_sum; linarith
        · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
      rwa [← heq]
  have hlt := tMin_lt_tMax hK_comp hK_int x₀
  have hneMax := slice_nonempty_of_mem hK_comp hK_conv hK_ne x₀ (tMax K x₀) ⟨hlt.le, le_rfl⟩
  set a := sInf (slice K x₀ (tMax K x₀))
  set b := sSup (slice K x₀ (tMax K x₀))
  have hmax_Icc : slice K x₀ (tMax K x₀) = Icc a b := slice_eq_Icc hK_comp hK_conv hneMax
  have hmin_Icc : slice K x₀ (tMin K x₀) = Icc (2 * c.2 - b) (2 * c.2 - a) := by
    rw [hslice_ref, hmax_Icc]
    ext y
    constructor
    · rintro ⟨s, ⟨hsa, hsb⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · intro ⟨hlo, hhi⟩
      exact ⟨2 * c.2 - y, ⟨by linarith, by linarith⟩, by ring⟩
  unfold sliceLen
  rw [hmin_Icc, hmax_Icc, Real.volume_Icc, Real.volume_Icc]
  congr 2
  ring

private lemma sliceLen_P_eq {P : Set (ℝ × ℝ)} {n : ℕ} {Q : Fin n → Set (ℝ × ℝ)}
    (hP_poly : IsConvexPolygon P) (hQ_zono : ∀ i, IsZonogon (Q i))
    (hQ_union : (⋃ i, Q i) = P)
    (hQ_disj : Pairwise fun i j => Disjoint (interior (Q i)) (interior (Q j))) (x₀ : ℝ) :
    sliceLen P x₀ (tMin P x₀) = sliceLen P x₀ (tMax P x₀) := by
  have hP_comp := isCompact_convexPolygon hP_poly
  have hP_conv := convex_convexPolygon hP_poly
  have hP_int := hP_poly.choose_spec.2
  have hQ_comp : ∀ i, IsCompact (Q i) := fun i => isCompact_convexPolygon (hQ_zono i).1
  have hQ_conv : ∀ i, Convex ℝ (Q i) := fun i => convex_convexPolygon (hQ_zono i).1
  have hQ_int : ∀ i, (interior (Q i)).Nonempty := fun i => (hQ_zono i).1.choose_spec.2
  let Tbad : Finset ℝ :=
    {tMin P x₀, tMax P x₀} ∪ Finset.univ.biUnion (fun i => {tMin (Q i) x₀, tMax (Q i) x₀})
  have hadd : ∀ t, t ∉ Tbad → sliceLen P x₀ t = ∑ i : Fin n, sliceLen (Q i) x₀ t := by
    intro t ht
    have hU : slice P x₀ t = ⋃ i : Fin n, slice (Q i) x₀ t := by
      ext s; simp only [slice, mem_setOf_eq, mem_iUnion, ← hQ_union]
    have hmeas : ∀ i : Fin n, MeasurableSet (slice (Q i) x₀ t) := fun i =>
      (slice_isCompact (hQ_comp i) x₀ t).measurableSet
    have haed : Pairwise fun i j : Fin n => AEDisjoint volume (slice (Q i) x₀ t) (slice (Q j) x₀ t) := by
      intro i j hij
      change volume (slice (Q i) x₀ t ∩ slice (Q j) x₀ t) = 0
      by_cases hnei : (slice (Q i) x₀ t).Nonempty
      · by_cases hnej : (slice (Q j) x₀ t).Nonempty
        · have hti_mem : t ∈ Icc (tMin (Q i) x₀) (tMax (Q i) x₀) := by
            by_contra hnot
            rw [slice_eq_empty_of_not_mem (hQ_comp i) x₀ t hnot] at hnei
            exact hnei.ne_empty rfl
          have htj_mem : t ∈ Icc (tMin (Q j) x₀) (tMax (Q j) x₀) := by
            by_contra hnot
            rw [slice_eq_empty_of_not_mem (hQ_comp j) x₀ t hnot] at hnej
            exact hnej.ne_empty rfl
          have hti_ne1 : t ≠ tMin (Q i) x₀ := fun heq => ht (by
            simp only [Tbad, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton]
            exact Or.inr ⟨i, Or.inl heq⟩)
          have hti_ne2 : t ≠ tMax (Q i) x₀ := fun heq => ht (by
            simp only [Tbad, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton]
            exact Or.inr ⟨i, Or.inr heq⟩)
          have htj_ne1 : t ≠ tMin (Q j) x₀ := fun heq => ht (by
            simp only [Tbad, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton]
            exact Or.inr ⟨j, Or.inl heq⟩)
          have htj_ne2 : t ≠ tMax (Q j) x₀ := fun heq => ht (by
            simp only [Tbad, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton]
            exact Or.inr ⟨j, Or.inr heq⟩)
          have hti_oo : t ∈ Ioo (tMin (Q i) x₀) (tMax (Q i) x₀) :=
            ⟨lt_of_le_of_ne hti_mem.1 hti_ne1.symm, lt_of_le_of_ne hti_mem.2 hti_ne2⟩
          have htj_oo : t ∈ Ioo (tMin (Q j) x₀) (tMax (Q j) x₀) :=
            ⟨lt_of_le_of_ne htj_mem.1 htj_ne1.symm, lt_of_le_of_ne htj_mem.2 htj_ne2⟩
          set ai := sInf (slice (Q i) x₀ t)
          set bi := sSup (slice (Q i) x₀ t)
          set aj := sInf (slice (Q j) x₀ t)
          set bj := sSup (slice (Q j) x₀ t)
          have hsub : slice (Q i) x₀ t ∩ slice (Q j) x₀ t ⊆ ({ai, bi, aj, bj} : Set ℝ) := by
            intro s ⟨hsi, hsj⟩
            rw [slice_eq_Icc (hQ_comp i) (hQ_conv i) hnei] at hsi
            rw [slice_eq_Icc (hQ_comp j) (hQ_conv j) hnej] at hsj
            by_contra hnot
            simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
            have hsi_oo : s ∈ Ioo ai bi :=
              ⟨lt_of_le_of_ne hsi.1 (Ne.symm hnot.1), lt_of_le_of_ne hsi.2 hnot.2.1⟩
            have hsj_oo : s ∈ Ioo aj bj :=
              ⟨lt_of_le_of_ne hsj.1 (Ne.symm hnot.2.2.1), lt_of_le_of_ne hsj.2 hnot.2.2.2⟩
            have hi_int := slice_interior_mem (hQ_comp i) (hQ_conv i) (nonempty_of_int (hQ_int i))
              x₀ t s hti_oo hsi_oo
            have hj_int := slice_interior_mem (hQ_comp j) (hQ_conv j) (nonempty_of_int (hQ_int j))
              x₀ t s htj_oo hsj_oo
            exact Set.disjoint_left.mp (hQ_disj hij) hi_int hj_int
          have hfin : ({ai, bi, aj, bj} : Set ℝ).Countable :=
            (Set.toFinite _).countable
          exact measure_mono_null hsub (hfin.measure_zero volume)
        · rw [Set.not_nonempty_iff_eq_empty.mp hnej, inter_empty, measure_empty]
      · rw [Set.not_nonempty_iff_eq_empty.mp hnei, empty_inter, measure_empty]
    unfold sliceLen
    rw [hU]
    have hvol_sum : volume (⋃ i ∈ (Finset.univ : Finset (Fin n)), slice (Q i) x₀ t) =
        ∑ i ∈ Finset.univ, volume (slice (Q i) x₀ t) := by
      refine measure_biUnion_finset₀ (fun i _ j _ hij => haed hij) (fun i _ => (hmeas i).nullMeasurableSet)
    have hvol_eq : (⋃ i : Fin n, slice (Q i) x₀ t) =
        ⋃ i ∈ (Finset.univ : Finset (Fin n)), slice (Q i) x₀ t := by simp
    rw [hvol_eq, hvol_sum, ENNReal.toReal_sum]
    intro i _
    exact (slice_isCompact (hQ_comp i) x₀ t).measure_lt_top.ne
  -- Match right and left limits at every t₀ ∈ Tbad
  have hr_eq : ∀ t₀, rLimVal P x₀ t₀ = ∑ i : Fin n, rLimVal (Q i) x₀ t₀ := by
    intro t₀
    have hT_ev : ∀ᶠ t in 𝓝[>] t₀, t ∉ Tbad := by
      have hopen : IsOpen ((Tbad : Set ℝ) \ {t₀})ᶜ :=
        ((Tbad.finite_toSet.subset Set.diff_subset).isClosed).isOpen_compl
      have hmem : ((Tbad : Set ℝ) \ {t₀})ᶜ ∈ 𝓝 t₀ := hopen.mem_nhds (by simp)
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht hgt
      intro hmemT
      exact ht ⟨hmemT, hgt.ne'⟩
    have h1 := tendsto_sliceLen_right hP_comp hP_conv hP_int x₀ t₀
    have h2 : Tendsto (fun t => ∑ i : Fin n, sliceLen (Q i) x₀ t) (𝓝[>] t₀)
        (𝓝 (∑ i : Fin n, rLimVal (Q i) x₀ t₀)) :=
      tendsto_finsetSum _ fun i _ => tendsto_sliceLen_right (hQ_comp i) (hQ_conv i) (hQ_int i) x₀ t₀
    have h2' : Tendsto (sliceLen P x₀) (𝓝[>] t₀) (𝓝 (∑ i : Fin n, rLimVal (Q i) x₀ t₀)) :=
      h2.congr' (hT_ev.mono fun t ht => (hadd t ht).symm)
    exact tendsto_nhds_unique h1 h2'
  have hl_eq : ∀ t₀, lLimVal P x₀ t₀ = ∑ i : Fin n, lLimVal (Q i) x₀ t₀ := by
    intro t₀
    have hT_ev : ∀ᶠ t in 𝓝[<] t₀, t ∉ Tbad := by
      have hopen : IsOpen ((Tbad : Set ℝ) \ {t₀})ᶜ :=
        ((Tbad.finite_toSet.subset Set.diff_subset).isClosed).isOpen_compl
      have hmem : ((Tbad : Set ℝ) \ {t₀})ᶜ ∈ 𝓝 t₀ := hopen.mem_nhds (by simp)
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht hlt
      intro hmemT
      exact ht ⟨hmemT, hlt.ne⟩
    have h1 := tendsto_sliceLen_left hP_comp hP_conv hP_int x₀ t₀
    have h2 : Tendsto (fun t => ∑ i : Fin n, sliceLen (Q i) x₀ t) (𝓝[<] t₀)
        (𝓝 (∑ i : Fin n, lLimVal (Q i) x₀ t₀)) :=
      tendsto_finsetSum _ fun i _ => tendsto_sliceLen_left (hQ_comp i) (hQ_conv i) (hQ_int i) x₀ t₀
    have h2' : Tendsto (sliceLen P x₀) (𝓝[<] t₀) (𝓝 (∑ i : Fin n, lLimVal (Q i) x₀ t₀)) :=
      h2.congr' (hT_ev.mono fun t ht => (hadd t ht).symm)
    exact tendsto_nhds_unique h1 h2'
  have hsumP := sum_jump_eq hP_comp hP_int x₀ Tbad (by simp [Tbad]) (by simp [Tbad])
  have hsumQ : ∀ i : Fin n,
      ∑ t ∈ Tbad, (rLimVal (Q i) x₀ t - lLimVal (Q i) x₀ t) = 0 := fun i => by
    rw [sum_jump_eq (hQ_comp i) (hQ_int i) x₀ Tbad
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp⟩))
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp⟩))]
    rw [sliceLen_symm_eq (hQ_comp i) (hQ_conv i) (hQ_int i) (hQ_zono i).2 x₀, sub_self]
  have hzero : sliceLen P x₀ (tMin P x₀) - sliceLen P x₀ (tMax P x₀) = 0 := by
    rw [← hsumP]
    simp_rw [hr_eq, hl_eq, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    simp_rw [hsumQ, Finset.sum_const_zero]
  linarith

-- Support function of convexHull S
private noncomputable def supp (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) (u : ℝ × ℝ) : ℝ :=
  S.sup' hS (dot u)

private lemma supp_eq_sSup {S : Finset (ℝ × ℝ)} (hS : S.Nonempty) (u : ℝ × ℝ) :
    supp S hS u = sSup (dot u '' convexHull ℝ (S : Set (ℝ × ℝ))) := by
  have hcomp : IsCompact (convexHull ℝ (S : Set (ℝ × ℝ))) := S.finite_toSet.isCompact_convexHull ℝ
  have hcont : Continuous (dot u) := by unfold dot; fun_prop
  have hne : (convexHull ℝ (S : Set (ℝ × ℝ))).Nonempty :=
    hS.to_set.mono (subset_convexHull ℝ _)
  apply le_antisymm
  · rcases Finset.exists_mem_eq_sup' hS (dot u) with ⟨s, hs, hseq⟩
    rw [supp, hseq]
    exact le_csSup (hcomp.image hcont).bddAbove ⟨s, subset_convexHull ℝ _ hs, rfl⟩
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    have hsub : convexHull ℝ (S : Set (ℝ × ℝ)) ⊆ {q | dot u q ≤ supp S hS u} := by
      refine convexHull_min ?_ ?_
      · intro s hs
        exact Finset.le_sup' (dot u) hs
      · intro q₁ hq₁ q₂ hq₂ a b ha hb hab
        change dot u (a • q₁ + b • q₂) ≤ supp S hS u
        have hlin : dot u (a • q₁ + b • q₂) = a * dot u q₁ + b * dot u q₂ := by
          simp only [dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [hlin]
        change dot u q₁ ≤ supp S hS u at hq₁
        change dot u q₂ ≤ supp S hS u at hq₂
        calc a * dot u q₁ + b * dot u q₂
            ≤ a * supp S hS u + b * supp S hS u :=
              add_le_add (mul_le_mul_of_nonneg_left hq₁ ha) (mul_le_mul_of_nonneg_left hq₂ hb)
          _ = supp S hS u := by rw [← add_mul, hab, one_mul]
    exact hsub hp

private lemma supp_neg_eq_neg_tMin {S : Finset (ℝ × ℝ)} (hS : S.Nonempty) (x₀ : ℝ) :
    supp S hS (-1, -x₀) = -tMin (convexHull ℝ (S : Set (ℝ × ℝ))) x₀ := by
  rw [supp_eq_sSup hS (-1, -x₀)]
  unfold tMin
  have heq : dot (-1, -x₀) '' convexHull ℝ (S : Set (ℝ × ℝ)) =
      -(proj x₀ '' convexHull ℝ (S : Set (ℝ × ℝ))) := by
    ext r
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, by simp only [dot, proj]; ring⟩
    · rintro ⟨p, hp, hpeq⟩
      refine ⟨p, hp, ?_⟩
      simp only [dot, proj] at hpeq ⊢
      linarith
  rw [heq, Real.sSup_neg]

private lemma supp_pos_eq_tMax {S : Finset (ℝ × ℝ)} (hS : S.Nonempty) (x₀ : ℝ) :
    supp S hS (1, x₀) = tMax (convexHull ℝ (S : Set (ℝ × ℝ))) x₀ := by
  rw [supp_eq_sSup hS (1, x₀)]
  unfold tMax
  congr 1
  ext r
  simp [dot, proj]

private lemma face_eq_convexHull_filter {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    (u : ℝ × ℝ) {p : ℝ × ℝ} (hp : p ∈ convexHull ℝ (S : Set (ℝ × ℝ)))
    (hmax : dot u p = supp S hS u) :
    p ∈ convexHull ℝ ((S.filter fun s => dot u s = supp S hS u) : Set (ℝ × ℝ)) := by
  rw [convexHull_eq] at hp
  rcases hp with ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩
  let M := supp S hS u
  have hle : ∀ i ∈ t, dot u (z i) ≤ M := fun i hi => Finset.le_sup' (dot u) (hz i hi)
  have hsum_eq : ∑ i ∈ t, w i * dot u (z i) = M := by
    have : dot u (t.centerMass w z) = ∑ i ∈ t, w i * dot u (z i) := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
      have hlin : ∀ (t' : Finset ι),
          dot u (∑ i ∈ t', w i • z i) = ∑ i ∈ t', w i * dot u (z i) := by
        intro t'
        induction t' using Finset.cons_induction with
        | empty => simp [dot]
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          have hadd : dot u (w a • z a + ∑ i ∈ s, w i • z i) =
              w a * dot u (z a) + dot u (∑ i ∈ s, w i • z i) := by
            simp only [dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            ring
          rw [hadd, ih]
      exact hlin t
    rw [← this, hmax]
  have hzero : ∀ i ∈ t, w i ≠ 0 → dot u (z i) = M := by
    intro i hi hwi
    by_contra hne
    have hlt : dot u (z i) < M := lt_of_le_of_ne (hle i hi) hne
    have hpos : 0 < w i := lt_of_le_of_ne (hw0 i hi) (Ne.symm hwi)
    have hstrict : ∑ j ∈ t, w j * dot u (z j) < ∑ j ∈ t, w j * M := by
      refine Finset.sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left (hle j hj) (hw0 j hj)) ?_
      exact ⟨i, hi, mul_lt_mul_of_pos_left hlt hpos⟩
    rw [← Finset.sum_mul, hw1, one_mul] at hstrict
    linarith
  let t' := t.filter (fun i => w i ≠ 0)
  have hw1' : ∑ i ∈ t', w i = 1 := by
    rw [← hw1, Finset.sum_filter_of_ne]
    intro i _ hne; exact hne
  have hcm : t.centerMass w z = t'.centerMass w z := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, Finset.centerMass_eq_of_sum_1 _ _ hw1']
    symm
    refine Finset.sum_filter_of_ne fun i _ hne => ?_
    intro h0; exact hne (by simp [h0])
  rw [hcm, convexHull_eq]
  refine ⟨ι, t', w, z, fun i hi => hw0 i (Finset.mem_of_mem_filter i hi), hw1', ?_, rfl⟩
  intro i hi
  have hit : i ∈ t := Finset.mem_of_mem_filter i hi
  have hne : w i ≠ 0 := (Finset.mem_filter.mp hi).2
  simp only [Finset.coe_filter, mem_setOf_eq]
  exact ⟨hz i hit, hzero i hit hne⟩

private lemma slice_tMax_bounds {S : Finset (ℝ × ℝ)} (hS : S.Nonempty) (x₀ : ℝ) :
    let P := convexHull ℝ (S : Set (ℝ × ℝ))
    let Smax := S.filter fun s => proj x₀ s = tMax P x₀
    ∃ hSm : Smax.Nonempty,
      sSup (slice P x₀ (tMax P x₀)) = Smax.sup' hSm Prod.snd ∧
      sInf (slice P x₀ (tMax P x₀)) = Smax.inf' hSm Prod.snd := by
  intro P Smax
  have hSmax_eq : Smax = S.filter fun s => dot (1, x₀) s = supp S hS (1, x₀) := by
    ext s
    dsimp only [Smax]
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [dot, proj, supp_pos_eq_tMax hS x₀, P]
    constructor <;> rintro ⟨hs, h⟩ <;> exact ⟨hs, by linarith⟩
  have hSm : Smax.Nonempty := by
    rcases Finset.exists_mem_eq_sup' hS (dot (1, x₀)) with ⟨s, hs, hseq⟩
    rw [hSmax_eq]
    exact ⟨s, Finset.mem_filter.mpr ⟨hs, hseq.symm⟩⟩
  refine ⟨hSm, ?_, ?_⟩
  · apply le_antisymm
    · have hne : (slice P x₀ (tMax P x₀)).Nonempty := by
        rcases hSm with ⟨s, hs⟩
        have hs' := Finset.mem_filter.mp hs
        refine ⟨s.2, ?_⟩
        change (tMax P x₀ - x₀ * s.2, s.2) ∈ P
        have : (tMax P x₀ - x₀ * s.2, s.2) = s := by
          ext
          · simp only [proj] at hs'; linarith [hs'.2]
          · rfl
        rw [this]; exact subset_convexHull ℝ _ hs'.1
      refine csSup_le hne fun y hy => ?_
      have hmax : dot (1, x₀) (tMax P x₀ - x₀ * y, y) = supp S hS (1, x₀) := by
        rw [supp_pos_eq_tMax hS x₀]; dsimp only [P, dot]; ring
      have hface := face_eq_convexHull_filter hS (1, x₀) hy hmax
      rw [← hSmax_eq] at hface
      have hsub : convexHull ℝ (Smax : Set (ℝ × ℝ)) ⊆ {q | q.2 ≤ Smax.sup' hSm Prod.snd} := by
        refine convexHull_min (fun s hs => Finset.le_sup' Prod.snd hs) ?_
        intro q₁ hq₁ q₂ hq₂ a b ha hb hab
        change a * q₁.2 + b * q₂.2 ≤ Smax.sup' hSm Prod.snd
        change q₁.2 ≤ Smax.sup' hSm Prod.snd at hq₁
        change q₂.2 ≤ Smax.sup' hSm Prod.snd at hq₂
        calc a * q₁.2 + b * q₂.2
            ≤ a * Smax.sup' hSm Prod.snd + b * Smax.sup' hSm Prod.snd :=
              add_le_add (mul_le_mul_of_nonneg_left hq₁ ha) (mul_le_mul_of_nonneg_left hq₂ hb)
          _ = Smax.sup' hSm Prod.snd := by rw [← add_mul, hab, one_mul]
      exact hsub hface
    · rcases Finset.exists_mem_eq_sup' hSm Prod.snd with ⟨s, hs, hseq⟩
      rw [hseq]
      have hs' := Finset.mem_filter.mp hs
      have hmem : s.2 ∈ slice P x₀ (tMax P x₀) := by
        change (tMax P x₀ - x₀ * s.2, s.2) ∈ P
        have : (tMax P x₀ - x₀ * s.2, s.2) = s := by
          ext
          · simp only [proj] at hs'; linarith [hs'.2]
          · rfl
        rw [this]; exact subset_convexHull ℝ _ hs'.1
      exact le_csSup (slice_isCompact (S.finite_toSet.isCompact_convexHull ℝ) x₀ _).bddAbove hmem
  · apply le_antisymm
    · rcases Finset.exists_mem_eq_inf' hSm Prod.snd with ⟨s, hs, hseq⟩
      rw [hseq]
      have hs' := Finset.mem_filter.mp hs
      have hmem : s.2 ∈ slice P x₀ (tMax P x₀) := by
        change (tMax P x₀ - x₀ * s.2, s.2) ∈ P
        have : (tMax P x₀ - x₀ * s.2, s.2) = s := by
          ext
          · simp only [proj] at hs'; linarith [hs'.2]
          · rfl
        rw [this]; exact subset_convexHull ℝ _ hs'.1
      exact csInf_le (slice_isCompact (S.finite_toSet.isCompact_convexHull ℝ) x₀ _).bddBelow hmem
    · have hne : (slice P x₀ (tMax P x₀)).Nonempty := by
        rcases hSm with ⟨s, hs⟩
        have hs' := Finset.mem_filter.mp hs
        refine ⟨s.2, ?_⟩
        change (tMax P x₀ - x₀ * s.2, s.2) ∈ P
        have : (tMax P x₀ - x₀ * s.2, s.2) = s := by
          ext
          · simp only [proj] at hs'; linarith [hs'.2]
          · rfl
        rw [this]; exact subset_convexHull ℝ _ hs'.1
      refine le_csInf hne fun y hy => ?_
      have hmax : dot (1, x₀) (tMax P x₀ - x₀ * y, y) = supp S hS (1, x₀) := by
        rw [supp_pos_eq_tMax hS x₀]; dsimp only [P, dot]; ring
      have hface := face_eq_convexHull_filter hS (1, x₀) hy hmax
      rw [← hSmax_eq] at hface
      have hsub : convexHull ℝ (Smax : Set (ℝ × ℝ)) ⊆ {q | Smax.inf' hSm Prod.snd ≤ q.2} := by
        refine convexHull_min (fun s hs => Finset.inf'_le Prod.snd hs) ?_
        intro q₁ hq₁ q₂ hq₂ a b ha hb hab
        change Smax.inf' hSm Prod.snd ≤ a * q₁.2 + b * q₂.2
        change Smax.inf' hSm Prod.snd ≤ q₁.2 at hq₁
        change Smax.inf' hSm Prod.snd ≤ q₂.2 at hq₂
        calc Smax.inf' hSm Prod.snd
            = a * Smax.inf' hSm Prod.snd + b * Smax.inf' hSm Prod.snd := by rw [← add_mul, hab, one_mul]
          _ ≤ a * q₁.2 + b * q₂.2 :=
              add_le_add (mul_le_mul_of_nonneg_left hq₁ ha) (mul_le_mul_of_nonneg_left hq₂ hb)
      exact hsub hface

private lemma slice_tMin_bounds {S : Finset (ℝ × ℝ)} (hS : S.Nonempty) (x₀ : ℝ) :
    let P := convexHull ℝ (S : Set (ℝ × ℝ))
    let Smin := S.filter fun s => proj x₀ s = tMin P x₀
    ∃ hSm : Smin.Nonempty,
      sSup (slice P x₀ (tMin P x₀)) = Smin.sup' hSm Prod.snd ∧
      sInf (slice P x₀ (tMin P x₀)) = Smin.inf' hSm Prod.snd := by
  intro P Smin
  have hSmin_eq : Smin = S.filter fun s => dot (-1, -x₀) s = supp S hS (-1, -x₀) := by
    ext s
    dsimp only [Smin]
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [dot, proj, supp_neg_eq_neg_tMin hS x₀, P]
    constructor <;> rintro ⟨hs, h⟩ <;> exact ⟨hs, by linarith⟩
  have hSm : Smin.Nonempty := by
    rcases Finset.exists_mem_eq_sup' hS (dot (-1, -x₀)) with ⟨s, hs, hseq⟩
    rw [hSmin_eq]
    exact ⟨s, Finset.mem_filter.mpr ⟨hs, hseq.symm⟩⟩
  refine ⟨hSm, ?_, ?_⟩
  · apply le_antisymm
    · have hne : (slice P x₀ (tMin P x₀)).Nonempty := by
        rcases hSm with ⟨s, hs⟩
        have hs' := Finset.mem_filter.mp hs
        refine ⟨s.2, ?_⟩
        change (tMin P x₀ - x₀ * s.2, s.2) ∈ P
        have : (tMin P x₀ - x₀ * s.2, s.2) = s := by
          ext
          · simp only [proj] at hs'; linarith [hs'.2]
          · rfl
        rw [this]; exact subset_convexHull ℝ _ hs'.1
      refine csSup_le hne fun y hy => ?_
      have hmax : dot (-1, -x₀) (tMin P x₀ - x₀ * y, y) = supp S hS (-1, -x₀) := by
        rw [supp_neg_eq_neg_tMin hS x₀]; dsimp only [P, dot]; ring
      have hface := face_eq_convexHull_filter hS (-1, -x₀) hy hmax
      rw [← hSmin_eq] at hface
      have hsub : convexHull ℝ (Smin : Set (ℝ × ℝ)) ⊆ {q | q.2 ≤ Smin.sup' hSm Prod.snd} := by
        refine convexHull_min (fun s hs => Finset.le_sup' Prod.snd hs) ?_
        intro q₁ hq₁ q₂ hq₂ a b ha hb hab
        change a * q₁.2 + b * q₂.2 ≤ Smin.sup' hSm Prod.snd
        change q₁.2 ≤ Smin.sup' hSm Prod.snd at hq₁
        change q₂.2 ≤ Smin.sup' hSm Prod.snd at hq₂
        calc a * q₁.2 + b * q₂.2
            ≤ a * Smin.sup' hSm Prod.snd + b * Smin.sup' hSm Prod.snd :=
              add_le_add (mul_le_mul_of_nonneg_left hq₁ ha) (mul_le_mul_of_nonneg_left hq₂ hb)
          _ = Smin.sup' hSm Prod.snd := by rw [← add_mul, hab, one_mul]
      exact hsub hface
    · rcases Finset.exists_mem_eq_sup' hSm Prod.snd with ⟨s, hs, hseq⟩
      rw [hseq]
      have hs' := Finset.mem_filter.mp hs
      have hmem : s.2 ∈ slice P x₀ (tMin P x₀) := by
        change (tMin P x₀ - x₀ * s.2, s.2) ∈ P
        have : (tMin P x₀ - x₀ * s.2, s.2) = s := by
          ext
          · simp only [proj] at hs'; linarith [hs'.2]
          · rfl
        rw [this]; exact subset_convexHull ℝ _ hs'.1
      exact le_csSup (slice_isCompact (S.finite_toSet.isCompact_convexHull ℝ) x₀ _).bddAbove hmem
  · apply le_antisymm
    · rcases Finset.exists_mem_eq_inf' hSm Prod.snd with ⟨s, hs, hseq⟩
      rw [hseq]
      have hs' := Finset.mem_filter.mp hs
      have hmem : s.2 ∈ slice P x₀ (tMin P x₀) := by
        change (tMin P x₀ - x₀ * s.2, s.2) ∈ P
        have : (tMin P x₀ - x₀ * s.2, s.2) = s := by
          ext
          · simp only [proj] at hs'; linarith [hs'.2]
          · rfl
        rw [this]; exact subset_convexHull ℝ _ hs'.1
      exact csInf_le (slice_isCompact (S.finite_toSet.isCompact_convexHull ℝ) x₀ _).bddBelow hmem
    · have hne : (slice P x₀ (tMin P x₀)).Nonempty := by
        rcases hSm with ⟨s, hs⟩
        have hs' := Finset.mem_filter.mp hs
        refine ⟨s.2, ?_⟩
        change (tMin P x₀ - x₀ * s.2, s.2) ∈ P
        have : (tMin P x₀ - x₀ * s.2, s.2) = s := by
          ext
          · simp only [proj] at hs'; linarith [hs'.2]
          · rfl
        rw [this]; exact subset_convexHull ℝ _ hs'.1
      refine le_csInf hne fun y hy => ?_
      have hmax : dot (-1, -x₀) (tMin P x₀ - x₀ * y, y) = supp S hS (-1, -x₀) := by
        rw [supp_neg_eq_neg_tMin hS x₀]; dsimp only [P, dot]; ring
      have hface := face_eq_convexHull_filter hS (-1, -x₀) hy hmax
      rw [← hSmin_eq] at hface
      have hsub : convexHull ℝ (Smin : Set (ℝ × ℝ)) ⊆ {q | Smin.inf' hSm Prod.snd ≤ q.2} := by
        refine convexHull_min (fun s hs => Finset.inf'_le Prod.snd hs) ?_
        intro q₁ hq₁ q₂ hq₂ a b ha hb hab
        change Smin.inf' hSm Prod.snd ≤ a * q₁.2 + b * q₂.2
        change Smin.inf' hSm Prod.snd ≤ q₁.2 at hq₁
        change Smin.inf' hSm Prod.snd ≤ q₂.2 at hq₂
        calc Smin.inf' hSm Prod.snd
            = a * Smin.inf' hSm Prod.snd + b * Smin.inf' hSm Prod.snd := by rw [← add_mul, hab, one_mul]
          _ ≤ a * q₁.2 + b * q₂.2 :=
              add_le_add (mul_le_mul_of_nonneg_left hq₁ ha) (mul_le_mul_of_nonneg_left hq₂ hb)
      exact hsub hface

private lemma exists_delta_of_finset (Srest : Finset (ℝ × ℝ)) (x₀ M lo hi : ℝ)
    (hgap : ∀ p ∈ Srest, 0 < M - (p.1 + x₀ * p.2)) :
    ∃ δ > 0, ∀ p ∈ Srest, ∀ x, |x - x₀| ≤ δ →
      p.1 + x * p.2 ≤ M + (x - x₀) * lo ∧ p.1 + x * p.2 ≤ M + (x - x₀) * hi := by
  by_cases hR : Srest.Nonempty
  · set g := Srest.inf' hR (fun p => M - (p.1 + x₀ * p.2))
    have hg : 0 < g := (Finset.lt_inf'_iff hR).mpr hgap
    set B := Srest.sup' hR (fun p => |p.2| + |lo| + |hi| + 1)
    have hB : 0 < B := by
      rcases hR with ⟨p, hp⟩
      have hp_pos : (0 : ℝ) < |p.2| + |lo| + |hi| + 1 := by positivity
      exact lt_of_lt_of_le hp_pos (Finset.le_sup' (f := fun q => |q.2| + |lo| + |hi| + 1) hp)
    refine ⟨g / B, div_pos hg hB, fun p hp x hx => ?_⟩
    have hgp : g ≤ M - (p.1 + x₀ * p.2) := Finset.inf'_le (f := fun q => M - (q.1 + x₀ * q.2)) hp
    have hBp : |p.2| + |lo| + |hi| + 1 ≤ B := Finset.le_sup' (f := fun q => |q.2| + |lo| + |hi| + 1) hp
    have h1 : |x - x₀| * |p.2 - lo| ≤ g := by
      have htri : |p.2 - lo| ≤ B := by
        have := abs_sub p.2 lo; linarith [abs_nonneg hi]
      calc |x - x₀| * |p.2 - lo| ≤ (g / B) * B :=
            mul_le_mul hx htri (abs_nonneg _) (div_pos hg hB).le
        _ = g := div_mul_cancel₀ _ hB.ne'
    have h2 : |x - x₀| * |p.2 - hi| ≤ g := by
      have htri : |p.2 - hi| ≤ B := by
        have := abs_sub p.2 hi; linarith [abs_nonneg lo]
      calc |x - x₀| * |p.2 - hi| ≤ (g / B) * B :=
            mul_le_mul hx htri (abs_nonneg _) (div_pos hg hB).le
        _ = g := div_mul_cancel₀ _ hB.ne'
    have hb1 : (x - x₀) * (p.2 - lo) ≤ |x - x₀| * |p.2 - lo| := by
      rw [← abs_mul]; exact le_abs_self _
    have hb2 : (x - x₀) * (p.2 - hi) ≤ |x - x₀| * |p.2 - hi| := by
      rw [← abs_mul]; exact le_abs_self _
    constructor <;> nlinarith
  · refine ⟨1, zero_lt_one, fun p hp => (hR ⟨p, hp⟩).elim⟩

private lemma finset_sup_locally_affine (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) (x₀ : ℝ) :
    let M := S.sup' hS (fun p => p.1 + x₀ * p.2)
    let Smax := S.filter fun p => p.1 + x₀ * p.2 = M
    ∃ (hSm : Smax.Nonempty) (δ : ℝ), 0 < δ ∧
      (∀ x ∈ Icc x₀ (x₀ + δ),
        S.sup' hS (fun p => p.1 + x * p.2) = M + (x - x₀) * Smax.sup' hSm Prod.snd) ∧
      (∀ x ∈ Icc (x₀ - δ) x₀,
        S.sup' hS (fun p => p.1 + x * p.2) = M + (x - x₀) * Smax.inf' hSm Prod.snd) := by
  intro M Smax
  have hSm : Smax.Nonempty := by
    rcases Finset.exists_mem_eq_sup' hS (fun p => p.1 + x₀ * p.2) with ⟨s, hs, hseq⟩
    exact ⟨s, Finset.mem_filter.mpr ⟨hs, hseq.symm⟩⟩
  set hi := Smax.sup' hSm Prod.snd
  set lo := Smax.inf' hSm Prod.snd
  let Srest := S.filter fun p => p.1 + x₀ * p.2 ≠ M
  have hgap : ∀ p ∈ Srest, 0 < M - (p.1 + x₀ * p.2) := fun p hp => by
    have hp' := Finset.mem_filter.mp hp
    exact sub_pos.mpr (lt_of_le_of_ne (Finset.le_sup' (fun q => q.1 + x₀ * q.2) hp'.1) hp'.2)
  rcases exists_delta_of_finset Srest x₀ M lo hi hgap with ⟨δ, hδ, hrest⟩
  refine ⟨hSm, δ, hδ, ?_, ?_⟩
  · intro x hx
    apply le_antisymm
    · refine Finset.sup'_le hS _ fun p hp => ?_
      by_cases hpM : p.1 + x₀ * p.2 = M
      · have hpSm : p ∈ Smax := Finset.mem_filter.mpr ⟨hp, hpM⟩
        have hle : p.2 ≤ hi := Finset.le_sup' Prod.snd hpSm
        have : p.1 + x * p.2 = M + (x - x₀) * p.2 := by rw [← hpM]; ring
        rw [this]
        nlinarith [hx.1]
      · have hpR : p ∈ Srest := Finset.mem_filter.mpr ⟨hp, hpM⟩
        have hax : |x - x₀| ≤ δ := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
        exact (hrest p hpR x hax).2
    · rcases Finset.exists_mem_eq_sup' hSm Prod.snd with ⟨p, hp, hpeq⟩
      have hp' := Finset.mem_filter.mp hp
      have : M + (x - x₀) * hi = p.1 + x * p.2 := by
        dsimp only [hi]; rw [hpeq, ← hp'.2]; ring
      rw [this]
      exact Finset.le_sup' (fun q => q.1 + x * q.2) hp'.1
  · intro x hx
    apply le_antisymm
    · refine Finset.sup'_le hS _ fun p hp => ?_
      by_cases hpM : p.1 + x₀ * p.2 = M
      · have hpSm : p ∈ Smax := Finset.mem_filter.mpr ⟨hp, hpM⟩
        have hge : lo ≤ p.2 := Finset.inf'_le Prod.snd hpSm
        have : p.1 + x * p.2 = M + (x - x₀) * p.2 := by rw [← hpM]; ring
        rw [this]
        nlinarith [hx.2]
      · have hpR : p ∈ Srest := Finset.mem_filter.mpr ⟨hp, hpM⟩
        have hax : |x - x₀| ≤ δ := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
        exact (hrest p hpR x hax).1
    · rcases Finset.exists_mem_eq_inf' hSm Prod.snd with ⟨p, hp, hpeq⟩
      have hp' := Finset.mem_filter.mp hp
      have : M + (x - x₀) * lo = p.1 + x * p.2 := by
        dsimp only [lo]; rw [hpeq, ← hp'.2]; ring
      rw [this]
      exact Finset.le_sup' (fun q => q.1 + x * q.2) hp'.1

private lemma psi_is_affine {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    (hP_int : (interior (convexHull ℝ (S : Set (ℝ × ℝ)))).Nonempty)
    (heq_len : ∀ x₀ : ℝ,
      sliceLen (convexHull ℝ (S : Set (ℝ × ℝ))) x₀ (tMin (convexHull ℝ (S : Set (ℝ × ℝ))) x₀) =
      sliceLen (convexHull ℝ (S : Set (ℝ × ℝ))) x₀ (tMax (convexHull ℝ (S : Set (ℝ × ℝ))) x₀)) :
    ∃ a₁ a₂ : ℝ, ∀ x : ℝ, supp S hS (1, x) - supp S hS (-1, -x) = a₁ + a₂ * x := by
  let P := convexHull ℝ (S : Set (ℝ × ℝ))
  have hP_comp : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
  have hP_conv : Convex ℝ P := convex_convexHull ℝ _
  have hP_ne : P.Nonempty := nonempty_of_int hP_int
  let ψ : ℝ → ℝ := fun x => supp S hS (1, x) - supp S hS (-1, -x)
  -- Show ψ is locally affine at every x₀ : ℝ
  have hloc : ∀ x₀ : ℝ, ∃ c δ : ℝ, 0 < δ ∧
      ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), ψ x = ψ x₀ + c * (x - x₀) := by
    intro x₀
    -- Positive part: f_pos x = S.sup' hS (fun p => p.1 + x * p.2)
    have hpos := finset_sup_locally_affine S hS x₀
    rcases hpos with ⟨hSm1, δ₁, hδ₁, hposR, hposL⟩
    -- Negative part: use Sneg = S.image Neg.neg so (-p).1 + x * (-p).2 = -(p.1 + x * p.2)
    let Sneg := S.image (fun p : ℝ × ℝ => (-p.1, -p.2))
    have hSn : Sneg.Nonempty := hS.image _
    have hneg_eq : ∀ x, supp S hS (-1, -x) = Sneg.sup' hSn (fun p => p.1 + x * p.2) := by
      intro x
      unfold supp dot
      rw [Finset.sup'_image]
      congr 1; ext p; simp only [Function.comp_apply]; ring
    have hneg := finset_sup_locally_affine Sneg hSn x₀
    rcases hneg with ⟨hSm2, δ₂, hδ₂, hnegR, hnegL⟩
    -- Relate Smax and Sneg_max to slice bounds
    rcases slice_tMax_bounds hS x₀ with ⟨hSmP, hSupMax, hInfMax⟩
    rcases slice_tMin_bounds hS x₀ with ⟨hSmM, hSupMin, hInfMin⟩
    have hM1 : S.sup' hS (fun p => p.1 + x₀ * p.2) = tMax P x₀ := by
      rw [← supp_pos_eq_tMax hS x₀]; unfold supp dot; congr 1; ext p; ring
    have hM2 : Sneg.sup' hSn (fun p => p.1 + x₀ * p.2) = -tMin P x₀ := by
      rw [← hneg_eq x₀, supp_neg_eq_neg_tMin hS x₀]
    have hSmax_eq : (S.filter fun p => p.1 + x₀ * p.2 = S.sup' hS (fun q => q.1 + x₀ * q.2)) =
        (S.filter fun p => proj x₀ p = tMax P x₀) := by
      ext p; rw [Finset.mem_filter, Finset.mem_filter]; simp only [proj, hM1]
    have hsup_eq : ∀ {A B : Finset (ℝ × ℝ)} (hA : A.Nonempty) (hB : B.Nonempty),
        A = B → A.sup' hA Prod.snd = B.sup' hB Prod.snd := by
      rintro A _ hA hB rfl; rfl
    have hinf_eq : ∀ {A B : Finset (ℝ × ℝ)} (hA : A.Nonempty) (hB : B.Nonempty),
        A = B → A.inf' hA Prod.snd = B.inf' hB Prod.snd := by
      rintro A _ hA hB rfl; rfl
    have hhi1 : (S.filter fun p => p.1 + x₀ * p.2 = S.sup' hS (fun q => q.1 + x₀ * q.2)).sup' hSm1 Prod.snd =
        sSup (slice P x₀ (tMax P x₀)) := by
      rw [hSupMax]; exact hsup_eq hSm1 hSmP hSmax_eq
    have hlo1 : (S.filter fun p => p.1 + x₀ * p.2 = S.sup' hS (fun q => q.1 + x₀ * q.2)).inf' hSm1 Prod.snd =
        sInf (slice P x₀ (tMax P x₀)) := by
      rw [hInfMax]; exact hinf_eq hSm1 hSmP hSmax_eq
    have hSnegmax_eq : (Sneg.filter fun p => p.1 + x₀ * p.2 = Sneg.sup' hSn (fun q => q.1 + x₀ * q.2)) =
        (S.filter fun p => proj x₀ p = tMin P x₀).image (fun p : ℝ × ℝ => (-p.1, -p.2)) := by
      ext p
      simp only [Sneg, Finset.mem_filter, Finset.mem_image, hM2, proj]
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, heq⟩
        exact ⟨q, Finset.mem_filter.mpr ⟨hq, by linarith⟩, rfl⟩
      · rintro ⟨q, hqf, rfl⟩
        rcases Finset.mem_filter.mp hqf with ⟨hq, heq⟩
        exact ⟨⟨q, hq, rfl⟩, by linarith⟩
    have hhi2 : (Sneg.filter fun p => p.1 + x₀ * p.2 = Sneg.sup' hSn (fun q => q.1 + x₀ * q.2)).sup' hSm2 Prod.snd =
        -sInf (slice P x₀ (tMin P x₀)) := by
      have h1 : (Sneg.filter fun p => p.1 + x₀ * p.2 = Sneg.sup' hSn (fun q => q.1 + x₀ * q.2)).sup' hSm2 Prod.snd =
          ((S.filter fun p => proj x₀ p = tMin P x₀).image (fun p : ℝ × ℝ => (-p.1, -p.2))).sup'
            (hSnegmax_eq ▸ hSm2) Prod.snd :=
        hsup_eq hSm2 (hSnegmax_eq ▸ hSm2) hSnegmax_eq
      rw [h1, Finset.sup'_image, hInfMin]
      have : ∀ (T : Finset (ℝ × ℝ)) (hT : T.Nonempty),
          T.sup' hT (Prod.snd ∘ fun p : ℝ × ℝ => (-p.1, -p.2)) = -(T.inf' hT Prod.snd) := by
        intro T hT
        apply le_antisymm
        · refine Finset.sup'_le hT _ fun p hp => ?_
          simp only [Function.comp_apply, neg_le_neg_iff]
          exact Finset.inf'_le Prod.snd hp
        · rcases Finset.exists_mem_eq_inf' hT Prod.snd with ⟨p, hp, hpeq⟩
          rw [hpeq]
          exact Finset.le_sup' (Prod.snd ∘ fun q : ℝ × ℝ => (-q.1, -q.2)) hp
      exact this _ hSmM
    have hlo2 : (Sneg.filter fun p => p.1 + x₀ * p.2 = Sneg.sup' hSn (fun q => q.1 + x₀ * q.2)).inf' hSm2 Prod.snd =
        -sSup (slice P x₀ (tMin P x₀)) := by
      have h1 : (Sneg.filter fun p => p.1 + x₀ * p.2 = Sneg.sup' hSn (fun q => q.1 + x₀ * q.2)).inf' hSm2 Prod.snd =
          ((S.filter fun p => proj x₀ p = tMin P x₀).image (fun p : ℝ × ℝ => (-p.1, -p.2))).inf'
            (hSnegmax_eq ▸ hSm2) Prod.snd :=
        hinf_eq hSm2 (hSnegmax_eq ▸ hSm2) hSnegmax_eq
      rw [h1, Finset.inf'_image, hSupMin]
      have : ∀ (T : Finset (ℝ × ℝ)) (hT : T.Nonempty),
          T.inf' hT (Prod.snd ∘ fun p : ℝ × ℝ => (-p.1, -p.2)) = -(T.sup' hT Prod.snd) := by
        intro T hT
        apply le_antisymm
        · rcases Finset.exists_mem_eq_sup' hT Prod.snd with ⟨p, hp, hpeq⟩
          rw [hpeq]
          exact Finset.inf'_le (Prod.snd ∘ fun q : ℝ × ℝ => (-q.1, -q.2)) hp
        · refine Finset.le_inf' hT _ fun p hp => ?_
          simp only [Function.comp_apply, neg_le_neg_iff]
          exact Finset.le_sup' Prod.snd hp
      exact this _ hSmM
    -- Equal lengths mean right slope = left slope!
    have hneMin := slice_nonempty_of_mem hP_comp hP_conv hP_ne x₀ (tMin P x₀)
      ⟨le_rfl, (tMin_lt_tMax hP_comp hP_int x₀).le⟩
    have hneMax := slice_nonempty_of_mem hP_comp hP_conv hP_ne x₀ (tMax P x₀)
      ⟨(tMin_lt_tMax hP_comp hP_int x₀).le, le_rfl⟩
    have hlen_eq : sSup (slice P x₀ (tMin P x₀)) - sInf (slice P x₀ (tMin P x₀)) =
        sSup (slice P x₀ (tMax P x₀)) - sInf (slice P x₀ (tMax P x₀)) := by
      rw [← sliceLen_eq_sub hP_comp hP_conv hneMin, ← sliceLen_eq_sub hP_comp hP_conv hneMax]
      exact heq_len x₀
    set c := sSup (slice P x₀ (tMax P x₀)) + sInf (slice P x₀ (tMin P x₀))
    have hc_left : sInf (slice P x₀ (tMax P x₀)) + sSup (slice P x₀ (tMin P x₀)) = c := by
      dsimp only [c]; linarith
    refine ⟨c, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx => ?_⟩
    have hψ_eq : ∀ y, ψ y = S.sup' hS (fun p => p.1 + y * p.2) - Sneg.sup' hSn (fun p => p.1 + y * p.2) := by
      intro y; simp only [ψ, hneg_eq y]; unfold supp dot; congr 2; ext p; ring
    rw [hψ_eq x, hψ_eq x₀]
    rcases le_total x₀ x with hge | hle
    · have hx1 : x ∈ Icc x₀ (x₀ + δ₁) := ⟨hge, by linarith [hx.2, min_le_left δ₁ δ₂]⟩
      have hx2 : x ∈ Icc x₀ (x₀ + δ₂) := ⟨hge, by linarith [hx.2, min_le_right δ₁ δ₂]⟩
      rw [hposR x hx1, hnegR x hx2, hhi1, hhi2]
      dsimp only [c]; ring
    · have hx1 : x ∈ Icc (x₀ - δ₁) x₀ := ⟨by linarith [hx.1, min_le_left δ₁ δ₂], hle⟩
      have hx2 : x ∈ Icc (x₀ - δ₂) x₀ := ⟨by linarith [hx.1, min_le_right δ₁ δ₂], hle⟩
      rw [hposL x hx1, hnegL x hx2, hlo1, hlo2, ← hc_left]
      ring
  -- Since ψ is locally affine everywhere on ℝ, deriv ψ is locally constant hence constant!
  have hderiv : ∀ x₀ : ℝ, ∃ c δ : ℝ, 0 < δ ∧ ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), HasDerivAt ψ c x := by
    intro x₀
    rcases hloc x₀ with ⟨c, δ, hδ, haff⟩
    refine ⟨c, δ, hδ, fun x hx => ?_⟩
    have hhd : HasDerivAt (fun y => ψ x₀ + c * (y - x₀)) c x := by
      have h1 : HasDerivAt (fun y : ℝ => y - x₀) 1 x := (hasDerivAt_id x).sub_const x₀
      have h2 := h1.const_mul c
      rw [mul_one] at h2
      exact h2.const_add (ψ x₀)
    refine hhd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact haff y hy
  have hdiff : Differentiable ℝ ψ := fun x => by
    rcases hderiv x with ⟨c, δ, hδ, h⟩
    exact (h x ⟨by linarith, by linarith⟩).differentiableAt
  have hlc : IsLocallyConstant (deriv ψ) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x₀
    rcases hderiv x₀ with ⟨c, δ, hδ, h⟩
    have hc0 : deriv ψ x₀ = c := (h x₀ ⟨by linarith, by linarith⟩).deriv
    filter_upwards [isOpen_Ioo.mem_nhds (show x₀ ∈ Ioo (x₀ - δ) (x₀ + δ) from ⟨by linarith, by linarith⟩)]
      with x hx
    rw [(h x hx).deriv, hc0]
  have hconst_d : ∀ x : ℝ, HasDerivAt ψ (deriv ψ 0) x := fun x => by
    have h1 := (hdiff x).hasDerivAt
    have h2 : deriv ψ x = deriv ψ 0 := congrFun (hlc.eq_const 0) x
    rwa [h2] at h1
  have hsub_zero : ∀ x : ℝ, deriv (fun y => ψ y - deriv ψ 0 * y) x = 0 := fun x => by
    have h1 : HasDerivAt (fun y => ψ y - deriv ψ 0 * y) (deriv ψ 0 - deriv ψ 0) x := by
      have h2 : HasDerivAt (fun y : ℝ => deriv ψ 0 * y) (deriv ψ 0) x := by
        simpa using (hasDerivAt_id x).const_mul (deriv ψ 0)
      exact (hconst_d x).sub h2
    rw [sub_self] at h1
    exact h1.deriv
  have hconst_fn : ∀ x : ℝ, ψ x - deriv ψ 0 * x = ψ 0 - deriv ψ 0 * 0 := fun x =>
    is_const_of_deriv_eq_zero (hdiff.sub (differentiable_id.const_mul _)) hsub_zero x 0
  refine ⟨ψ 0, deriv ψ 0, fun x => ?_⟩
  have := hconst_fn x
  simp only [mul_zero, sub_zero] at this
  linarith

private lemma supp_continuous (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) :
    Continuous (supp S hS) := by
  unfold supp
  induction S using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · have heq : (fun u => (insert a s).sup' hS (dot u)) =
          fun u => max (dot u a) (s.sup' hs (dot u)) := by
        ext u
        exact Finset.sup'_insert hs (dot u)
      rw [heq]
      exact (by unfold dot; fun_prop : Continuous fun u => dot u a).max (ih hs)
    · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      have heq : (fun u => (insert a s).sup' hS (dot u)) = fun u => dot u a := by
        ext u
        simp [hse]
      rw [heq]
      unfold dot; fun_prop

private lemma supp_smul_pos (S : Finset (ℝ × ℝ)) (hS : S.Nonempty)
    {r : ℝ} (hr : 0 < r) (u : ℝ × ℝ) :
    supp S hS (r • u) = r * supp S hS u := by
  unfold supp
  apply le_antisymm
  · refine Finset.sup'_le hS _ fun p hp => ?_
    have : dot (r • u) p = r * dot u p := by simp [dot]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (dot u) hp) hr.le
  · rcases Finset.exists_mem_eq_sup' hS (dot u) with ⟨p, hp, hpeq⟩
    rw [hpeq]
    have : r * dot u p = dot (r • u) p := by simp [dot]; ring
    rw [this]
    exact Finset.le_sup' (dot (r • u)) hp

private lemma centrallySymmetric_of_supp_diff_linear {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    {a₁ a₂ : ℝ} (hlin : ∀ x : ℝ, supp S hS (1, x) - supp S hS (-1, -x) = a₁ + a₂ * x) :
    IsCentrallySymmetric (convexHull ℝ (S : Set (ℝ × ℝ))) := by
  have hall : ∀ u : ℝ × ℝ, supp S hS u - supp S hS (-u) = dot u (a₁, a₂) := by
    have hpos : ∀ u : ℝ × ℝ, 0 < u.1 → supp S hS u - supp S hS (-u) = dot u (a₁, a₂) := by
      intro u hu
      have hu_eq : u = u.1 • (1, u.2 / u.1) := by
        ext <;> simp [mul_div_cancel₀ _ hu.ne']
      have hnu_eq : -u = u.1 • (-1, -(u.2 / u.1)) := by
        ext
        · simp
        · simp [mul_div_cancel₀ _ hu.ne']
      have h1 : supp S hS u = u.1 * supp S hS (1, u.2 / u.1) := by
        rw [← supp_smul_pos S hS hu, ← hu_eq]
      have h2 : supp S hS (-u) = u.1 * supp S hS (-1, -(u.2 / u.1)) := by
        rw [← supp_smul_pos S hS hu, ← hnu_eq]
      rw [h1, h2, ← mul_sub, hlin (u.2 / u.1)]
      simp only [dot]
      field_simp [hu.ne']
    have hneg : ∀ u : ℝ × ℝ, u.1 < 0 → supp S hS u - supp S hS (-u) = dot u (a₁, a₂) := by
      intro u hu
      have h := hpos (-u) (by simp; linarith)
      rw [neg_neg] at h
      simp only [dot, Prod.fst_neg, Prod.snd_neg] at h ⊢
      linarith
    intro u
    rcases lt_trichotomy u.1 0 with hlt | heq | hgt
    · exact hneg u hlt
    · -- Continuity as ε → 0⁺ along (ε, u.2)
      let g : ℝ → ℝ := fun ε => supp S hS (ε, u.2) - supp S hS (-(ε, u.2)) - dot (ε, u.2) (a₁, a₂)
      have hg_cont : Continuous g := by
        have h1 : Continuous (fun ε : ℝ => supp S hS (ε, u.2)) :=
          (supp_continuous S hS).comp (continuous_id.prodMk continuous_const)
        have h2 : Continuous (fun ε : ℝ => supp S hS (-(ε, u.2))) :=
          (supp_continuous S hS).comp (continuous_neg.comp (continuous_id.prodMk continuous_const))
        have h3 : Continuous (fun ε : ℝ => dot (ε, u.2) (a₁, a₂)) := by unfold dot; fun_prop
        exact (h1.sub h2).sub h3
      have hgt0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
        hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hzero : Tendsto g (𝓝[>] 0) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have := hpos (ε, u.2) hε
        dsimp only [g]; linarith
      have hg0 : g 0 = 0 := tendsto_nhds_unique hgt0 hzero
      have hu_eq : u = (0, u.2) := by ext <;> simp [heq]
      rw [hu_eq]
      dsimp only [g] at hg0
      linarith
    · exact hpos u hgt
  refine ⟨(a₁ / 2, a₂ / 2), fun x hx => ?_⟩
  set P := convexHull ℝ (S : Set (ℝ × ℝ))
  by_contra hnot
  have hP_comp : IsCompact (convexHull ℝ (S : Set (ℝ × ℝ))) := S.finite_toSet.isCompact_convexHull ℝ
  have hP_closed : IsClosed P := hP_comp.isClosed
  have hP_conv : Convex ℝ P := convex_convexHull ℝ _
  rcases geometric_hahn_banach_closed_point hP_conv hP_closed hnot with ⟨f, r, hfP, hfq⟩
  let u : ℝ × ℝ := (f (1, 0), f (0, 1))
  have hf_eq : ∀ p : ℝ × ℝ, f p = dot u p := fun p => by
    have hp : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [hp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [u, dot]; ring
  have hsupp_lt : supp S hS u < r := by
    rcases Finset.exists_mem_eq_sup' hS (dot u) with ⟨s, hs, hseq⟩
    rw [supp, hseq, ← hf_eq s]
    exact hfP s (subset_convexHull ℝ _ hs)
  have hx_neg : dot (-u) x ≤ supp S hS (-u) := by
    rw [supp_eq_sSup hS (-u)]
    have hcont : Continuous (dot (-u)) := by unfold dot; fun_prop
    exact le_csSup (hP_comp.image hcont).bddAbove ⟨x, hx, rfl⟩
  have hfq_val : f ((2 : ℝ) • (a₁ / 2, a₂ / 2) - x) = dot u (a₁, a₂) + dot (-u) x := by
    rw [hf_eq]
    simp only [dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, Prod.fst_neg,
      Prod.snd_neg, smul_eq_mul]
    ring
  have hall_u := hall u
  linarith

end DisproofMo381781

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381781.main) := by
  open OMA.S_mo_381781 DisproofMo381781 in
  rintro ⟨P, hP_conv, hP_int, hP_not_zono, n, Q, hQ_zono, hQ_union, hQ_disj⟩
  -- Step 1: P is a convex polygon (convex hull of the union of the vertices of Q i)
  choose S hS_eq _ using fun i => (hQ_zono i).1
  let Sall : Finset (ℝ × ℝ) := Finset.univ.biUnion S
  have hP_eq : P = convexHull ℝ (Sall : Set (ℝ × ℝ)) := by
    apply Set.Subset.antisymm
    · rw [← hQ_union]
      refine Set.iUnion_subset fun i => ?_
      rw [hS_eq i]
      refine convexHull_mono ?_
      intro x hx
      rw [Finset.mem_coe] at hx ⊢
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
    · refine convexHull_min ?_ hP_conv
      intro x hx
      rw [Finset.mem_coe, Finset.mem_biUnion] at hx
      rcases hx with ⟨i, _, hxi⟩
      rw [← hQ_union]
      exact Set.mem_iUnion.mpr ⟨i, by rw [hS_eq i]; exact subset_convexHull ℝ _ hxi⟩
  have hP_poly : IsConvexPolygon P := ⟨Sall, hP_eq, hP_int⟩
  have hSall_ne : Sall.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hP_eq
    simp only [Finset.coe_empty, convexHull_empty] at hP_eq
    rcases hP_int with ⟨p, hp⟩
    have := interior_subset hp
    rw [hP_eq] at this
    exact this
  -- Step 2: For every direction x₀, opposite faces of P have equal projected length
  have heq_len : ∀ x₀ : ℝ,
      sliceLen (convexHull ℝ (Sall : Set (ℝ × ℝ))) x₀
        (tMin (convexHull ℝ (Sall : Set (ℝ × ℝ))) x₀) =
      sliceLen (convexHull ℝ (Sall : Set (ℝ × ℝ))) x₀
        (tMax (convexHull ℝ (Sall : Set (ℝ × ℝ))) x₀) := fun x₀ => by
    rw [← hP_eq]
    exact sliceLen_P_eq hP_poly hQ_zono hQ_union hQ_disj x₀
  -- Step 3: Support function difference is linear, hence P is centrally symmetric
  have hP_int' : (interior (convexHull ℝ (Sall : Set (ℝ × ℝ)))).Nonempty := hP_eq ▸ hP_int
  rcases psi_is_affine hSall_ne hP_int' heq_len with ⟨a₁, a₂, hlin⟩
  have hP_symm : IsCentrallySymmetric P := by
    rw [hP_eq]
    exact centrallySymmetric_of_supp_diff_linear hSall_ne hlin
  exact hP_not_zono ⟨hP_poly, hP_symm⟩
