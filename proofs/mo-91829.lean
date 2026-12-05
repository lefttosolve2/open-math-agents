import OMAStatements.S_mo_91829

open MeasureTheory
open scoped Topology

/-!
# Proof for MathOverflow 91829

We construct the increasing (monotone) rearrangement `g` of a continuous positive function `f` on
`[a, b]` (`a < b`) as the generalized quantile inverse of the distribution function
`μ y = volume ([a, b] ∩ f ⁻¹' (-∞, y])`. Because `μ` is monotone and right-continuous with
`μ y < b - a` for `y < sup f` and `μ (sup f) = b - a`, `g` is monotone on `[a, b]` with
`g a = inf f`, `g b = sup f`, and pushforward `Measure.map g (volume.restrict [a, b])` equal to
`Measure.map f (volume.restrict [a, b])`, yielding the requested truncated integrals for all `s, t`.
-/

/-- Proof of `OMA.S_mo_91829.main` via the monotone rearrangement on `[a, b]`. -/
theorem OMA.solution : type_of% @OMA.S_mo_91829.main := by
  intro a b hab f hf hfpos
  let I : Set ℝ := Set.Icc a b
  have hI_ne : I.Nonempty := ⟨a, Set.left_mem_Icc.mpr hab.le⟩
  have hf_comp : IsCompact (f '' I) := isCompact_Icc.image_of_continuousOn hf
  have hf_ne : (f '' I).Nonempty := hI_ne.image f
  have hf_bddB : BddBelow (f '' I) := hf_comp.bddBelow
  have hf_bddA : BddAbove (f '' I) := hf_comp.bddAbove
  let m : ℝ := sInf (f '' I)
  let M : ℝ := sSup (f '' I)
  have hm_mem : m ∈ f '' I := hf_comp.sInf_mem hf_ne
  have hM_mem : M ∈ f '' I := hf_comp.sSup_mem hf_ne
  have hm_le : ∀ x ∈ I, m ≤ f x := fun x hx => csInf_le hf_bddB ⟨x, hx, rfl⟩
  have hM_ge : ∀ x ∈ I, f x ≤ M := fun x hx => le_csSup hf_bddA ⟨x, hx, rfl⟩
  have hmM : m ≤ M := by
    obtain ⟨xm, hxm, _⟩ := hm_mem
    exact le_trans (hm_le xm hxm) (hM_ge xm hxm) |>.trans' le_rfl
  let μ : ℝ → ℝ := fun y => (volume (I ∩ f ⁻¹' Set.Iic y)).toReal
  have hI_lt_top : volume I ≠ ⊤ := measure_Icc_lt_top.ne
  have hI_vol : volume I = ENNReal.ofReal (b - a) := Real.volume_Icc
  have hI_vol_toReal : (volume I).toReal = b - a := by
    rw [hI_vol, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  have hsub_lt_top : ∀ y, volume (I ∩ f ⁻¹' Set.Iic y) ≠ ⊤ := fun y =>
    ne_top_of_le_ne_top hI_lt_top (measure_mono Set.inter_subset_left)
  have hsub_meas : ∀ y, MeasurableSet (I ∩ f ⁻¹' Set.Iic y) := fun y =>
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).measurableSet
  have hμ_nonneg : ∀ y, 0 ≤ μ y := fun _ => ENNReal.toReal_nonneg
  have hμ_le : ∀ y, μ y ≤ b - a := fun y => by
    calc
      μ y ≤ (volume I).toReal :=
        ENNReal.toReal_mono hI_lt_top (measure_mono Set.inter_subset_left)
      _ = b - a := hI_vol_toReal
  have hμ_M : μ M = b - a := by
    have hEq : I ∩ f ⁻¹' Set.Iic M = I := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, and_iff_left_iff_imp]
      exact hM_ge x
    dsimp [μ]
    rw [hEq, hI_vol_toReal]
  have hμ_mono : Monotone μ := by
    intro y₁ y₂ hy
    refine ENNReal.toReal_mono (hsub_lt_top y₂) (measure_mono ?_)
    intro x hx
    exact ⟨hx.1, le_trans hx.2 hy⟩
  have hμ_lt_of_lt_M : ∀ y < M, μ y < b - a := by
    intro y hyM
    obtain ⟨xM, hxM, hxM_eq⟩ := hM_mem
    have hcont : ContinuousWithinAt f I xM := hf xM hxM
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hcont (M - y) (sub_pos.mpr hyM)
    let u : ℝ := max a (xM - δ / 2)
    let v : ℝ := min b (xM + δ / 2)
    have huv : u < v := by
      dsimp [u, v]
      simp only [max_lt_iff, lt_min_iff]
      refine ⟨⟨hab, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hxM.1, hxM.2]
    let J : Set ℝ := Set.Icc u v
    have hJI : J ⊆ I := fun z hz =>
      ⟨le_trans (le_max_left _ _) hz.1, le_trans hz.2 (min_le_left _ _)⟩
    have hJf : ∀ z ∈ J, y < f z := by
      intro z hz
      have hdist : dist z xM < δ := by
        rw [Real.dist_eq, abs_lt]
        have hz1 : xM - δ / 2 ≤ z := le_trans (le_max_right _ _) hz.1
        have hz2 : z ≤ xM + δ / 2 := le_trans hz.2 (min_le_right _ _)
        constructor <;> linarith
      have hfz := hδ (hJI hz) hdist
      rw [hxM_eq, Real.dist_eq, abs_lt] at hfz
      linarith
    have hdisj : Disjoint (I ∩ f ⁻¹' Set.Iic y) J := by
      rw [Set.disjoint_left]
      intro z hzx hzJ
      exact not_lt_of_ge hzx.2 (hJf z hzJ)
    have hvolJ : 0 < (volume J).toReal := by
      have : volume J = ENNReal.ofReal (v - u) := Real.volume_Icc
      rw [this, ENNReal.toReal_ofReal (sub_nonneg.mpr huv.le)]
      linarith
    have hsum_le : volume (I ∩ f ⁻¹' Set.Iic y) + volume J ≤ volume I := by
      rw [← measure_union hdisj measurableSet_Icc]
      exact measure_mono (Set.union_subset Set.inter_subset_left hJI)
    have hsum_toReal : μ y + (volume J).toReal ≤ b - a := by
      have hJ_lt_top : volume J ≠ ⊤ := measure_Icc_lt_top.ne
      rw [← ENNReal.toReal_add (hsub_lt_top y) hJ_lt_top, ← hI_vol_toReal]
      exact ENNReal.toReal_mono hI_lt_top hsum_le
    linarith
  have hμ_right_cont : ∀ y x, (∀ δ > 0, x ≤ μ (y + δ)) → x ≤ μ y := by
    intro y x hx
    let A : ℕ → Set ℝ := fun n => I ∩ f ⁻¹' Set.Iic (y + 1 / ((n : ℝ) + 1))
    have hA_anti : Antitone A := by
      intro n₁ n₂ hn z hz
      refine ⟨hz.1, Set.mem_preimage.mpr (Set.mem_Iic.mpr (le_trans (Set.mem_Iic.mp hz.2) ?_))⟩
      gcongr
    have hA_meas : ∀ n, MeasurableSet (A n) := fun n => hsub_meas _
    have hA_inter : (⋂ n : ℕ, A n) = I ∩ f ⁻¹' Set.Iic y := by
      ext z
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, A]
      constructor
      · intro h
        refine ⟨(h 0).1, ?_⟩
        by_contra hgt
        push Not at hgt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
        have hzn := (h n).2
        linarith
      · intro h n
        refine ⟨h.1, le_trans h.2 ?_⟩
        have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have htend : Filter.Tendsto (fun n => volume (A n)) Filter.atTop
        (𝓝 (volume (I ∩ f ⁻¹' Set.Iic y))) := by
      rw [← hA_inter]
      exact MeasureTheory.tendsto_measure_iInter_atTop (fun n => (hA_meas n).nullMeasurableSet)
        hA_anti ⟨0, hsub_lt_top _⟩
    have htend_toReal : Filter.Tendsto (fun n : ℕ => μ (y + 1 / ((n : ℝ) + 1))) Filter.atTop
        (𝓝 (μ y)) :=
      (ENNReal.tendsto_toReal (hsub_lt_top y)).comp htend
    exact ge_of_tendsto htend_toReal
      (Filter.Eventually.of_forall fun n : ℕ => hx (1 / ((n : ℝ) + 1)) (by positivity))
  let T : ℝ → Set ℝ := fun x => {y ∈ Set.Icc m M | x - a ≤ μ y}
  have hT_ne : ∀ x ∈ I, (T x).Nonempty := by
    intro x hx
    refine ⟨M, ⟨hmM, le_rfl⟩, ?_⟩
    rw [hμ_M]
    linarith [hx.2]
  have hT_bddB : ∀ x, BddBelow (T x) := fun _ => ⟨m, fun _ hy => hy.1.1⟩
  let g₀ : ℝ → ℝ := fun x => sInf (T x)
  let g : ℝ → ℝ := fun x => if x < a then m else if b < x then M else g₀ x
  have hg₀_bounds : ∀ x ∈ I, m ≤ g₀ x ∧ g₀ x ≤ M := by
    intro x hx
    constructor
    · exact le_csInf (hT_ne x hx) fun _ hy => hy.1.1
    · exact csInf_le (hT_bddB x) ⟨⟨hmM, le_rfl⟩, by rw [hμ_M]; linarith [hx.2]⟩
  have hg_eq_on_I : ∀ x ∈ I, g x = g₀ x := by
    intro x hx
    dsimp [g]
    rw [if_neg (not_lt.mpr hx.1), if_neg (not_lt.mpr hx.2)]
  have hg₀_mono : MonotoneOn g₀ I := by
    intro x₁ hx₁ x₂ hx₂ hx₁₂
    refine csInf_le_csInf (hT_bddB x₁) (hT_ne x₂ hx₂) ?_
    intro y hy
    exact ⟨hy.1, le_trans (by linarith) hy.2⟩
  have hg_mono : Monotone g := by
    intro x₁ x₂ hx₁₂
    by_cases h1a : x₁ < a
    · dsimp [g]
      rw [if_pos h1a]
      split_ifs with h2a h2b
      · exact le_rfl
      · exact hmM
      · exact (hg₀_bounds x₂ ⟨not_lt.mp h2a, not_lt.mp h2b⟩).1
    · by_cases h1b : b < x₁
      · have h2a : ¬ x₂ < a := by linarith
        have h2b : b < x₂ := by linarith
        dsimp [g]
        rw [if_neg h1a, if_pos h1b, if_neg h2a, if_pos h2b]
      · have hx₁I : x₁ ∈ I := ⟨not_lt.mp h1a, not_lt.mp h1b⟩
        have h2a : ¬ x₂ < a := by linarith
        dsimp [g]
        rw [if_neg h1a, if_neg h1b, if_neg h2a]
        split_ifs with h2b
        · exact (hg₀_bounds x₁ hx₁I).2
        · exact hg₀_mono hx₁I ⟨not_lt.mp h2a, not_lt.mp h2b⟩ hx₁₂
  have hga : g a = m := by
    rw [hg_eq_on_I a (Set.left_mem_Icc.mpr hab.le)]
    refine le_antisymm ?_ (hg₀_bounds a (Set.left_mem_Icc.mpr hab.le)).1
    exact csInf_le (hT_bddB a) ⟨⟨le_rfl, hmM⟩, by simpa using hμ_nonneg m⟩
  have hgb : g b = M := by
    rw [hg_eq_on_I b (Set.right_mem_Icc.mpr hab.le)]
    refine le_antisymm (hg₀_bounds b (Set.right_mem_Icc.mpr hab.le)).2 ?_
    refine le_csInf (hT_ne b (Set.right_mem_Icc.mpr hab.le)) fun y hy => ?_
    by_contra hyM
    push Not at hyM
    have hlt := hμ_lt_of_lt_M y hyM
    linarith [hy.2]
  have hgalois : ∀ x ∈ I, ∀ y ∈ Set.Icc m M, g x ≤ y ↔ x - a ≤ μ y := by
    intro x hx y hy
    rw [hg_eq_on_I x hx]
    constructor
    · intro hgy
      refine hμ_right_cont y (x - a) fun δ hδ => ?_
      have hlt : g₀ x < y + δ := by linarith
      obtain ⟨u, huT, hu_lt⟩ := exists_lt_of_csInf_lt (hT_ne x hx) hlt
      exact le_trans huT.2 (hμ_mono hu_lt.le)
    · intro hxy
      exact csInf_le (hT_bddB x) ⟨hy, hxy⟩
  have hvol_eq : ∀ y, volume (I ∩ g ⁻¹' Set.Iic y) = volume (I ∩ f ⁻¹' Set.Iic y) := by
    intro y
    by_cases hym : y < m
    · have hg_empty : I ∩ g ⁻¹' Set.Iic y = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hx hgx
        rw [hg_eq_on_I x hx] at hgx
        linarith [(hg₀_bounds x hx).1]
      have hf_empty : I ∩ f ⁻¹' Set.Iic y = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hx hfx
        linarith [hm_le x hx]
      rw [hg_empty, hf_empty]
    · push Not at hym
      by_cases hyM : M ≤ y
      · have hg_full : I ∩ g ⁻¹' Set.Iic y = I := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, and_iff_left_iff_imp]
          intro hx
          rw [hg_eq_on_I x hx]
          exact le_trans (hg₀_bounds x hx).2 hyM
        have hf_full : I ∩ f ⁻¹' Set.Iic y = I := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, and_iff_left_iff_imp]
          intro hx
          exact le_trans (hM_ge x hx) hyM
        rw [hg_full, hf_full]
      · push Not at hyM
        have hg_Icc : I ∩ g ⁻¹' Set.Iic y = Set.Icc a (a + μ y) := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, I]
          constructor
          · rintro ⟨⟨hxa, hxb⟩, hgx⟩
            have hle := (hgalois x ⟨hxa, hxb⟩ y ⟨hym, hyM.le⟩).mp hgx
            exact ⟨hxa, by linarith⟩
          · rintro ⟨hxa, hxu⟩
            have hxb : x ≤ b := by linarith [hμ_le y]
            have hgx := (hgalois x ⟨hxa, hxb⟩ y ⟨hym, hyM.le⟩).mpr (by linarith)
            exact ⟨⟨hxa, hxb⟩, hgx⟩
        rw [hg_Icc, Real.volume_Icc]
        have hsub : a + μ y - a = μ y := by ring
        rw [hsub, ENNReal.ofReal_toReal (hsub_lt_top y)]
  let μI : MeasureTheory.Measure ℝ := volume.restrict I
  have : MeasureTheory.IsFiniteMeasure μI :=
    ⟨by rw [MeasureTheory.Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hg_meas : Measurable g := hg_mono.measurable
  have hf_aemeas : AEMeasurable f μI := hf.aemeasurable measurableSet_Icc
  have hmap : MeasureTheory.Measure.map g μI = MeasureTheory.Measure.map f μI := by
    refine MeasureTheory.Measure.ext_of_Iic _ _ fun y => ?_
    rw [MeasureTheory.Measure.map_apply hg_meas measurableSet_Iic,
      MeasureTheory.Measure.map_apply_of_aemeasurable hf_aemeas measurableSet_Iic,
      MeasureTheory.Measure.restrict_apply' measurableSet_Icc,
      MeasureTheory.Measure.restrict_apply' measurableSet_Icc,
      Set.inter_comm _ I, Set.inter_comm _ I]
    exact hvol_eq y
  refine ⟨g, hg_mono.monotoneOn I, hga, hgb, ?_⟩
  intro s t
  have hind_g : {x | s ≤ g x ∧ g x ≤ t}.indicator g =
      fun x => (Set.Icc s t).indicator (id : ℝ → ℝ) (g x) := by
    funext x
    simp [Set.indicator_apply, Set.mem_Icc]
  have hind_f : {x | s ≤ f x ∧ f x ≤ t}.indicator f =
      fun x => (Set.Icc s t).indicator (id : ℝ → ℝ) (f x) := by
    funext x
    simp [Set.indicator_apply, Set.mem_Icc]
  have hind_meas : Measurable ((Set.Icc s t).indicator (id : ℝ → ℝ)) :=
    measurable_id.indicator measurableSet_Icc
  change ∫ x, {x | s ≤ g x ∧ g x ≤ t}.indicator g x ∂μI =
    ∫ x, {x | s ≤ f x ∧ f x ≤ t}.indicator f x ∂μI
  rw [hind_g, hind_f,
    ← MeasureTheory.integral_map hg_meas.aemeasurable
      hind_meas.stronglyMeasurable.aestronglyMeasurable,
    ← MeasureTheory.integral_map hf_aemeas
      hind_meas.stronglyMeasurable.aestronglyMeasurable,
    hmap]
