import OMAReductions.R_arxiv_2308_03925_R1

namespace OMA.P_arxiv_2308_03925_R1_H1

open Filter MeasureTheory
open scoped Pointwise
open OMA.S_arxiv_2308_03925 (Ambient packingDensity)
open OMA.R_arxiv_2308_03925_R1 (finite_inter_closedBall_of_pairwise_sep)

private def cubeSet (t : ℝ) : Set Ambient :=
  {x | ∀ i : Fin 48, |x i| ≤ t / 2}

private def packedSet (X : Set Ambient) (r : ℝ) : Set Ambient :=
  ⋃ x ∈ X, Metric.closedBall x r

private noncomputable def densityRatio (X : Set Ambient) (r t : ℝ) : ℝ :=
  volume.real (packedSet X r ∩ cubeSet t) / volume.real (cubeSet t)

private lemma packingDensity_eq (X : Set Ambient) (r : ℝ) :
    packingDensity X r = Filter.limsup (densityRatio X r) atTop :=
  rfl

private lemma finrank_ambient : Module.finrank ℝ Ambient = 48 := by
  simp [Ambient]

private lemma coord_abs_le_norm (x : Ambient) (i : Fin 48) :
    |x i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le (p := 2) x i

private lemma norm_le_sum_coords (x : Ambient) :
    ‖x‖ ≤ ∑ i : Fin 48, |x i| := by
  rw [EuclideanSpace.norm_eq]
  have h0 : 0 ≤ ∑ i : Fin 48, |x i| :=
    Finset.sum_nonneg (fun i _ => abs_nonneg (x i))
  rw [← Real.sqrt_sq h0]
  refine Real.sqrt_le_sqrt ?_
  have hsq : (∑ i : Fin 48, |x i|) ^ 2 =
      ∑ i : Fin 48, ∑ j : Fin 48, |x i| * |x j| := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.mul_sum]
  rw [hsq]
  have hdiag : ∑ i : Fin 48, ‖x i‖ ^ 2 =
      ∑ i : Fin 48, ∑ j : Fin 48, (if j = i then |x i| * |x j| else 0) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    simp [Real.norm_eq_abs, sq]
  rw [hdiag]
  refine Finset.sum_le_sum ?_
  intro i _
  refine Finset.sum_le_sum ?_
  intro j _
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (abs_nonneg _) (abs_nonneg _)

private lemma cubeSet_subset_ball (t : ℝ) (_ht : 0 ≤ t) :
    cubeSet t ⊆ Metric.ball (0 : Ambient) (24 * t + 1) := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  have hsum : ∑ i : Fin 48, |x i| ≤ ∑ _i : Fin 48, (t / 2) :=
    Finset.sum_le_sum (fun i _ => hx i)
  have hval : (∑ _i : Fin 48, (t / 2)) = 24 * t := by
    simp
    ring
  have hle := le_trans (norm_le_sum_coords x) (hval ▸ hsum)
  linarith

private lemma volume_cubeSet_ne_top (t : ℝ) :
    volume (cubeSet t) ≠ ⊤ := by
  by_cases ht : 0 ≤ t
  · exact ne_of_lt (lt_of_le_of_lt (measure_mono (cubeSet_subset_ball t ht)) measure_ball_lt_top)
  · have hempty : cubeSet t = ∅ := by
      ext x
      simp only [cubeSet, Set.mem_empty_iff_false, iff_false]
      intro hall
      have h0 : |x 0| ≤ t / 2 := hall 0
      have habs : 0 ≤ |x 0| := abs_nonneg _
      linarith
    simp [hempty]

private lemma isClosed_cubeSet (t : ℝ) : IsClosed (cubeSet t) := by
  have heq : cubeSet t = ⋂ i : Fin 48, {x : Ambient | |x i| ≤ t / 2} := by
    ext x
    simp [cubeSet]
  rw [heq]
  refine isClosed_iInter (fun i => ?_)
  exact isClosed_le ((PiLp.continuous_apply 2 (fun _ : Fin 48 => ℝ) i).abs) continuous_const

private lemma cubeSet_eq_smul_unitCube {t : ℝ} (ht : 0 < t) :
    cubeSet t = t • cubeSet 1 := by
  ext x
  constructor
  · intro hx
    refine ⟨t⁻¹ • x, ?_, smul_inv_smul₀ (ne_of_gt ht) x⟩
    intro i
    have hxi : |(t⁻¹ • x) i| = t⁻¹ * |x i| := by
      change |t⁻¹ * x i| = t⁻¹ * |x i|
      rw [abs_mul, abs_of_pos (inv_pos.mpr ht)]
    rw [hxi]
    have h1 := mul_le_mul_of_nonneg_left (hx i) (le_of_lt (inv_pos.mpr ht))
    have h2 : t⁻¹ * (t / 2) = 1 / 2 := by field_simp [ne_of_gt ht]
    linarith
  · rintro ⟨y, hy, rfl⟩ i
    have hyi : |(t • y) i| = t * |y i| := by
      change |t * y i| = t * |y i|
      rw [abs_mul, abs_of_pos ht]
    rw [hyi]
    have h1 := mul_le_mul_of_nonneg_left (hy i) (le_of_lt ht)
    linarith

private lemma volume_real_unitCube_pos :
    0 < volume.real (cubeSet 1) := by
  have hball_sub : Metric.ball (0 : Ambient) (1 / 2) ⊆ cubeSet 1 := by
    intro x hx i
    have hnorm : ‖x‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    exact le_of_lt (lt_of_le_of_lt (coord_abs_le_norm x i) hnorm)
  have hball_ne_zero : volume (Metric.ball (0 : Ambient) (1 / 2)) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero volume ⟨0, Metric.mem_ball_self (by norm_num)⟩
  have hcube_ne_zero : volume (cubeSet 1) ≠ 0 :=
    fun h0 => hball_ne_zero (measure_mono_null hball_sub h0)
  rw [measureReal_def]
  exact ENNReal.toReal_pos hcube_ne_zero (volume_cubeSet_ne_top 1)

private lemma volume_real_cubeSet {t : ℝ} (ht : 0 < t) :
    volume.real (cubeSet t) = t ^ 48 * volume.real (cubeSet 1) := by
  rw [cubeSet_eq_smul_unitCube ht, measureReal_def, Measure.addHaar_smul, finrank_ambient,
      abs_of_nonneg (pow_nonneg (le_of_lt ht) _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (le_of_lt ht) _), ← measureReal_def]

private lemma densityRatio_nonneg (X : Set Ambient) (r t : ℝ) :
    0 ≤ densityRatio X r t :=
  div_nonneg measureReal_nonneg measureReal_nonneg

private lemma densityRatio_le_one (X : Set Ambient) (r t : ℝ) :
    densityRatio X r t ≤ 1 := by
  unfold densityRatio
  by_cases h0 : volume.real (cubeSet t) = 0
  · simp [h0]
  · have hpos : 0 < volume.real (cubeSet t) :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    rw [div_le_one hpos]
    exact measureReal_mono Set.inter_subset_right (volume_cubeSet_ne_top t)

private lemma isCoboundedUnder_densityRatio (X : Set Ambient) (r : ℝ) :
    Filter.IsCoboundedUnder (· ≤ ·) atTop (densityRatio X r) :=
  ⟨0, fun _ hb => by
    rw [Filter.eventually_map] at hb
    rcases ((Filter.Eventually.of_forall (densityRatio_nonneg X r)).and hb).exists with ⟨_, h0, hb'⟩
    exact le_trans h0 hb'⟩

private lemma isBoundedUnder_densityRatio (X : Set Ambient) (r : ℝ) :
    Filter.IsBoundedUnder (· ≤ ·) atTop (densityRatio X r) :=
  ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall (densityRatio_le_one X r))⟩

private noncomputable def shiftVec (T : ℝ) (k : Fin 48 → ℤ) : Ambient :=
  (WithLp.equiv 2 (Fin 48 → ℝ)).symm (fun i => (k i : ℝ) * T)

private lemma shiftVec_apply (T : ℝ) (k : Fin 48 → ℤ) (i : Fin 48) :
    shiftVec T k i = (k i : ℝ) * T :=
  rfl

private lemma shiftVec_add_single (T : ℝ) (k : Fin 48 → ℤ) (i : Fin 48) :
    shiftVec T k + T • EuclideanSpace.single i (1 : ℝ) =
      shiftVec T (Function.update k i (k i + 1)) := by
  ext j
  change shiftVec T k j + T * (EuclideanSpace.single i (1 : ℝ) j) =
    shiftVec T (Function.update k i (k i + 1)) j
  simp only [shiftVec_apply, PiLp.single_apply]
  by_cases hji : j = i
  · subst hji
    simp
    ring
  · simp [hji]

private lemma shiftVec_sub_single (T : ℝ) (k : Fin 48 → ℤ) (i : Fin 48) :
    shiftVec T k - T • EuclideanSpace.single i (1 : ℝ) =
      shiftVec T (Function.update k i (k i - 1)) := by
  ext j
  change shiftVec T k j - T * (EuclideanSpace.single i (1 : ℝ) j) =
    shiftVec T (Function.update k i (k i - 1)) j
  simp only [shiftVec_apply, PiLp.single_apply]
  by_cases hji : j = i
  · subst hji
    simp
    ring
  · simp [hji]

private lemma tendsto_ratio_pow_48 (c : ℝ) :
    Filter.Tendsto (fun t : ℝ => (t / (t + c)) ^ 48) atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun t : ℝ => (1 + c / t)⁻¹) atTop (nhds ((1 + 0)⁻¹)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).inv₀ (by norm_num)
  have hcongr : Filter.Tendsto (fun t : ℝ => t / (t + c)) atTop (nhds 1) := by
    have heq : (fun t : ℝ => (1 + c / t)⁻¹) =ᶠ[atTop] (fun t : ℝ => t / (t + c)) := by
      filter_upwards [Filter.eventually_gt_atTop (max (-c) 0)] with t ht
      have ht0 : t ≠ 0 := ne_of_gt (lt_of_le_of_lt (le_max_right _ _) ht)
      have htc : t + c ≠ 0 := by
        have hgt : -c < t := lt_of_le_of_lt (le_max_left _ _) ht
        linarith
      field_simp [ht0, htc]
    simpa using h1.congr' heq
  simpa using hcongr.pow 48

private theorem prove_H1 : OMA.R_arxiv_2308_03925_R1.H1 := by
  intro X hX_sep ε hε
  let r₀ : ℝ := Real.sqrt 6 / 2
  have hr₀_pos : 0 < r₀ := by positivity
  have h2r₀ : 2 * r₀ = Real.sqrt 6 := by dsimp [r₀]; ring
  have hX_sep' : X.Pairwise (fun x y => 2 * r₀ ≤ dist x y) := by
    simpa [h2r₀] using hX_sep
  have hfreq : ∃ᶠ t : ℝ in atTop,
      packingDensity X r₀ - ε / 2 < densityRatio X r₀ t := by
    rw [packingDensity_eq]
    exact Filter.frequently_lt_of_lt_limsup
      (isCoboundedUnder_densityRatio X r₀) (by linarith)
  have hev_ratio : ∀ᶠ t : ℝ in atTop,
      0 < t ∧ 1 - ε / 2 ≤ (t / (t + 4 * r₀)) ^ 48 := by
    have hgt : ∀ᶠ t : ℝ in atTop, (0 : ℝ) < t := Filter.eventually_gt_atTop 0
    have hpow : ∀ᶠ t : ℝ in atTop, 1 - ε / 2 ≤ (t / (t + 4 * r₀)) ^ 48 :=
      (tendsto_ratio_pow_48 (4 * r₀)).eventually (le_mem_nhds (by linarith))
    exact hgt.and hpow
  rcases (hfreq.and_eventually hev_ratio).exists with ⟨t, ht_dens, ht_pos, ht_pow⟩
  let T : ℝ := t + 4 * r₀
  have hT_pos : 0 < T := by positivity
  let X₀ : Set Ambient := X ∩ cubeSet (t + 2 * r₀)
  let Y : Set Ambient := {y | ∃ x ∈ X₀, ∃ k : Fin 48 → ℤ, y = x + shiftVec T k}
  refine ⟨Y, T, hT_pos, ?_, ?_, ?_⟩
  · -- Periodicity under +/- T along each coordinate axis
    rintro y ⟨x, hx₀, k, rfl⟩ i
    constructor
    · refine ⟨x, hx₀, Function.update k i (k i + 1), ?_⟩
      rw [add_assoc, shiftVec_add_single]
    · refine ⟨x, hx₀, Function.update k i (k i - 1), ?_⟩
      rw [add_sub_assoc, shiftVec_sub_single]
  · -- Pairwise separation by sqrt 6
    rintro _ ⟨x₁, hx₁, k₁, rfl⟩ _ ⟨x₂, hx₂, k₂, rfl⟩ hne
    by_cases hk : k₁ = k₂
    · subst hk
      have hx_ne : x₁ ≠ x₂ := fun h => hne (by rw [h])
      have hdist : dist (x₁ + shiftVec T k₁) (x₂ + shiftVec T k₁) = dist x₁ x₂ :=
        dist_add_right x₁ x₂ (shiftVec T k₁)
      rw [hdist]
      exact hX_sep hx₁.1 hx₂.1 hx_ne
    · have hex : ∃ i : Fin 48, k₁ i ≠ k₂ i := by
        by_contra hall
        exact hk (funext (fun i => by_contra (fun hi => hall ⟨i, hi⟩)))
      rcases hex with ⟨i, hi⟩
      have hdiff_int : (1 : ℝ) ≤ |(k₁ i : ℝ) - (k₂ i : ℝ)| := by
        have hne_z : k₁ i - k₂ i ≠ 0 := sub_ne_zero.mpr hi
        have h1z : (1 : ℤ) ≤ |k₁ i - k₂ i| := Int.one_le_abs hne_z
        have h1r : (1 : ℝ) ≤ ((|k₁ i - k₂ i| : ℤ) : ℝ) := by exact_mod_cast h1z
        simpa [Int.cast_abs, Int.cast_sub] using h1r
      have hcoord_eq :
          ((x₁ + shiftVec T k₁) - (x₂ + shiftVec T k₂)) i =
            ((k₁ i : ℝ) - (k₂ i : ℝ)) * T + (x₁ i - x₂ i) := by
        change (x₁ i + (k₁ i : ℝ) * T) - (x₂ i + (k₂ i : ℝ) * T) = _
        ring
      have hT_term : T ≤ |((k₁ i : ℝ) - (k₂ i : ℝ)) * T| := by
        rw [abs_mul, abs_of_pos hT_pos]
        nlinarith
      have hx_term : |x₁ i - x₂ i| ≤ t + 2 * r₀ := by
        have h1 : |x₁ i| ≤ (t + 2 * r₀) / 2 := hx₁.2 i
        have h2 : |x₂ i| ≤ (t + 2 * r₀) / 2 := hx₂.2 i
        have htri : |x₁ i - x₂ i| ≤ |x₁ i| + |x₂ i| := abs_sub _ _
        linarith
      have hcoord_ge : Real.sqrt 6 ≤ |((x₁ + shiftVec T k₁) - (x₂ + shiftVec T k₂)) i| := by
        rw [hcoord_eq]
        have hrev := abs_sub_abs_le_abs_sub (((k₁ i : ℝ) - (k₂ i : ℝ)) * T) (-(x₁ i - x₂ i))
        rw [sub_neg_eq_add, abs_neg] at hrev
        dsimp only [T] at hT_term
        linarith
      rw [dist_eq_norm]
      exact le_trans hcoord_ge (coord_abs_le_norm _ i)
  · -- Packing density lower bound
    let A : Set Ambient := packedSet X r₀ ∩ cubeSet t
    have hA_eq : A = packedSet X₀ r₀ ∩ cubeSet t := by
      ext z
      constructor
      · rintro ⟨hzp, hzc⟩
        refine ⟨?_, hzc⟩
        simp only [packedSet, Set.mem_iUnion] at hzp ⊢
        rcases hzp with ⟨x, hxX, hzx⟩
        refine ⟨x, ⟨hxX, ?_⟩, hzx⟩
        intro i
        have hzi : |z i| ≤ t / 2 := hzc i
        have hxzi : |x i - z i| ≤ r₀ := by
          have h1 : |(x - z) i| ≤ ‖x - z‖ := coord_abs_le_norm (x - z) i
          have h2 : ‖x - z‖ ≤ r₀ := by
            simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hzx
          simpa using le_trans h1 h2
        have htri : |x i| ≤ |z i| + |x i - z i| := by
          have h_eq : x i = z i + (x i - z i) := by ring
          conv_lhs => rw [h_eq]
          exact abs_add_le _ _
        linarith
      · rintro ⟨hzp, hzc⟩
        refine ⟨?_, hzc⟩
        simp only [packedSet, Set.mem_iUnion] at hzp ⊢
        rcases hzp with ⟨x, hx₀, hzx⟩
        exact ⟨x, hx₀.1, hzx⟩
    have hX₀_fin : X₀.Finite := by
      have hsub : X₀ ⊆ X ∩ Metric.closedBall (0 : Ambient) (24 * (t + 2 * r₀) + 1) := by
        intro x ⟨hxX, hxc⟩
        exact ⟨hxX, Metric.ball_subset_closedBall (cubeSet_subset_ball _ (by positivity) hxc)⟩
      exact (finite_inter_closedBall_of_pairwise_sep hr₀_pos hX_sep' _).subset hsub
    have hA_meas : MeasurableSet A := by
      rw [hA_eq]
      have hpack_closed : IsClosed (packedSet X₀ r₀) :=
        hX₀_fin.isClosed_biUnion (fun _ _ => Metric.isClosed_closedBall)
      exact hpack_closed.measurableSet.inter (isClosed_cubeSet t).measurableSet
    have hA_ne_top : volume A ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right)
        (lt_top_iff_ne_top.mpr (volume_cubeSet_ne_top t)))
    have hshift_sub_Y : ∀ k : Fin 48 → ℤ, shiftVec T k +ᵥ A ⊆ packedSet Y r₀ := by
      intro k w hw
      rcases hw with ⟨z, hzA, rfl⟩
      rw [hA_eq] at hzA
      rcases hzA.1 with ⟨_, ⟨x, rfl⟩, ⟨_, ⟨hx₀, rfl⟩, hzx⟩⟩
      simp only [packedSet, Set.mem_iUnion]
      refine ⟨x + shiftVec T k, ⟨x, hx₀, k, rfl⟩, ?_⟩
      change dist (shiftVec T k + z) (x + shiftVec T k) ≤ r₀
      rw [add_comm (shiftVec T k) z, dist_add_right]
      exact hzx
    have hshift_disj :
        (Set.univ : Set (Fin 48 → ℤ)).PairwiseDisjoint (fun k => shiftVec T k +ᵥ A) := by
      intro k₁ _ k₂ _ hk
      rw [Function.onFun, Set.disjoint_left]
      intro w hw₁ hw₂
      rcases hw₁ with ⟨z₁, hz₁, hEq₁⟩
      rcases hw₂ with ⟨z₂, hz₂, hEq₂⟩
      have hex : ∃ i : Fin 48, k₁ i ≠ k₂ i := by
        by_contra hall
        exact hk (funext (fun i => by_contra (fun hi => hall ⟨i, hi⟩)))
      rcases hex with ⟨i, hi⟩
      have hdiff_int : (1 : ℝ) ≤ |(k₁ i : ℝ) - (k₂ i : ℝ)| := by
        have h1z : (1 : ℤ) ≤ |k₁ i - k₂ i| := Int.one_le_abs (sub_ne_zero.mpr hi)
        have h1r : (1 : ℝ) ≤ ((|k₁ i - k₂ i| : ℤ) : ℝ) := by exact_mod_cast h1z
        simpa [Int.cast_abs, Int.cast_sub] using h1r
      have hEq : shiftVec T k₁ + z₁ = shiftVec T k₂ + z₂ := hEq₁.trans hEq₂.symm
      have hi_eq : (k₁ i : ℝ) * T + z₁ i = (k₂ i : ℝ) * T + z₂ i := by
        have h := congr_arg (fun u : Ambient => u i) hEq
        simpa [shiftVec_apply] using h
      have hmul_eq : ((k₁ i : ℝ) - (k₂ i : ℝ)) * T = z₂ i - z₁ i := by linarith
      have hT_le : T ≤ |z₂ i - z₁ i| := by
        rw [← hmul_eq, abs_mul, abs_of_pos hT_pos]
        nlinarith
      have hz_le : |z₂ i - z₁ i| ≤ t := by
        have h1 : |z₁ i| ≤ t / 2 := hz₁.2 i
        have h2 : |z₂ i| ≤ t / 2 := hz₂.2 i
        have htri : |z₂ i - z₁ i| ≤ |z₂ i| + |z₁ i| := abs_sub _ _
        linarith
      dsimp only [T] at hT_le
      linarith
    have hfreq_Y : ∃ᶠ s : ℝ in atTop,
        (t / T) ^ 48 * densityRatio X r₀ t ≤ densityRatio Y r₀ s := by
      rw [Filter.frequently_atTop]
      intro M
      obtain ⟨n, hn⟩ := exists_nat_gt (M / T)
      let s : ℝ := (2 * (n : ℝ) + 1) * T
      have hs_pos : 0 < s := by positivity
      have hs_ge : M ≤ s := by
        have hMT : M < (n : ℝ) * T := (div_lt_iff₀ hT_pos).mp hn
        dsimp only [s]
        nlinarith
      refine ⟨s, hs_ge, ?_⟩
      let Kn : Finset (Fin 48 → ℤ) :=
        Fintype.piFinset (fun _ : Fin 48 => Finset.Icc (-(n : ℤ)) (n : ℤ))
      have hKn_card : (Kn.card : ℝ) = (2 * (n : ℝ) + 1) ^ 48 := by
        have hIcc : (Finset.Icc (-(n : ℤ)) (n : ℤ)).card = 2 * n + 1 := by
          rw [Int.card_Icc]
          omega
        have hcard : Kn.card = (2 * n + 1) ^ 48 := by
          simp [Kn, Fintype.card_piFinset, hIcc]
        rw [hcard]
        push_cast
        rfl
      have hKn_sub : (⋃ k ∈ Kn, shiftVec T k +ᵥ A) ⊆ packedSet Y r₀ ∩ cubeSet s := by
        intro w hw
        simp only [Set.mem_iUnion] at hw
        rcases hw with ⟨k, hkKn, hw_mem⟩
        refine ⟨hshift_sub_Y k hw_mem, ?_⟩
        rcases hw_mem with ⟨z, hzA, rfl⟩
        intro i
        have hki_mem : k i ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) :=
          (Fintype.mem_piFinset.mp hkKn) i
        rw [Finset.mem_Icc] at hki_mem
        have hki_abs : |(k i : ℝ)| ≤ (n : ℝ) := by
          rw [abs_le]
          constructor <;> exact_mod_cast (by linarith [hki_mem.1, hki_mem.2] : _)
        have hzi : |z i| ≤ t / 2 := hzA.2 i
        have hcoord : |(shiftVec T k +ᵥ z) i| ≤ |(k i : ℝ)| * T + |z i| := by
          change |(k i : ℝ) * T + z i| ≤ _
          refine le_trans (abs_add_le _ _) ?_
          rw [abs_mul, abs_of_pos hT_pos]
        have htT : t / 2 ≤ T / 2 := by dsimp only [T]; linarith
        dsimp only [s]
        nlinarith
      have hvol_ge : (2 * (n : ℝ) + 1) ^ 48 * volume.real A ≤
          volume.real (packedSet Y r₀ ∩ cubeSet s) := by
        have hsum : volume.real (⋃ k ∈ Kn, shiftVec T k +ᵥ A) =
            (2 * (n : ℝ) + 1) ^ 48 * volume.real A := by
          rw [measureReal_biUnion_finset (hshift_disj.subset (Set.subset_univ _))
            (fun k _ => hA_meas.const_vadd (shiftVec T k))
            (fun k _ => by rw [measure_vadd]; exact hA_ne_top)]
          have hconst : ∀ k ∈ Kn, volume.real (shiftVec T k +ᵥ A) = volume.real A := by
            intro k _
            rw [measureReal_def, measure_vadd, ← measureReal_def]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hKn_card]
        rw [← hsum]
        exact measureReal_mono hKn_sub
          (ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right)
            (lt_top_iff_ne_top.mpr (volume_cubeSet_ne_top s))))
      unfold densityRatio
      rw [volume_real_cubeSet hs_pos, volume_real_cubeSet ht_pos]
      have hden_s : 0 < s ^ 48 * volume.real (cubeSet 1) :=
        mul_pos (pow_pos hs_pos 48) volume_real_unitCube_pos
      have hden_t : 0 < t ^ 48 * volume.real (cubeSet 1) :=
        mul_pos (pow_pos ht_pos 48) volume_real_unitCube_pos
      have h2n1_ne : (2 * (n : ℝ) + 1) ^ 48 ≠ 0 := pow_ne_zero 48 (by positivity)
      have hT48_ne : T ^ 48 ≠ 0 := pow_ne_zero 48 (ne_of_gt hT_pos)
      have ht48_ne : t ^ 48 ≠ 0 := pow_ne_zero 48 (ne_of_gt ht_pos)
      have hV1_ne : volume.real (cubeSet 1) ≠ 0 := ne_of_gt volume_real_unitCube_pos
      have hdiv := div_le_div_of_nonneg_right hvol_ge (le_of_lt hden_s)
      refine le_trans (le_of_eq ?_) hdiv
      dsimp only [A, s]
      rw [mul_pow, div_pow]
      field_simp [h2n1_ne, hT48_ne, ht48_ne, hV1_ne]
    have hY_ge : (t / T) ^ 48 * densityRatio X r₀ t ≤ packingDensity Y r₀ := by
      rw [packingDensity_eq]
      exact Filter.le_limsup_of_frequently_le hfreq_Y (isBoundedUnder_densityRatio Y r₀)
    have hp_le_one : (t / T) ^ 48 ≤ 1 := by
      refine pow_le_one₀ (div_nonneg (le_of_lt ht_pos) (le_of_lt hT_pos)) ?_
      rw [div_le_one hT_pos]
      dsimp only [T]
      linarith
    have hq_nonneg : 0 ≤ densityRatio X r₀ t := densityRatio_nonneg X r₀ t
    have hq_le_one : densityRatio X r₀ t ≤ 1 := densityRatio_le_one X r₀ t
    have hdiff_le : (1 - (t / T) ^ 48) * densityRatio X r₀ t ≤ ε / 2 := by
      have h1 : 1 - (t / T) ^ 48 ≤ ε / 2 := by dsimp only [T]; linarith
      have h2 : 0 ≤ 1 - (t / T) ^ 48 := by linarith
      nlinarith
    linarith

end OMA.P_arxiv_2308_03925_R1_H1

theorem OMA.solution : OMA.R_arxiv_2308_03925_R1.H1 :=
  OMA.P_arxiv_2308_03925_R1_H1.prove_H1
