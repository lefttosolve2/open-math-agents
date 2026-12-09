import OMAStatements.S_mo_389433

open OMA.S_mo_389433

/-- A continuous function on `[0,1]`, vanishing at both ends, which is midpoint-concave near each
point of `[0,1]`, is nonnegative on `[0,1]`. -/
theorem mo389433_nonneg_of_local (φ : ℝ → ℝ) (hc : ContinuousOn φ (Set.Icc 0 1))
    (h0 : φ 0 = 0) (h1 : φ 1 = 0)
    (hloc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ ε > 0, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1,
      |u - t| < ε → |w - t| < ε → (φ u + φ w) / 2 ≤ φ ((u + w) / 2)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ t := by
  intro t0 ht0
  by_contra hneg
  push Not at hneg
  obtain ⟨tm, htm, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 zero_le_one) hc
  set m := φ tm with hm
  have hmt0 : m ≤ φ t0 := hmin ht0
  have hmneg : m < 0 := lt_of_le_of_lt hmt0 hneg
  set S : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ φ ⁻¹' {m} with hS
  have hSclosed : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hSne : S.Nonempty := ⟨tm, htm, rfl⟩
  have hSbdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
  have ht1 : sInf S ∈ S := hSclosed.csInf_mem hSne hSbdd
  set t1 := sInf S with ht1def
  obtain ⟨⟨ht1a, ht1b⟩, ht1m⟩ := ht1
  have hφt1 : φ t1 = m := ht1m
  have ht1ne0 : t1 ≠ 0 := by
    intro h
    rw [h, h0] at hφt1
    linarith
  have ht1ne1 : t1 ≠ 1 := by
    intro h
    rw [h, h1] at hφt1
    linarith
  have ht1pos : 0 < t1 := lt_of_le_of_ne ht1a (Ne.symm ht1ne0)
  have ht1lt : t1 < 1 := lt_of_le_of_ne ht1b ht1ne1
  obtain ⟨ε, hε, hloc1⟩ := hloc t1 ⟨ht1a, ht1b⟩
  set δ := min (ε / 2) (min (t1 / 2) ((1 - t1) / 2)) with hδ
  have hδpos : 0 < δ := by
    apply lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hδε : δ ≤ ε / 2 := min_le_left _ _
  have hδt : δ ≤ t1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ1 : δ ≤ (1 - t1) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hu : t1 - δ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hw : t1 + δ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu' : |t1 - δ - t1| < ε := by
    rw [show t1 - δ - t1 = -δ by ring, abs_neg, abs_of_pos hδpos]
    linarith
  have hw' : |t1 + δ - t1| < ε := by
    rw [show t1 + δ - t1 = δ by ring, abs_of_pos hδpos]
    linarith
  have key := hloc1 (t1 - δ) hu (t1 + δ) hw hu' hw'
  rw [show (t1 - δ + (t1 + δ)) / 2 = t1 by ring, hφt1] at key
  have hmu : m ≤ φ (t1 - δ) := hmin hu
  have hmw : m ≤ φ (t1 + δ) := hmin hw
  have heq : φ (t1 - δ) = m := by linarith
  have hmemS : t1 - δ ∈ S := ⟨hu, heq⟩
  have hle : t1 ≤ t1 - δ := csInf_le hSbdd hmemS
  linarith

/-- A local geodesic is continuous on `[0,1]`. -/
theorem mo389433_continuousOn {X : Type*} [MetricSpace X] (γ : ℝ → X) (L : ℝ)
    (hγ : IsLocalGeodesic γ L) : ContinuousOn γ (Set.Icc 0 1) := by
  intro t ht
  obtain ⟨ε, hε, hloc⟩ := hγ t ht
  rw [Metric.continuousWithinAt_iff]
  intro e he
  refine ⟨min ε (e / (|L| + 1)), lt_min hε (div_pos he (by positivity)), ?_⟩
  intro s hs hst
  rw [Real.dist_eq] at hst
  have h1 : |s - t| < ε := lt_of_lt_of_le hst (min_le_left _ _)
  have h2 : |s - t| < e / (|L| + 1) := lt_of_lt_of_le hst (min_le_right _ _)
  have htt : |t - t| < ε := by simp [hε]
  rw [hloc s hs t ht h1 htt]
  have hL : L * |s - t| ≤ |L| * |s - t| :=
    mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg _)
  have h3 : |L| * |s - t| ≤ (|L| + 1) * |s - t| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have h4 : (|L| + 1) * |s - t| < e := by
    rw [lt_div_iff₀ (by positivity)] at h2
    linarith
  linarith

/-- A convex combination of two points of `[0,1]` that are `ε`-close to `t` is again such a point. -/
theorem mo389433_comb (t ε u w s : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hut : |u - t| < ε) (hwt : |w - t| < ε) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    u + s * (w - u) ∈ Set.Icc (0 : ℝ) 1 ∧ |u + s * (w - u) - t| < ε := by
  obtain ⟨hu0, hu1⟩ := hu
  obtain ⟨hw0, hw1⟩ := hw
  obtain ⟨hs0, hs1⟩ := hs
  rw [abs_lt] at hut hwt ⊢
  obtain ⟨hut1, hut2⟩ := hut
  obtain ⟨hwt1, hwt2⟩ := hwt
  have e1 : u + s * (w - u) = (1 - s) * u + s * w := by ring
  have hs1' : 0 ≤ 1 - s := by linarith
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [e1]; nlinarith [mul_nonneg hs1' hu0, mul_nonneg hs0 hw0]
  · rw [e1]; nlinarith [mul_nonneg hs1' (sub_nonneg.2 hu1), mul_nonneg hs0 (sub_nonneg.2 hw1)]
  · rcases eq_or_lt_of_le hs0 with h | h
    · rw [← h]; linarith
    · nlinarith [mul_pos h (show 0 < w - t + ε by linarith),
        mul_nonneg hs1' (show 0 ≤ u - t + ε by linarith)]
  · rcases eq_or_lt_of_le hs0 with h | h
    · rw [← h]; linarith
    · nlinarith [mul_pos h (show 0 < ε - (w - t) by linarith),
        mul_nonneg hs1' (show 0 ≤ ε - (u - t) by linarith)]

theorem OMA.solution : type_of% @OMA.S_mo_389433.main := by
  intro X _ C hsc γ L hγ x t ht
  set f : ℝ → ℝ := fun s => dist x (γ s) ^ 2 with hf
  set φ : ℝ → ℝ := fun s => f s - C * L ^ 2 * s ^ 2 - ((1 - s) * f 0 + s * (f 1 - C * L ^ 2))
    with hφ
  have hγc := mo389433_continuousOn γ L hγ
  have hfc : ContinuousOn f (Set.Icc 0 1) :=
    (continuous_dist.comp_continuousOn (continuousOn_const.prodMk hγc)).pow 2
  have hφc : ContinuousOn φ (Set.Icc 0 1) := by
    apply ContinuousOn.sub
    · apply ContinuousOn.sub hfc
      exact continuousOn_const.mul (continuousOn_id.pow 2)
    · apply ContinuousOn.add
      · exact (continuousOn_const.sub continuousOn_id).mul continuousOn_const
      · exact continuousOn_id.mul continuousOn_const
  have hφ0 : φ 0 = 0 := by simp [hφ]
  have hφ1 : φ 1 = 0 := by simp [hφ]
  have hloc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ ε > 0, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ w ∈ Set.Icc (0 : ℝ) 1, |u - t| < ε → |w - t| < ε →
        (φ u + φ w) / 2 ≤ φ ((u + w) / 2) := by
    intro t ht
    obtain ⟨ε, hε, hγloc⟩ := hγ t ht
    refine ⟨ε, hε, ?_⟩
    intro u hu w hw hut hwt
    set σ : ℝ → X := fun s => γ (u + s * (w - u)) with hσ
    have hσ0 : σ 0 = γ u := by simp [hσ]
    have hσ1 : σ 1 = γ w := by simp [hσ]
    have hσhalf : σ (1 / 2) = γ ((u + w) / 2) := by
      simp only [hσ]
      congr 1
      ring
    have hσmin : IsMinGeodesic σ := by
      intro s hs s' hs'
      obtain ⟨hs1, hs2⟩ := mo389433_comb t ε u w s hu hw hut hwt hs
      obtain ⟨hs1', hs2'⟩ := mo389433_comb t ε u w s' hu hw hut hwt hs'
      rw [hσ0, hσ1]
      simp only [hσ]
      rw [hγloc _ hs1 _ hs1' hs2 hs2', hγloc u hu w hw hut hwt]
      rw [show u + s * (w - u) - (u + s' * (w - u)) = (s - s') * (w - u) by ring, abs_mul,
        show u - w = -(w - u) by ring, abs_neg]
      ring
    have hmain := hsc x σ hσmin (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [hσ0, hσ1, hσhalf, hγloc u hu w hw hut hwt, mul_pow, sq_abs] at hmain
    have hfu : f u = dist x (γ u) ^ 2 := rfl
    have hfw : f w = dist x (γ w) ^ 2 := rfl
    have hfm : f ((u + w) / 2) = dist x (γ ((u + w) / 2)) ^ 2 := rfl
    simp only [hφ]
    rw [hfu, hfw, hfm]
    have hlin : (dist x (γ u) ^ 2 - C * L ^ 2 * u ^ 2 - ((1 - u) * f 0 + u * (f 1 - C * L ^ 2)) +
        (dist x (γ w) ^ 2 - C * L ^ 2 * w ^ 2 - ((1 - w) * f 0 + w * (f 1 - C * L ^ 2)))) / 2 -
        (dist x (γ ((u + w) / 2)) ^ 2 - C * L ^ 2 * ((u + w) / 2) ^ 2 -
          ((1 - (u + w) / 2) * f 0 + (u + w) / 2 * (f 1 - C * L ^ 2)))
        = ((1 - 1 / 2) * dist x (γ u) ^ 2 + 1 / 2 * dist x (γ w) ^ 2 -
            C * (1 / 2) * (1 - 1 / 2) * (L ^ 2 * (u - w) ^ 2)) -
          dist x (γ ((u + w) / 2)) ^ 2 := by ring
    linarith
  have hnn := mo389433_nonneg_of_local φ hφc hφ0 hφ1 hloc t ht
  simp only [hφ] at hnn
  have hf0 : f 0 = dist x (γ 0) ^ 2 := rfl
  have hf1 : f 1 = dist x (γ 1) ^ 2 := rfl
  have hft : f t = dist x (γ t) ^ 2 := rfl
  rw [hf0, hf1, hft] at hnn
  nlinarith [hnn]
