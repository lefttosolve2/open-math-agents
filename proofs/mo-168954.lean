import OMAStatements.S_mo_168954

namespace OMA.S_mo_168954

private abbrev Amb := ℝ × ℝ × (ℕ →ᵇ ℝ)

private noncomputable def bump (n : ℕ) (c : ℝ) : ℕ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun k => if k = n then c else 0, continuous_of_discreteTopology⟩
    (2 * |c|) fun x y => by
      dsimp only [ContinuousMap.coe_mk]
      rw [Real.dist_eq]
      split_ifs <;> simp <;> linarith [abs_nonneg c]

private lemma bump_apply (n : ℕ) (c : ℝ) (k : ℕ) :
    bump n c k = if k = n then c else 0 := rfl

private lemma bump_zero (n : ℕ) : bump n 0 = 0 := by
  ext k; simp [bump_apply]

private lemma dist_bump_self (n : ℕ) (c₁ c₂ : ℝ) :
    dist (bump n c₁) (bump n c₂) = |c₁ - c₂| := by
  apply le_antisymm
  · rw [BoundedContinuousFunction.dist_le (abs_nonneg _)]
    intro k
    by_cases hk : k = n
    · subst hk; simp [bump_apply, Real.dist_eq]
    · simp [bump_apply, hk]
  · simpa [bump_apply, Real.dist_eq] using
      BoundedContinuousFunction.dist_coe_le_dist (f := bump n c₁) (g := bump n c₂) n

private lemma dist_bump_zero (n : ℕ) (c : ℝ) :
    dist (bump n c) 0 = |c| := by
  rw [← bump_zero n, dist_bump_self, sub_zero]

private lemma dist_bump_ne {n m : ℕ} (hnm : n ≠ m) (c₁ c₂ : ℝ) :
    dist (bump n c₁) (bump m c₂) = max |c₁| |c₂| := by
  apply le_antisymm
  · rw [BoundedContinuousFunction.dist_le (le_max_of_le_left (abs_nonneg _))]
    intro k
    by_cases hkn : k = n
    · subst hkn; simp [bump_apply, hnm, Real.dist_eq]
    · by_cases hkm : k = m
      · subst hkm; simp [bump_apply, hkn, Real.dist_eq]
      · simp [bump_apply, hkn, hkm]
  · refine max_le ?_ ?_
    · simpa [bump_apply, hnm, Real.dist_eq] using
        BoundedContinuousFunction.dist_coe_le_dist (f := bump n c₁) (g := bump m c₂) n
    · simpa [bump_apply, Ne.symm hnm, Real.dist_eq] using
        BoundedContinuousFunction.dist_coe_le_dist (f := bump n c₁) (g := bump m c₂) m

private lemma continuous_bump (n : ℕ) : Continuous (bump n) := by
  rw [Metric.continuous_iff]
  intro c ε hε
  exact ⟨ε, hε, fun c' hc' => by rwa [dist_bump_self, ← Real.dist_eq]⟩

private noncomputable def leftPt (n : ℕ) : ℝ := 1 / (2 * (n : ℝ) + 3)

private noncomputable def rightPt (n : ℕ) : ℝ := 1 / (2 * (n : ℝ) + 2)

private lemma leftPt_pos (n : ℕ) : 0 < leftPt n := by
  unfold leftPt; positivity

private lemma leftPt_lt_rightPt (n : ℕ) : leftPt n < rightPt n := by
  unfold leftPt rightPt
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

private lemma rightPt_le_half (n : ℕ) : rightPt n ≤ 1 / 2 := by
  unfold rightPt
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma rightPt_lt_leftPt_of_lt {m n : ℕ} (hmn : m < n) : rightPt n < leftPt m := by
  unfold leftPt rightPt
  have h1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

private noncomputable def topArc (t : ℝ) : Amb := (t, 0, 0)

private noncomputable def botArc (t : ℝ) : Amb := (t, -min t (1 - t), 0)

private noncomputable def archPt (n : ℕ) (s : ℝ) : Amb :=
  (leftPt n + s * (rightPt n - leftPt n), 0, bump n (min s (1 - s)))

private lemma continuous_topArc : Continuous topArc :=
  continuous_id.prodMk (continuous_const.prodMk continuous_const)

private lemma continuous_botArc : Continuous botArc :=
  continuous_id.prodMk
    ((continuous_id.min (continuous_const.sub continuous_id)).neg.prodMk continuous_const)

private lemma continuous_archPt (n : ℕ) : Continuous (archPt n) :=
  (continuous_const.add (continuous_id.mul continuous_const)).prodMk
    (continuous_const.prodMk
      ((continuous_bump n).comp (continuous_id.min (continuous_const.sub continuous_id))))

private def SpaceSet : Set Amb :=
  (topArc '' Set.Icc 0 1) ∪ (botArc '' Set.Icc 0 1) ∪ ⋃ n : ℕ, archPt n '' Set.Icc 0 1

private abbrev Space := {p : Amb // p ∈ SpaceSet}

private lemma topArc_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : topArc t ∈ SpaceSet :=
  Or.inl (Or.inl ⟨t, ht, rfl⟩)

private lemma botArc_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : botArc t ∈ SpaceSet :=
  Or.inl (Or.inr ⟨t, ht, rfl⟩)

private lemma archPt_mem (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : archPt n s ∈ SpaceSet :=
  Or.inr (Set.mem_iUnion.mpr ⟨n, s, hs, rfl⟩)

private lemma botArc_zero : botArc 0 = topArc 0 := by simp [botArc, topArc]

private lemma botArc_one : botArc 1 = topArc 1 := by simp [botArc, topArc]

private lemma archPt_zero (n : ℕ) : archPt n 0 = topArc (leftPt n) := by
  simp [archPt, topArc, bump_zero]

private lemma archPt_one (n : ℕ) : archPt n 1 = topArc (rightPt n) := by
  simp [archPt, topArc, bump_zero]

private lemma dist_amb_lt {p q : Amb} {r : ℝ} :
    dist p q < r ↔ |p.1 - q.1| < r ∧ |p.2.1 - q.2.1| < r ∧ dist p.2.2 q.2.2 < r := by
  simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq]

private def Joinable (S : Set Space) (p q : Space) : Prop :=
  ∃ T ⊆ S, IsPreconnected T ∧ p ∈ T ∧ q ∈ T

private lemma joinable_refl {S : Set Space} {p : Space} (hp : p ∈ S) : Joinable S p p :=
  ⟨{p}, Set.singleton_subset_iff.mpr hp, isPreconnected_singleton, rfl, rfl⟩

private lemma joinable_symm {S : Set Space} {p q : Space} (h : Joinable S p q) :
    Joinable S q p := by
  obtain ⟨T, hsub, hpc, hp, hq⟩ := h
  exact ⟨T, hsub, hpc, hq, hp⟩

private lemma joinable_trans {S : Set Space} {p q r : Space}
    (h1 : Joinable S p q) (h2 : Joinable S q r) : Joinable S p r := by
  obtain ⟨T1, hsub1, hpc1, hp1, hq1⟩ := h1
  obtain ⟨T2, hsub2, hpc2, hq2, hr2⟩ := h2
  exact ⟨T1 ∪ T2, Set.union_subset hsub1 hsub2, hpc1.union q hq1 hq2 hpc2,
    Or.inl hp1, Or.inr hr2⟩

private lemma joinable_of_seg {S : Set Space} (f : ℝ → Amb) (hf : Continuous f)
    {u v : ℝ} (huv : u ≤ v) {p q : Space} (hp : p.1 = f u) (hq : q.1 = f v)
    (hmem : ∀ t ∈ Set.Icc u v, ∃ h : f t ∈ SpaceSet, (⟨f t, h⟩ : Space) ∈ S) :
    Joinable S p q := by
  let T : Set Space := Subtype.val ⁻¹' (f '' Set.Icc u v)
  have himg : Subtype.val '' T = f '' Set.Icc u v := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨h1, _⟩ := hmem t ht
      exact ⟨⟨f t, h1⟩, ⟨t, ht, rfl⟩, rfl⟩
  have hpc : IsPreconnected T := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, himg]
    exact isPreconnected_Icc.image f hf.continuousOn
  have hsub : T ⊆ S := by
    rintro x ⟨t, ht, hxt⟩
    obtain ⟨h1, h2⟩ := hmem t ht
    have hx : x = ⟨f t, h1⟩ := Subtype.ext hxt.symm
    rwa [hx]
  exact ⟨T, hsub, hpc, ⟨u, ⟨le_rfl, huv⟩, hp.symm⟩, ⟨v, ⟨huv, le_rfl⟩, hq.symm⟩⟩

private lemma joinable_of_seg_unordered {S : Set Space} (f : ℝ → Amb) (hf : Continuous f)
    {u v : ℝ} {p q : Space} (hp : p.1 = f u) (hq : q.1 = f v)
    (hmem : ∀ t ∈ Set.uIcc u v, ∃ h : f t ∈ SpaceSet, (⟨f t, h⟩ : Space) ∈ S) :
    Joinable S p q := by
  rcases le_total u v with huv | hvu
  · rw [Set.uIcc_of_le huv] at hmem
    exact joinable_of_seg f hf huv hp hq hmem
  · rw [Set.uIcc_of_ge hvu] at hmem
    exact joinable_symm (joinable_of_seg f hf hvu hq hp hmem)

private lemma isConnected_of_joinable {S : Set Space} {x0 : Space}
    (hx0 : x0 ∈ S) (hjoin : ∀ q ∈ S, Joinable S x0 q) : IsConnected S := by
  refine ⟨⟨x0, hx0⟩, ?_⟩
  let C : Set (Set Space) := {T | T ⊆ S ∧ IsPreconnected T ∧ x0 ∈ T}
  have hEq : S = ⋃₀ C := by
    ext y; constructor
    · intro hy; obtain ⟨T, hsub, hpc, hx0T, hyT⟩ := hjoin y hy
      exact ⟨T, ⟨hsub, hpc, hx0T⟩, hyT⟩
    · rintro ⟨T, ⟨hsub, _, _⟩, hyT⟩; exact hsub hyT
  rw [hEq]
  exact isPreconnected_sUnion x0 C (fun T hT => hT.2.2) (fun T hT => hT.2.1)

private noncomputable def pt0 : Space := ⟨topArc 0, topArc_mem ⟨le_rfl, zero_le_one⟩⟩

private noncomputable def pt1 : Space := ⟨topArc 1, topArc_mem ⟨zero_le_one, le_rfl⟩⟩

private lemma join_to_pt0_univ (q : Space) : Joinable Set.univ pt0 q := by
  rcases q.2 with (⟨t, ht, hqt⟩ | ⟨t, ht, hqt⟩) | harch
  · exact joinable_of_seg topArc continuous_topArc ht.1 rfl hqt.symm
      fun u hu => ⟨topArc_mem ⟨hu.1, le_trans hu.2 ht.2⟩, trivial⟩
  · exact joinable_of_seg botArc continuous_botArc ht.1 botArc_zero.symm hqt.symm
      fun u hu => ⟨botArc_mem ⟨hu.1, le_trans hu.2 ht.2⟩, trivial⟩
  · obtain ⟨n, s, hs, hqs⟩ := Set.mem_iUnion.mp harch
    let foot : Space := ⟨topArc (leftPt n), topArc_mem
      ⟨le_of_lt (leftPt_pos n), le_trans (le_of_lt (leftPt_lt_rightPt n))
        (le_trans (rightPt_le_half n) (by norm_num))⟩⟩
    have h1 : Joinable Set.univ pt0 foot :=
      joinable_of_seg topArc continuous_topArc (le_of_lt (leftPt_pos n)) rfl rfl
        fun u hu => ⟨topArc_mem ⟨hu.1, le_trans hu.2
          (le_trans (le_of_lt (leftPt_lt_rightPt n))
            (le_trans (rightPt_le_half n) (by norm_num)))⟩, trivial⟩
    have h2 : Joinable Set.univ foot q :=
      joinable_of_seg (archPt n) (continuous_archPt n) hs.1 (archPt_zero n).symm hqs.symm
        fun u hu => ⟨archPt_mem n ⟨hu.1, le_trans hu.2 hs.2⟩, trivial⟩
    exact joinable_trans h1 h2

private lemma space_connected : ConnectedSpace Space := by
  rw [connectedSpace_iff_univ]
  exact isConnected_of_joinable (x0 := pt0) trivial fun q _ => join_to_pt0_univ q

private lemma space_infinite : Infinite Space := by
  refine Infinite.of_injective (fun n : ℕ => (⟨topArc (leftPt n), topArc_mem
    ⟨le_of_lt (leftPt_pos n), le_trans (le_of_lt (leftPt_lt_rightPt n))
      (le_trans (rightPt_le_half n) (by norm_num))⟩⟩ : Space)) ?_
  intro m n h
  have h1 : leftPt m = leftPt n := by
    have := congrArg (fun p : Space => p.1.1) h
    simpa [topArc] using this
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := rightPt_lt_leftPt_of_lt hlt
    have := leftPt_lt_rightPt n
    linarith
  · have := rightPt_lt_leftPt_of_lt hgt
    have := leftPt_lt_rightPt m
    linarith

private lemma space_no_cut_points (x : Space) : IsConnected ({x}ᶜ : Set Space) := by
  have hjoin_top_to_bot : ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      (⟨topArc t, topArc_mem ‹_›⟩ : Space) ≠ x →
      ∀ base : Space, base ∈ ({x}ᶜ : Set Space) →
      (base = pt0 ∨ base = pt1) →
      (x.1.2.1 < 0 → False) → True := fun _ _ _ _ _ _ _ => trivial
  by_cases hx1 : x = pt1
  · subst hx1
    have hpt0_mem : pt0 ∈ ({pt1}ᶜ : Set Space) := by
      intro h; have := congrArg (fun p : Space => p.1.1) h; norm_num [pt0, pt1, topArc] at this
    refine isConnected_of_joinable hpt0_mem fun q hq => ?_
    have hq_ne : q ≠ pt1 := hq
    rcases q.2 with (⟨t, ht, hqt⟩ | ⟨t, ht, hqt⟩) | harch
    · have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h1 => hq_ne (Subtype.ext (hqt.symm.trans (by rw [h1]; rfl)))
      exact joinable_of_seg topArc continuous_topArc ht.1 rfl hqt.symm fun u hu =>
        ⟨topArc_mem ⟨hu.1, le_trans hu.2 ht.2⟩, fun h => by
          have := congrArg (fun p : Space => p.1.1) h
          simp [pt1, topArc] at this; linarith [hu.2]⟩
    · have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h1 => hq_ne (Subtype.ext (hqt.symm.trans (by rw [h1, botArc_one]; rfl)))
      exact joinable_of_seg botArc continuous_botArc ht.1 botArc_zero.symm hqt.symm fun u hu =>
        ⟨botArc_mem ⟨hu.1, le_trans hu.2 ht.2⟩, fun h => by
          have := congrArg (fun p : Space => p.1.1) h
          simp [pt1, botArc, topArc] at this; linarith [hu.2]⟩
    · obtain ⟨n, s, hs, hqs⟩ := Set.mem_iUnion.mp harch
      let foot : Space := ⟨topArc (leftPt n), topArc_mem
        ⟨le_of_lt (leftPt_pos n), le_trans (le_of_lt (leftPt_lt_rightPt n))
          (le_trans (rightPt_le_half n) (by norm_num))⟩⟩
      have hfoot_lt : leftPt n < 1 := lt_of_lt_of_le (leftPt_lt_rightPt n)
        (le_trans (rightPt_le_half n) (by norm_num))
      have h1 : Joinable ({pt1}ᶜ : Set Space) pt0 foot :=
        joinable_of_seg topArc continuous_topArc (le_of_lt (leftPt_pos n)) rfl rfl fun u hu =>
          ⟨topArc_mem ⟨hu.1, le_of_lt (lt_of_le_of_lt hu.2 hfoot_lt)⟩, fun h => by
            have := congrArg (fun p : Space => p.1.1) h
            simp [pt1, topArc] at this; linarith [hu.2]⟩
      have h2 : Joinable ({pt1}ᶜ : Set Space) foot q :=
        joinable_of_seg (archPt n) (continuous_archPt n) hs.1 (archPt_zero n).symm hqs.symm
          fun u hu => ⟨archPt_mem n ⟨hu.1, le_trans hu.2 hs.2⟩, fun h => by
            have := congrArg (fun p : Space => p.1.1) h
            simp [pt1, archPt, topArc] at this
            have hle : leftPt n + u * (rightPt n - leftPt n) ≤ rightPt n := by
              nlinarith [leftPt_lt_rightPt n, hu.1, hu.2, hs.2]
            linarith [rightPt_le_half n]⟩
      exact joinable_trans h1 h2
  · have hpt1_mem : pt1 ∈ ({x}ᶜ : Set Space) := fun h => hx1 h.symm
    refine isConnected_of_joinable hpt1_mem fun q hq => ?_
    have hq_ne : q ≠ x := hq
    -- First show pt0 is joinable to pt1 in {x}ᶜ whenever x ≠ pt0
    have hpt0_join : x ≠ pt0 → Joinable ({x}ᶜ : Set Space) pt1 pt0 := fun hx0 => by
      by_cases hxbot : x.1.2.1 < 0
      · -- x is on botArc interior, so topArc connects pt0 and pt1 avoiding x!
        exact joinable_symm (joinable_of_seg topArc continuous_topArc zero_le_one rfl rfl
          fun u hu => ⟨topArc_mem hu, fun h => by
            have := congrArg (fun p : Space => p.1.2.1) h
            simp [topArc] at this; linarith⟩)
      · -- x is not on botArc interior (and x ≠ pt0, pt1), so botArc connects pt0 and pt1 avoiding x!
        exact joinable_symm (joinable_of_seg botArc continuous_botArc zero_le_one
          botArc_zero.symm botArc_one.symm fun u hu =>
          ⟨botArc_mem hu, fun h => by
            rcases eq_or_lt_of_le hu.1 with rfl | hu0
            · exact hx0 (by rw [← h]; exact Subtype.ext botArc_zero)
            · rcases eq_or_lt_of_le hu.2 with rfl | hu1
              · exact hx1 (by rw [← h]; exact Subtype.ext botArc_one)
              · have := congrArg (fun p : Space => p.1.2.1) h
                simp [botArc] at this
                have hmin : 0 < min u (1 - u) := lt_min hu0 (by linarith)
                linarith⟩)
    -- Helper: any topArc t (t ∈ [0, 1]) ≠ x joins to pt1 in {x}ᶜ!
    have htop_join : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
        (⟨topArc t, topArc_mem ht⟩ : Space) ≠ x →
        Joinable ({x}ᶜ : Set Space) pt1 ⟨topArc t, topArc_mem ht⟩ := by
      intro t ht hne
      by_cases hxt : x.1.2.1 = 0 ∧ x.1.2.2 = 0 ∧ t < x.1.1
      · -- x is on topArc strictly to the right of t, so go left from t to pt0, then to pt1!
        have hx0 : x ≠ pt0 := by
          intro h; rw [h] at hxt; simp [pt0, topArc] at hxt; linarith [ht.1]
        have hseg : Joinable ({x}ᶜ : Set Space) pt0 ⟨topArc t, topArc_mem ht⟩ :=
          joinable_of_seg topArc continuous_topArc ht.1 rfl rfl fun u hu =>
            ⟨topArc_mem ⟨hu.1, le_trans hu.2 ht.2⟩, fun h => by
              have := congrArg (fun p : Space => p.1.1) h
              simp [topArc] at this; linarith [hu.2, hxt.2.2]⟩
        exact joinable_trans (hpt0_join hx0) hseg
      · -- Go right from t to pt1 along topArc!
        refine joinable_symm (joinable_of_seg topArc continuous_topArc ht.2 rfl rfl fun u hu =>
          ⟨topArc_mem ⟨le_trans ht.1 hu.1, hu.2⟩, fun h => ?_⟩)
        have h1 : u = x.1.1 := by simpa [topArc] using congrArg (fun p : Space => p.1.1) h
        have h2 : (0 : ℝ) = x.1.2.1 := by simpa [topArc] using congrArg (fun p : Space => p.1.2.1) h
        have h3 : (0 : ℕ →ᵇ ℝ) = x.1.2.2 := by simpa [topArc] using congrArg (fun p : Space => p.1.2.2) h
        rcases eq_or_lt_of_le hu.1 with rfl | hlt
        · exact hne h
        · exact hxt ⟨h2.symm, h3.symm, h1 ▸ hlt⟩
    rcases q.2 with (⟨t, ht, hqt⟩ | ⟨t, ht, hqt⟩) | harch
    · have hq_eq : q = ⟨topArc t, topArc_mem ht⟩ := Subtype.ext hqt.symm
      rw [hq_eq]
      exact htop_join t ht (hq_eq ▸ hq_ne)
    · -- q is on botArc
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · have hq_eq : q = pt0 := Subtype.ext (hqt.symm.trans botArc_zero)
        rw [hq_eq]
        exact hpt0_join (fun hx0 => hq_ne (hq_eq.trans hx0.symm))
      · rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · have hq_eq : q = pt1 := Subtype.ext (hqt.symm.trans botArc_one)
          rw [hq_eq]; exact joinable_refl hpt1_mem
        · by_cases hxb : x.1.2.1 < 0 ∧ t < x.1.1
          · -- go left along botArc to pt0, then to pt1
            have hx0 : x ≠ pt0 := fun h => by
              rw [h] at hxb; simp [pt0, topArc] at hxb
            have hseg : Joinable ({x}ᶜ : Set Space) pt0 q :=
              joinable_of_seg botArc continuous_botArc ht.1 botArc_zero.symm hqt.symm fun u hu =>
                ⟨botArc_mem ⟨hu.1, le_trans hu.2 ht.2⟩, fun h => by
                  have h1 : u = x.1.1 := by simpa [botArc] using congrArg (fun p : Space => p.1.1) h
                  linarith [hu.2, hxb.2]⟩
            exact joinable_trans (hpt0_join hx0) hseg
          · -- go right along botArc to pt1
            refine joinable_symm (joinable_of_seg botArc continuous_botArc ht.2 hqt.symm
              botArc_one.symm fun u hu =>
              ⟨botArc_mem ⟨le_trans ht.1 hu.1, hu.2⟩, fun h => ?_⟩)
            rcases eq_or_lt_of_le hu.1 with rfl | hlt
            · exact hq_ne (by rw [← h]; exact Subtype.ext hqt.symm)
            · rcases eq_or_lt_of_le hu.2 with rfl | hu1
              · exact hx1 (by rw [← h]; exact Subtype.ext botArc_one)
              · have h1 : u = x.1.1 := by simpa [botArc] using congrArg (fun p : Space => p.1.1) h
                have h2 : -min u (1 - u) = x.1.2.1 := by
                  simpa [botArc] using congrArg (fun p : Space => p.1.2.1) h
                have hmin : 0 < min u (1 - u) := lt_min (lt_trans ht0 hlt) (by linarith)
                exact hxb ⟨by linarith, h1 ▸ hlt⟩
    · -- q is on archPt n
      obtain ⟨n, s, hs, hqs⟩ := Set.mem_iUnion.mp harch
      let footL : Space := ⟨topArc (leftPt n), topArc_mem
        ⟨le_of_lt (leftPt_pos n), le_trans (le_of_lt (leftPt_lt_rightPt n))
          (le_trans (rightPt_le_half n) (by norm_num))⟩⟩
      let footR : Space := ⟨topArc (rightPt n), topArc_mem
        ⟨le_of_lt (lt_trans (leftPt_pos n) (leftPt_lt_rightPt n)),
          le_trans (rightPt_le_half n) (by norm_num)⟩⟩
      have hfoot_ne : footL ≠ footR := fun h => by
        have := congrArg (fun p : Space => p.1.1) h
        simp [footL, footR, topArc] at this
        linarith [leftPt_lt_rightPt n]
      -- If x is on archPt n with s' ≤ s (or x = footL), walk right to footR; else walk left to footL!
      by_cases hright : x.1.1 ≥ q.1.1 ∧ x ≠ footL
      · -- Wait: walk left along archPt n to footL!
        have hseg : Joinable ({x}ᶜ : Set Space) footL q :=
          joinable_of_seg (archPt n) (continuous_archPt n) hs.1 (archPt_zero n).symm hqs.symm
            fun u hu => ⟨archPt_mem n ⟨hu.1, le_trans hu.2 hs.2⟩, fun h => by
              rcases eq_or_lt_of_le hu.2 with rfl | hlt
              · exact hq_ne (by rw [← h]; exact Subtype.ext hqs.symm)
              · have h1 : leftPt n + u * (rightPt n - leftPt n) = x.1.1 := by
                  simpa [archPt] using congrArg (fun p : Space => p.1.1) h
                have hq1 : q.1.1 = leftPt n + s * (rightPt n - leftPt n) := by
                  rw [← hqs]; rfl
                have hdiff : 0 < rightPt n - leftPt n := sub_pos.mpr (leftPt_lt_rightPt n)
                nlinarith [hright.1]⟩
        exact joinable_trans (htop_join (leftPt n) _ (Ne.symm hright.2)) hseg
      · -- Walk right along archPt n to footR!
        have hxR : x ≠ footR := by
          intro hxR
          apply hright
          refine ⟨?_, fun hxL => hfoot_ne (hxL.symm.trans hxR)⟩
          rw [hxR, ← hqs]
          dsimp only [footR, topArc, archPt]
          nlinarith [leftPt_lt_rightPt n, hs.2]
        have hxlt : x.1.1 < q.1.1 ∨ x = footL := by
          by_contra hnot
          push Not at hnot
          exact hright ⟨hnot.1, hnot.2⟩
        have hseg : Joinable ({x}ᶜ : Set Space) q footR :=
          joinable_of_seg (archPt n) (continuous_archPt n) hs.2 hqs.symm (archPt_one n).symm
            fun u hu => ⟨archPt_mem n ⟨le_trans hs.1 hu.1, hu.2⟩, fun h => by
              rcases eq_or_lt_of_le hu.1 with rfl | hlt
              · exact hq_ne (by rw [← h]; exact Subtype.ext hqs.symm)
              · have h1 : leftPt n + u * (rightPt n - leftPt n) = x.1.1 := by
                  simpa [archPt] using congrArg (fun p : Space => p.1.1) h
                have hq1 : q.1.1 = leftPt n + s * (rightPt n - leftPt n) := by
                  rw [← hqs]; rfl
                have hdiff : 0 < rightPt n - leftPt n := sub_pos.mpr (leftPt_lt_rightPt n)
                rcases hxlt with hxlt | hxL
                · nlinarith
                · rw [hxL] at h1
                  simp [footL, topArc] at h1
                  nlinarith [hs.1]⟩
        exact joinable_trans (htop_join (rightPt n) _ (Ne.symm hxR)) (joinable_symm hseg)

private lemma space_locally_connected : LocallyConnectedSpace Space := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro p U hU
  rw [Metric.mem_nhds_iff] at hU
  obtain ⟨ε, hε, hball⟩ := hU
  have hret : ∀ (r : ℝ), 0 < r → r ≤ ε →
      (∀ q ∈ Metric.ball p r, Joinable (Metric.ball p r) p q) →
      ∃ V ⊆ U, V ∈ nhds p ∧ IsConnected V := fun r hr hre hjoin =>
    ⟨Metric.ball p r, Set.Subset.trans (Metric.ball_subset_ball hre) hball,
      Metric.ball_mem_nhds p hr, isConnected_of_joinable (Metric.mem_ball_self hr) hjoin⟩
  -- Split by where p lies in SpaceSet!
  -- Case 1: p = pt0
  by_cases hp0 : p = pt0
  · subst hp0
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / min ε (1 / 4))
    let r : ℝ := (rightPt (N + 1) + leftPt N) / 2
    have hlt_gap1 : rightPt (N + 1) < r := by
      dsimp only [r]; linarith [rightPt_lt_leftPt_of_lt (Nat.lt_succ_self N)]
    have hlt_gap2 : r < leftPt N := by
      dsimp only [r]; linarith [rightPt_lt_leftPt_of_lt (Nat.lt_succ_self N)]
    have hr_pos : 0 < r := lt_trans (lt_trans (leftPt_pos (N + 1)) (leftPt_lt_rightPt (N + 1))) hlt_gap1
    have hmin_pos : 0 < min ε (1 / 4) := lt_min hε (by norm_num)
    have hleft_lt : leftPt N < min ε (1 / 4) := by
      unfold leftPt
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < (N : ℝ) * min ε (1 / 4) := by
        have := (div_lt_iff₀ hmin_pos).mp hN
        linarith
      nlinarith [hmin_pos]
    have hr_le_eps : r ≤ ε := le_of_lt (lt_of_lt_of_le (lt_trans hlt_gap2 hleft_lt) (min_le_left _ _))
    have hr_lt_quarter : r < 1 / 4 := lt_of_lt_of_le (lt_trans hlt_gap2 hleft_lt) (min_le_right _ _)
    refine hret r hr_pos hr_le_eps fun q hq => ?_
    rw [Metric.mem_ball, Subtype.dist_eq, dist_comm, dist_amb_lt] at hq
    simp only [pt0, topArc, sub_zero, dist_zero_left] at hq
    rcases q.2 with (⟨t, ht, hqt⟩ | ⟨t, ht, hqt⟩) | harch
    · have ht_lt : t < r := by
        have := hq.1; rw [← hqt] at this; simp [topArc, abs_of_nonneg ht.1] at this; exact this
      exact joinable_of_seg topArc continuous_topArc ht.1 rfl hqt.symm fun u hu =>
        ⟨topArc_mem ⟨hu.1, le_trans hu.2 ht.2⟩, by
          rw [Metric.mem_ball, Subtype.dist_eq, dist_comm, dist_amb_lt]
          simp [pt0, topArc, abs_of_nonneg hu.1, hr_pos]
          linarith [hu.2]⟩
    · have ht_lt : t < r := by
        have := hq.1; rw [← hqt] at this; simp [botArc, abs_of_nonneg ht.1] at this; exact this
      exact joinable_of_seg botArc continuous_botArc ht.1 botArc_zero.symm hqt.symm fun u hu =>
        ⟨botArc_mem ⟨hu.1, le_trans hu.2 ht.2⟩, by
          rw [Metric.mem_ball, Subtype.dist_eq, dist_comm, dist_amb_lt]
          simp only [pt0, topArc, botArc, sub_zero, abs_neg, dist_self, hr_pos, and_true]
          have hu_lt : u < r := lt_of_le_of_lt hu.2 ht_lt
          have hmin_eq : min u (1 - u) = u := min_eq_left (by linarith)
          rw [hmin_eq, abs_of_nonneg hu.1]
          exact ⟨hu_lt, hu_lt⟩⟩
    · obtain ⟨k, s, hs, hqs⟩ := Set.mem_iUnion.mp harch
      have hkx : leftPt k + s * (rightPt k - leftPt k) < r := by
        have := hq.1; rw [← hqs] at this
        have hnn : 0 ≤ leftPt k + s * (rightPt k - leftPt k) := by
          nlinarith [leftPt_pos k, leftPt_lt_rightPt k, hs.1]
        simpa [archPt, abs_of_nonneg hnn] using this
      have hk_ge : N + 1 ≤ k := by
        by_contra hlt
        push Not at hlt
        have hle : k ≤ N := Nat.lt_succ_iff.mp hlt
        have hlk : leftPt N ≤ leftPt k := by
          unfold leftPt
          have : (k : ℝ) ≤ N := by exact_mod_cast hle
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        have : leftPt k ≤ leftPt k + s * (rightPt k - leftPt k) := by
          nlinarith [leftPt_lt_rightPt k, hs.1]
        linarith
      have hbk_lt : rightPt k < r := by
        have hle : rightPt k ≤ rightPt (N + 1) := by
          unfold rightPt
          have : (N + 1 : ℝ) ≤ k := by exact_mod_cast hk_ge
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      have hkz : min s (1 - s) < r := by
        have := hq.2.2; rw [← hqs] at this
        simp only [archPt, dist_comm (0 : ℕ →ᵇ ℝ), dist_bump_zero] at this
        have hmn : 0 ≤ min s (1 - s) := le_min hs.1 (by linarith [hs.2])
        rwa [abs_of_nonneg hmn] at this
      by_cases hs_half : s ≤ 1 / 2
      · let foot : Space := ⟨topArc (leftPt k), topArc_mem
          ⟨le_of_lt (leftPt_pos k), le_trans (le_of_lt (leftPt_lt_rightPt k))
            (le_trans (rightPt_le_half k) (by norm_num))⟩⟩
        have hfoot_lt : leftPt k < r := lt_trans (leftPt_lt_rightPt k) hbk_lt
        have h1 : Joinable (Metric.ball pt0 r) pt0 foot :=
          joinable_of_seg topArc continuous_topArc (le_of_lt (leftPt_pos k)) rfl rfl fun u hu =>
            ⟨topArc_mem ⟨hu.1, le_trans hu.2 (le_trans (le_of_lt (leftPt_lt_rightPt k))
              (le_trans (rightPt_le_half k) (by norm_num)))⟩, by
              rw [Metric.mem_ball, Subtype.dist_eq, dist_comm, dist_amb_lt]
              simp [pt0, topArc, abs_of_nonneg hu.1, hr_pos]; linarith [hu.2]⟩
        have h2 : Joinable (Metric.ball pt0 r) foot q :=
          joinable_of_seg (archPt k) (continuous_archPt k) hs.1 (archPt_zero k).symm hqs.symm
            fun u hu => ⟨archPt_mem k ⟨hu.1, le_trans hu.2 hs.2⟩, by
              rw [Metric.mem_ball, Subtype.dist_eq, dist_comm, dist_amb_lt]
              simp only [pt0, topArc, archPt, sub_zero, abs_zero, hr_pos, true_and,
                dist_comm (0 : ℕ →ᵇ ℝ), dist_bump_zero]
              have hnn1 : 0 ≤ leftPt k + u * (rightPt k - leftPt k) := by
                nlinarith [leftPt_pos k, leftPt_lt_rightPt k, hu.1]
              have hle1 : leftPt k + u * (rightPt k - leftPt k) ≤ rightPt k := by
                nlinarith [leftPt_lt_rightPt k, hu.2, hs.2]
              have hmn : 0 ≤ min u (1 - u) := le_min hu.1 (by linarith [hu.2, hs.2])
              have hms : min s (1 - s) = s := min_eq_left (by linarith)
              have hmu : min u (1 - u) = u := min_eq_left (by linarith [hu.2])
              rw [abs_of_nonneg hnn1, abs_of_nonneg hmn, hmu]
              exact ⟨lt_of_le_of_lt hle1 hbk_lt, lt_of_le_of_lt hu.2 (hms ▸ hkz)⟩⟩
        exact joinable_trans h1 h2
      · let foot : Space := ⟨topArc (rightPt k), topArc_mem
          ⟨le_of_lt (lt_trans (leftPt_pos k) (leftPt_lt_rightPt k)),
            le_trans (rightPt_le_half k) (by norm_num)⟩⟩
        have h1 : Joinable (Metric.ball pt0 r) pt0 foot :=
          joinable_of_seg topArc continuous_topArc
            (le_of_lt (lt_trans (leftPt_pos k) (leftPt_lt_rightPt k))) rfl rfl fun u hu =>
            ⟨topArc_mem ⟨hu.1, le_trans hu.2 (le_trans (rightPt_le_half k) (by norm_num))⟩, by
              rw [Metric.mem_ball, Subtype.dist_eq, dist_comm, dist_amb_lt]
              simp [pt0, topArc, abs_of_nonneg hu.1, hr_pos]; linarith [hu.2]⟩
        have h2 : Joinable (Metric.ball pt0 r) q foot :=
          joinable_of_seg (archPt k) (continuous_archPt k) hs.2 hqs.symm (archPt_one k).symm
            fun u hu => ⟨archPt_mem k ⟨le_trans hs.1 hu.1, hu.2⟩, by
              rw [Metric.mem_ball, Subtype.dist_eq, dist_comm, dist_amb_lt]
              simp only [pt0, topArc, archPt, sub_zero, abs_zero, hr_pos, true_and,
                dist_comm (0 : ℕ →ᵇ ℝ), dist_bump_zero]
              have hnn1 : 0 ≤ leftPt k + u * (rightPt k - leftPt k) := by
                nlinarith [leftPt_pos k, leftPt_lt_rightPt k, hs.1, hu.1]
              have hle1 : leftPt k + u * (rightPt k - leftPt k) ≤ rightPt k := by
                nlinarith [leftPt_lt_rightPt k, hu.2]
              have hmn : 0 ≤ min u (1 - u) := le_min (le_trans hs.1 hu.1) (by linarith [hu.2])
              have hms : min s (1 - s) = 1 - s := min_eq_right (by linarith)
              have hmu : min u (1 - u) = 1 - u := min_eq_right (by linarith [hu.1])
              rw [abs_of_nonneg hnn1, abs_of_nonneg hmn, hmu]
              exact ⟨lt_of_le_of_lt hle1 hbk_lt, by linarith [hu.1, hms ▸ hkz]⟩⟩
        exact joinable_trans h1 (joinable_symm h2)
  -- Case 2: p = pt1
  by_cases hp1 : p = pt1
  · subst hp1
    let r : ℝ := min ε (1 / 4)
    have hr_pos : 0 < r := lt_min hε (by norm_num)
    refine hret r hr_pos (min_le_left _ _) fun q hq => ?_
    rw [Metric.mem_ball, Subtype.dist_eq, dist_comm, dist_amb_lt] at hq
    have hr_le : r ≤ 1 / 4 := min_le_right _ _
    rcases q.2 with (⟨t, ht, hqt⟩ | ⟨t, ht, hqt⟩) | harch
    · have h1t : 1 - t < r := by
        have := hq.1; rw [← hqt] at this
        simp only [pt1, topArc, abs_of_nonneg (sub_nonneg.mpr ht.2)] at this
        exact this
      exact joinable_symm (joinable_of_seg topArc continuous_topArc ht.2 hqt.symm rfl fun u hu =>
        ⟨topArc_mem ⟨le_trans ht.1 hu.1, hu.2⟩, by
          rw [Metric.mem_ball, Subtype.dist_eq, dist_comm, dist_amb_lt]
          simp only [pt1, topArc, sub_self, abs_zero, dist_self, hr_pos, and_true,
            abs_of_nonneg (sub_nonneg.mpr hu.2)]
          linarith [hu.1]⟩)
    · have h1t : 1 - t < r := by
        have := hq.1; rw [← hqt] at this
        simp only [pt1, topArc, botArc, abs_of_nonneg (sub_nonneg.mpr ht.2)] at this
        exact this
      exact joinable_symm (joinable_of_seg botArc continuous_botArc ht.2 hqt.symm botArc_one.symm
        fun u hu => ⟨botArc_mem ⟨le_trans ht.1 hu.1, hu.2⟩, by
          rw [Metric.mem_ball, Subtype.dist_eq, dist_comm, dist_amb_lt]
          simp only [pt1, topArc, botArc, zero_sub, abs_neg, dist_self, hr_pos, and_true,
            abs_of_nonneg (sub_nonneg.mpr hu.2)]
          have h1u : 1 - u < r := by linarith [hu.1]
          have hmin_eq : min u (1 - u) = 1 - u := min_eq_right (by linarith)
          rw [hmin_eq, abs_of_nonneg (sub_nonneg.mpr hu.2)]
          exact ⟨h1u, h1u⟩⟩)
    · obtain ⟨k, s, hs, hqs⟩ := Set.mem_iUnion.mp harch
      have := hq.1; rw [← hqs] at this
      simp only [pt1, topArc, archPt] at this
      have hle : leftPt k + s * (rightPt k - leftPt k) ≤ 1 / 2 := by
        nlinarith [leftPt_lt_rightPt k, rightPt_le_half k, hs.2]
      rw [abs_of_nonneg (by linarith)] at this
      linarith
  -- Case 3: p is on botArc interior (p.1.2.1 < 0)
  by_cases hpbot : p.1.2.1 < 0
  · obtain ⟨t0, ht0, hpt0⟩ : ∃ t0 ∈ Set.Ioo (0 : ℝ) 1, botArc t0 = p.1 := by
      rcases p.2 with (⟨t, _, h⟩ | ⟨t, ht, h⟩) | harch
      · rw [← h] at hpbot; simp [topArc] at hpbot
      · refine ⟨t, ⟨?_, ?_⟩, h⟩
        · exact lt_of_le_of_ne ht.1 fun h0 => by
            rw [← h, ← h0] at hpbot; simp [botArc] at hpbot
        · exact lt_of_le_of_ne ht.2 fun h1 => by
            rw [← h, h1] at hpbot; simp [botArc] at hpbot
      · obtain ⟨k, s, _, h⟩ := Set.mem_iUnion.mp harch
        rw [← h] at hpbot; simp [archPt] at hpbot
    let r : ℝ := min ε (min t0 (1 - t0))
    have hr_pos : 0 < r := lt_min hε (lt_min ht0.1 (by linarith [ht0.2]))
    refine hret r hr_pos (min_le_left _ _) fun q hq => ?_
    rw [Metric.mem_ball, Subtype.dist_eq, dist_amb_lt] at hq
    have hqbot : q.1.2.1 < 0 := by
      have h1 := hq.2.1
      rw [← hpt0] at h1
      simp only [botArc] at h1
      have hmin : r ≤ min t0 (1 - t0) := min_le_right _ _
      rw [abs_lt] at h1
      linarith
    obtain ⟨t1, ht1, hqt1⟩ : ∃ t1 ∈ Set.Icc (0 : ℝ) 1, botArc t1 = q.1 := by
      rcases q.2 with (⟨t, _, h⟩ | ⟨t, ht, h⟩) | harch
      · rw [← h] at hqbot; simp [topArc] at hqbot
      · exact ⟨t, ht, h⟩
      · obtain ⟨k, s, _, h⟩ := Set.mem_iUnion.mp harch
        rw [← h] at hqbot; simp [archPt] at hqbot
    have hdt : |t1 - t0| < r := by
      have := hq.1; rw [← hpt0, ← hqt1] at this; simpa [botArc] using this
    exact joinable_of_seg_unordered botArc continuous_botArc hpt0.symm hqt1.symm fun u hu => by
      have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := by
        rw [Set.mem_uIcc] at hu
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨le_trans (le_of_lt ht0.1) h1, le_trans h2 ht1.2⟩
        · exact ⟨le_trans ht1.1 h1, le_trans h2 (le_of_lt ht0.2)⟩
      refine ⟨botArc_mem hu_mem, ?_⟩
      rw [Metric.mem_ball, Subtype.dist_eq, dist_amb_lt, ← hpt0]
      simp only [botArc, dist_self, hr_pos, and_true]
      have hdu : |u - t0| < r := by
        rw [Set.mem_uIcc] at hu
        rw [abs_lt] at hdt ⊢
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
      have hlip : |-min u (1 - u) - -min t0 (1 - t0)| ≤ |u - t0| := by
        rw [show -min u (1 - u) - -min t0 (1 - t0) = min t0 (1 - t0) - min u (1 - u) by ring]
        rw [abs_le]
        constructor <;>
          · rcases le_total u (1 - u) with hu1 | hu1 <;> rcases le_total t0 (1 - t0) with ht0' | ht0' <;>
              simp [min_eq_left, min_eq_right, hu1, ht0'] <;>
              rcases le_total u t0 with h | h <;>
              simp [abs_of_nonneg, abs_of_nonpos, sub_nonneg, sub_nonpos, h] <;> linarith
      exact ⟨hdu, lt_of_le_of_lt hlip hdu⟩
  -- Case 4: p is on archPt n interior (∃ n, 0 < p.1.2.2 n)
  by_cases hparch : ∃ n : ℕ, 0 < p.1.2.2 n
  · obtain ⟨n, hpn⟩ := hparch
    obtain ⟨s0, hs0, hps0⟩ : ∃ s0 ∈ Set.Ioo (0 : ℝ) 1, archPt n s0 = p.1 := by
      rcases p.2 with (⟨t, _, h⟩ | ⟨t, _, h⟩) | harch
      · rw [← h] at hpn; simp [topArc] at hpn
      · rw [← h] at hpn; simp [botArc] at hpn
      · obtain ⟨k, s, hs, h⟩ := Set.mem_iUnion.mp harch
        rw [← h] at hpn
        simp only [archPt, bump_apply] at hpn
        by_cases hkn : n = k
        · subst hkn
          rw [if_pos rfl] at hpn
          exact ⟨s, ⟨lt_of_lt_of_le hpn (min_le_left _ _), by linarith [min_le_right s (1 - s)]⟩, h⟩
        · rw [if_neg hkn] at hpn; linarith
    have hwidth_pos : 0 < rightPt n - leftPt n := sub_pos.mpr (leftPt_lt_rightPt n)
    have hwidth_le : rightPt n - leftPt n ≤ 1 := by
      linarith [leftPt_pos n, rightPt_le_half n]
    let r : ℝ := min ε (min s0 (1 - s0))
    have hr_pos : 0 < r := lt_min hε (lt_min hs0.1 (by linarith [hs0.2]))
    -- Notice: for ANY q ∈ B(p, r), q MUST lie on archPt n!
    -- Even better: shrink r so that if s0 ≠ 1/2, r ≤ (rightPt n - leftPt n) * |s0 - (1 - s0)| / 2,
    -- which forces |s1 - s0| < r / (rightPt n - leftPt n)? No! Even simpler:
    -- For archPt n, EVERY s1 ∈ [0, 1] with archPt n s1 ∈ B(p, r) satisfies
    -- BOTH (rightPt n - leftPt n) * |s1 - s0| < r AND |min s1 (1-s1) - min s0 (1-s0)| < r!
    -- Does EVERY u between s0 and s1 satisfy BOTH inequalities?!
    -- 1. |u - s0| ≤ |s1 - s0| ⇒ (rightPt n - leftPt n) * |u - s0| < r! ALWAYS TRUE!
    -- 2. What about |min u (1 - u) - min s0 (1 - s0)| < r?
    --    If s0 and s1 are on the SAME side of 1/2, min is monotone, so YES!
    --    If s0 = 1/2, min u (1 - u) = 1/2 - |u - 1/2|, monotone on each side, so YES!
    --    If s0 < 1/2 and s1 > 1/2 (or vice versa): just choose r ≤ (rightPt n - leftPt n) * |1/2 - s0|!!
    --    Then (rightPt n - leftPt n) * |s1 - s0| < r ≤ (rightPt n - leftPt n) * |1/2 - s0|,
    --    so |s1 - s0| < |1/2 - s0|, forcing s1 to be on the SAME side of 1/2 as s0!!
    let r' : ℝ := if s0 = 1 / 2 then r else min r ((rightPt n - leftPt n) * |1 / 2 - s0|)
    have hr'_pos : 0 < r' := by
      dsimp only [r']
      split_ifs with hhalf
      · exact hr_pos
      · exact lt_min hr_pos (mul_pos hwidth_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hhalf))))
    have hr'_le_r : r' ≤ r := by
      dsimp only [r']; split_ifs; exact le_rfl; exact min_le_left _ _
    refine hret r' hr'_pos (le_trans hr'_le_r (min_le_left _ _)) fun q hq => ?_
    rw [Metric.mem_ball, Subtype.dist_eq, dist_amb_lt] at hq
    have hqn : 0 < q.1.2.2 n := by
      have hdist := le_trans (BoundedContinuousFunction.dist_coe_le_dist n) (le_of_lt hq.2.2)
      rw [Real.dist_eq, ← hps0] at hdist
      simp only [archPt, bump_apply, ↓reduceIte] at hdist
      have hr'_min : r' ≤ min s0 (1 - s0) := le_trans hr'_le_r (min_le_right _ _)
      rw [abs_le] at hdist
      have hlt : |q.1.2.2 n - min s0 (1 - s0)| < r' :=
        lt_of_le_of_lt (by simpa [Real.dist_eq, ← hps0, archPt, bump_apply] using
          BoundedContinuousFunction.dist_coe_le_dist (f := q.1.2.2) (g := p.1.2.2) n) hq.2.2
      rw [abs_lt] at hlt
      linarith
    obtain ⟨s1, hs1, hqs1⟩ : ∃ s1 ∈ Set.Icc (0 : ℝ) 1, archPt n s1 = q.1 := by
      rcases q.2 with (⟨t, _, h⟩ | ⟨t, _, h⟩) | harch
      · rw [← h] at hqn; simp [topArc] at hqn
      · rw [← h] at hqn; simp [botArc] at hqn
      · obtain ⟨k, s, hs, h⟩ := Set.mem_iUnion.mp harch
        rw [← h] at hqn
        simp only [archPt, bump_apply] at hqn
        by_cases hkn : n = k
        · subst hkn; exact ⟨s, hs, h⟩
        · rw [if_neg hkn] at hqn; linarith
    have hdx : (rightPt n - leftPt n) * |s1 - s0| < r' := by
      have := hq.1; rw [← hps0, ← hqs1] at this
      simp only [archPt] at this
      have hfac : leftPt n + s1 * (rightPt n - leftPt n) - (leftPt n + s0 * (rightPt n - leftPt n)) =
          (rightPt n - leftPt n) * (s1 - s0) := by ring
      rw [hfac, abs_mul, abs_of_pos hwidth_pos] at this
      exact this
    have hdz : |min s1 (1 - s1) - min s0 (1 - s0)| < r' := by
      have := hq.2.2; rw [← hps0, ← hqs1] at this
      simpa [archPt, dist_bump_self] using this
    exact joinable_of_seg_unordered (archPt n) (continuous_archPt n) hps0.symm hqs1.symm
      fun u hu => by
        have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := by
          rw [Set.mem_uIcc] at hu
          rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨le_trans (le_of_lt hs0.1) h1, le_trans h2 hs1.2⟩
          · exact ⟨le_trans hs1.1 h1, le_trans h2 (le_of_lt hs0.2)⟩
        refine ⟨archPt_mem n hu_mem, ?_⟩
        rw [Metric.mem_ball, Subtype.dist_eq, dist_amb_lt, ← hps0]
        simp only [archPt, sub_self, abs_zero, hr'_pos, true_and, dist_bump_self]
        have hdu : |u - s0| ≤ |s1 - s0| := by
          rw [Set.mem_uIcc] at hu
          rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        have hdux : |leftPt n + u * (rightPt n - leftPt n) - (leftPt n + s0 * (rightPt n - leftPt n))| < r' := by
          have hfac : leftPt n + u * (rightPt n - leftPt n) - (leftPt n + s0 * (rightPt n - leftPt n)) =
              (rightPt n - leftPt n) * (u - s0) := by ring
          rw [hfac, abs_mul, abs_of_pos hwidth_pos]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdu (le_of_lt hwidth_pos)) hdx
        have hduz : |min u (1 - u) - min s0 (1 - s0)| < r' := by
          by_cases hhalf : s0 = 1 / 2
          · subst hhalf
            have hmin_half : ∀ w : ℝ, min w (1 - w) - min (1 / 2 : ℝ) (1 - 1 / 2) = -|w - 1 / 2| := fun w => by
              rcases le_total w (1 / 2) with hw | hw
              · rw [min_eq_left (by linarith), min_eq_left (by norm_num), abs_of_nonpos (by linarith)]; ring
              · rw [min_eq_right (by linarith), min_eq_left (by norm_num), abs_of_nonneg (by linarith)]; ring
            rw [hmin_half u, abs_neg, abs_abs]
            rw [hmin_half s1, abs_neg, abs_abs] at hdz
            exact lt_of_le_of_lt hdu hdz
          · have hr'_le_side : r' ≤ (rightPt n - leftPt n) * |1 / 2 - s0| := by
              dsimp only [r']; rw [if_neg hhalf]; exact min_le_right _ _
            have hs1_side : |s1 - s0| < |1 / 2 - s0| := by
              have hlt := lt_of_lt_of_le hdx hr'_le_side
              exact (mul_lt_mul_iff_right₀ hwidth_pos).mp hlt
            have hu_side : |u - s0| < |1 / 2 - s0| := lt_of_le_of_lt hdu hs1_side
            rcases lt_or_gt_of_ne hhalf with hlt | hgt
            · have hs1_lt : s1 < 1 / 2 := by
                rw [abs_of_pos (by linarith), abs_lt] at hs1_side; linarith
              have hu_lt : u < 1 / 2 := by
                rw [abs_of_pos (by linarith), abs_lt] at hu_side; linarith
              rw [min_eq_left (by linarith), min_eq_left (by linarith)]
              rw [min_eq_left (by linarith), min_eq_left (by linarith)] at hdz
              exact lt_of_le_of_lt hdu hdz
            · have hs1_gt : 1 / 2 < s1 := by
                rw [abs_of_neg (by linarith), abs_lt] at hs1_side; linarith
              have hu_gt : 1 / 2 < u := by
                rw [abs_of_neg (by linarith), abs_lt] at hu_side; linarith
              rw [min_eq_right (by linarith), min_eq_right (by linarith)]
              rw [min_eq_right (by linarith), min_eq_right (by linarith)] at hdz
              have : |1 - u - (1 - s0)| = |u - s0| := by
                rw [show 1 - u - (1 - s0) = -(u - s0) by ring, abs_neg]
              have hdz' : |s1 - s0| < r' := by
                rwa [show 1 - s1 - (1 - s0) = -(s1 - s0) by ring, abs_neg] at hdz
              rw [this]; exact lt_of_le_of_lt hdu hdz'
        exact ⟨hdux, hduz⟩
  -- Case 5: p is on topArc interior: p = topArc t0 with 0 < t0 < 1!
  push Not at hpbot hparch
  obtain ⟨t0, ht0, hpt0⟩ : ∃ t0 ∈ Set.Ioo (0 : ℝ) 1, topArc t0 = p.1 := by
    rcases p.2 with (⟨t, ht, h⟩ | ⟨t, ht, h⟩) | harch
    · refine ⟨t, ⟨?_, ?_⟩, h⟩
      · exact lt_of_le_of_ne ht.1 fun h0 => hp0 (Subtype.ext (h.symm.trans (by rw [← h0]; rfl)))
      · exact lt_of_le_of_ne ht.2 fun h1 => hp1 (Subtype.ext (h.symm.trans (by rw [h1]; rfl)))
    · have hy0 : min t (1 - t) = 0 := by
        rw [← h] at hpbot; simp only [botArc] at hpbot
        have hmn : 0 ≤ min t (1 - t) := le_min ht.1 (by linarith [ht.2])
        linarith
      rcases min_choice t (1 - t) with hm | hm
      · rw [hm] at hy0
        exact absurd (Subtype.ext (h.symm.trans (by rw [hy0, botArc_zero]; rfl))) hp0
      · rw [hm] at hy0
        exact absurd (Subtype.ext (h.symm.trans (by rw [show t = 1 by linarith, botArc_one]; rfl))) hp1
    · obtain ⟨k, s, hs, h⟩ := Set.mem_iUnion.mp harch
      have hzk : min s (1 - s) = 0 := by
        have hle := hparch k
        rw [← h] at hle; simp only [archPt, bump_apply, ↓reduceIte] at hle
        have hmn : 0 ≤ min s (1 - s) := le_min hs.1 (by linarith [hs.2])
        linarith
      rcases min_choice s (1 - s) with hm | hm
      · rw [hm] at hzk
        refine ⟨leftPt k, ⟨leftPt_pos k, lt_of_lt_of_le (leftPt_lt_rightPt k)
          (le_trans (rightPt_le_half k) (by norm_num))⟩, by rw [← h, hzk, archPt_zero]⟩
      · rw [hm] at hzk
        refine ⟨rightPt k, ⟨lt_trans (leftPt_pos k) (leftPt_lt_rightPt k),
          lt_of_le_of_lt (rightPt_le_half k) (by norm_num)⟩,
          by rw [← h, show s = 1 by linarith, archPt_one]⟩
  -- For t0 ∈ (0, 1), either t0 = leftPt n, t0 = rightPt n, or t0 is bounded away from all feet!
  have hbot_away : ∀ r : ℝ, 0 < r → r ≤ min (t0 / 2) ((1 - t0) / 2) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (botArc t) (topArc t0) < r → False := by
    intro r hr hrb t ht hdb
    rw [dist_amb_lt] at hdb
    simp only [botArc, topArc, sub_zero, abs_neg] at hdb
    have ht_lo : t0 / 2 < t := by rw [abs_lt] at hdb; linarith [min_le_left (t0 / 2) ((1 - t0) / 2)]
    have ht_hi : t < 1 - (1 - t0) / 2 := by
      rw [abs_lt] at hdb; linarith [min_le_right (t0 / 2) ((1 - t0) / 2)]
    have hmin_ge : r ≤ min t (1 - t) := le_min (by linarith [min_le_left (t0 / 2) ((1 - t0) / 2)])
      (by linarith [min_le_right (t0 / 2) ((1 - t0) / 2)])
    have hmn : 0 ≤ min t (1 - t) := le_min ht.1 (by linarith [ht.2])
    rw [abs_of_nonneg hmn] at hdb
    linarith [hdb.2.1]
  by_cases hL : ∃ n : ℕ, t0 = leftPt n
  · obtain ⟨n, rfl⟩ := hL
    let r : ℝ := min ε (min (min (leftPt n / 2) ((1 - leftPt n) / 2))
      (min ((rightPt n - leftPt n) / 2) (leftPt n - rightPt (n + 1))))
    have hr_pos : 0 < r := lt_min hε (lt_min (lt_min (by linarith [leftPt_pos n]) (by linarith [ht0.2]))
      (lt_min (by linarith [leftPt_lt_rightPt n]) (by linarith [rightPt_lt_leftPt_of_lt (Nat.lt_succ_self n)])))
    refine hret r hr_pos (min_le_left _ _) fun q hq => ?_
    rw [Metric.mem_ball, Subtype.dist_eq, dist_amb_lt] at hq
    rcases q.2 with (⟨t, ht, hqt⟩ | ⟨t, ht, hqt⟩) | harch
    · have hdt : |t - leftPt n| < r := by
        have := hq.1; rw [← hpt0, ← hqt] at this; simpa [topArc] using this
      exact joinable_of_seg_unordered topArc continuous_topArc hpt0.symm hqt.symm fun u hu => by
        have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := by
          rw [Set.mem_uIcc] at hu
          rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨le_trans (le_of_lt ht0.1) h1, le_trans h2 ht.2⟩
          · exact ⟨le_trans ht.1 h1, le_trans h2 (le_of_lt ht0.2)⟩
        refine ⟨topArc_mem hu_mem, ?_⟩
        rw [Metric.mem_ball, Subtype.dist_eq, dist_amb_lt, ← hpt0]
        simp only [topArc, sub_self, abs_zero, dist_self, hr_pos, and_true]
        rw [Set.mem_uIcc] at hu; rw [abs_lt] at hdt ⊢
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
    · exfalso
      have hdb : dist (botArc t) (topArc (leftPt n)) < r := by
        rw [hqt, hpt0, dist_amb_lt]; exact hq
      exact hbot_away r hr_pos (le_trans (min_le_right _ _) (min_le_left _ _)) t ht hdb
    · obtain ⟨k, s, hs, hqs⟩ := Set.mem_iUnion.mp harch
      have hkx : |leftPt k + s * (rightPt k - leftPt k) - leftPt n| < r := by
        have := hq.1; rw [← hpt0, ← hqs] at this; simpa [topArc, archPt] using this
      have hkz : min s (1 - s) < r := by
        have := hq.2.2; rw [← hpt0, ← hqs] at this
        simp only [topArc, archPt, dist_bump_zero] at this
        have hmn : 0 ≤ min s (1 - s) := le_min hs.1 (by linarith [hs.2])
        rwa [abs_of_nonneg hmn] at this
      have hkn : k = n := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := rightPt_lt_leftPt_of_lt hlt
          have h2 : leftPt k ≤ leftPt k + s * (rightPt k - leftPt k) := by
            nlinarith [leftPt_lt_rightPt k, hs.1]
          have hr1 : r ≤ (rightPt n - leftPt n) / 2 :=
            le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
          rw [abs_lt] at hkx; linarith
        · have h1 : rightPt k ≤ rightPt (n + 1) := by
            unfold rightPt
            have : (n + 1 : ℝ) ≤ k := by exact_mod_cast hgt
            exact one_div_le_one_div_of_le (by positivity) (by linarith)
          have h2 : leftPt k + s * (rightPt k - leftPt k) ≤ rightPt k := by
            nlinarith [leftPt_lt_rightPt k, hs.2]
          have hr2 : r ≤ leftPt n - rightPt (n + 1) :=
            le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
          rw [abs_lt] at hkx; linarith
      subst hkn
      have hs_lt_half : s < 1 / 2 := by
        have hr1 : r ≤ (rightPt n - leftPt n) / 2 :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
        have hdiff : 0 < rightPt n - leftPt n := sub_pos.mpr (leftPt_lt_rightPt n)
        have h1 : s * (rightPt n - leftPt n) < r := by
          have := hkx
          rw [show leftPt n + s * (rightPt n - leftPt n) - leftPt n = s * (rightPt n - leftPt n) by ring,
            abs_of_nonneg (mul_nonneg hs.1 (le_of_lt hdiff))] at this
          exact this
        nlinarith
      exact joinable_of_seg (archPt n) (continuous_archPt n) hs.1
        (hpt0.symm.trans (archPt_zero n).symm) hqs.symm fun u hu =>
        ⟨archPt_mem n ⟨hu.1, le_trans hu.2 hs.2⟩, by
          rw [Metric.mem_ball, Subtype.dist_eq, dist_amb_lt, ← hpt0]
          simp only [topArc, archPt, sub_self, abs_zero, hr_pos, true_and, dist_bump_zero]
          have hdiff : 0 < rightPt n - leftPt n := sub_pos.mpr (leftPt_lt_rightPt n)
          have hux : |leftPt n + u * (rightPt n - leftPt n) - leftPt n| < r := by
            rw [show leftPt n + u * (rightPt n - leftPt n) - leftPt n = u * (rightPt n - leftPt n) by ring,
              abs_of_nonneg (mul_nonneg hu.1 (le_of_lt hdiff))]
            have h1 : s * (rightPt n - leftPt n) < r := by
              rw [show leftPt n + s * (rightPt n - leftPt n) - leftPt n = s * (rightPt n - leftPt n) by ring,
                abs_of_nonneg (mul_nonneg hs.1 (le_of_lt hdiff))] at hkx
              exact hkx
            nlinarith [hu.2]
          have huz : |min u (1 - u)| < r := by
            rw [min_eq_left (by linarith [hu.2]), abs_of_nonneg hu.1]
            rw [min_eq_left (by linarith)] at hkz
            linarith [hu.2]
          exact ⟨hux, huz⟩⟩
  by_cases hR : ∃ n : ℕ, t0 = rightPt n
  · obtain ⟨n, rfl⟩ := hR
    let gapR : ℝ := if hn : n = 0 then 1 / 4 else leftPt (n - 1) - rightPt n
    have hgapR_pos : 0 < gapR := by
      dsimp only [gapR]
      split_ifs with hn
      · norm_num
      · exact sub_pos.mpr (rightPt_lt_leftPt_of_lt (by omega))
    let r : ℝ := min ε (min (min (rightPt n / 2) ((1 - rightPt n) / 2))
      (min ((rightPt n - leftPt n) / 2) gapR))
    have hr_pos : 0 < r := lt_min hε (lt_min (lt_min (by linarith [ht0.1]) (by linarith [ht0.2]))
      (lt_min (by linarith [leftPt_lt_rightPt n]) hgapR_pos))
    refine hret r hr_pos (min_le_left _ _) fun q hq => ?_
    rw [Metric.mem_ball, Subtype.dist_eq, dist_amb_lt] at hq
    rcases q.2 with (⟨t, ht, hqt⟩ | ⟨t, ht, hqt⟩) | harch
    · have hdt : |t - rightPt n| < r := by
        have := hq.1; rw [← hpt0, ← hqt] at this; simpa [topArc] using this
      exact joinable_of_seg_unordered topArc continuous_topArc hpt0.symm hqt.symm fun u hu => by
        have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := by
          rw [Set.mem_uIcc] at hu
          rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨le_trans (le_of_lt ht0.1) h1, le_trans h2 ht.2⟩
          · exact ⟨le_trans ht.1 h1, le_trans h2 (le_of_lt ht0.2)⟩
        refine ⟨topArc_mem hu_mem, ?_⟩
        rw [Metric.mem_ball, Subtype.dist_eq, dist_amb_lt, ← hpt0]
        simp only [topArc, sub_self, abs_zero, dist_self, hr_pos, and_true]
        rw [Set.mem_uIcc] at hu; rw [abs_lt] at hdt ⊢
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
    · exfalso
      have hdb : dist (botArc t) (topArc (rightPt n)) < r := by
        rw [hqt, hpt0, dist_amb_lt]; exact hq
      exact hbot_away r hr_pos (le_trans (min_le_right _ _) (min_le_left _ _)) t ht hdb
    · obtain ⟨k, s, hs, hqs⟩ := Set.mem_iUnion.mp harch
      have hkx : |leftPt k + s * (rightPt k - leftPt k) - rightPt n| < r := by
        have := hq.1; rw [← hpt0, ← hqs] at this; simpa [topArc, archPt] using this
      have hkz : min s (1 - s) < r := by
        have := hq.2.2; rw [← hpt0, ← hqs] at this
        simp only [topArc, archPt, dist_bump_zero] at this
        have hmn : 0 ≤ min s (1 - s) := le_min hs.1 (by linarith [hs.2])
        rwa [abs_of_nonneg hmn] at this
      have hkn : k = n := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hn0 : n ≠ 0 := by omega
          have h1 : leftPt (n - 1) ≤ leftPt k := by
            unfold leftPt
            have : (k : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast (show k ≤ n - 1 by omega)
            exact one_div_le_one_div_of_le (by positivity) (by linarith)
          have h2 : leftPt k ≤ leftPt k + s * (rightPt k - leftPt k) := by
            nlinarith [leftPt_lt_rightPt k, hs.1]
          have hr2 : r ≤ leftPt (n - 1) - rightPt n := by
            have := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
            simpa [gapR, hn0] using this
          rw [abs_lt] at hkx; linarith
        · have h1 := rightPt_lt_leftPt_of_lt hgt
          have h2 : leftPt k + s * (rightPt k - leftPt k) ≤ rightPt k := by
            nlinarith [leftPt_lt_rightPt k, hs.2]
          have hr1 : r ≤ (rightPt n - leftPt n) / 2 :=
            le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
          rw [abs_lt] at hkx; linarith
      subst hkn
      have hs_gt_half : 1 / 2 < s := by
        have hr1 : r ≤ (rightPt n - leftPt n) / 2 :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
        have hdiff : 0 < rightPt n - leftPt n := sub_pos.mpr (leftPt_lt_rightPt n)
        have h1 : (1 - s) * (rightPt n - leftPt n) < r := by
          have := hkx
          rw [show leftPt n + s * (rightPt n - leftPt n) - rightPt n =
                -((1 - s) * (rightPt n - leftPt n)) by ring,
            abs_neg, abs_of_nonneg (mul_nonneg (by linarith [hs.2]) (le_of_lt hdiff))] at this
          exact this
        nlinarith
      exact joinable_symm (joinable_of_seg (archPt n) (continuous_archPt n) hs.2
        hqs.symm (hpt0.symm.trans (archPt_one n).symm) fun u hu =>
        ⟨archPt_mem n ⟨le_trans hs.1 hu.1, hu.2⟩, by
          rw [Metric.mem_ball, Subtype.dist_eq, dist_amb_lt, ← hpt0]
          simp only [topArc, archPt, sub_self, abs_zero, hr_pos, true_and, dist_bump_zero]
          have hdiff : 0 < rightPt n - leftPt n := sub_pos.mpr (leftPt_lt_rightPt n)
          have hux : |leftPt n + u * (rightPt n - leftPt n) - rightPt n| < r := by
            rw [show leftPt n + u * (rightPt n - leftPt n) - rightPt n =
                  -((1 - u) * (rightPt n - leftPt n)) by ring,
              abs_neg, abs_of_nonneg (mul_nonneg (by linarith [hu.2]) (le_of_lt hdiff))]
            have h1 : (1 - s) * (rightPt n - leftPt n) < r := by
              rw [show leftPt n + s * (rightPt n - leftPt n) - rightPt n =
                    -((1 - s) * (rightPt n - leftPt n)) by ring,
                abs_neg, abs_of_nonneg (mul_nonneg (by linarith [hs.2]) (le_of_lt hdiff))] at hkx
              exact hkx
            nlinarith [hu.1]
          have huz : |min u (1 - u)| < r := by
            rw [min_eq_right (by linarith [hu.1]), abs_of_nonneg (by linarith [hu.2])]
            rw [min_eq_right (by linarith)] at hkz
            linarith [hu.1]
          exact ⟨hux, huz⟩⟩)
  -- Subcase 5c: t0 ∈ (0, 1) is NOT any leftPt n or rightPt n!
  -- Then there exists r > 0 such that Metric.ball p r ONLY meets topArc!
  push Not at hL hR
  have hex_r : ∃ r : ℝ, 0 < r ∧ r ≤ min ε (min (t0 / 2) ((1 - t0) / 2)) ∧
      ∀ (k : ℕ) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → ¬ dist (archPt k s) (topArc t0) < r := by
    by_cases hgt_half : 1 / 2 < t0
    · refine ⟨min (min ε (min (t0 / 2) ((1 - t0) / 2))) (t0 - 1 / 2),
        lt_min (lt_min hε (lt_min (by linarith [ht0.1]) (by linarith [ht0.2]))) (by linarith),
        min_le_left _ _, fun k s hs hd => ?_⟩
      rw [dist_amb_lt] at hd
      simp only [archPt, topArc] at hd
      have hle : leftPt k + s * (rightPt k - leftPt k) ≤ 1 / 2 := by
        nlinarith [leftPt_lt_rightPt k, rightPt_le_half k, hs.2]
      rw [abs_lt] at hd
      linarith [min_le_right (min ε (min (t0 / 2) ((1 - t0) / 2))) (t0 - 1 / 2)]
    · push Not at hgt_half
      -- Since 0 < t0 ≤ 1/2, find N with rightPt N < t0 (take N > 1/(2*t0))
      -- Actually find the largest k with t0 ≤ rightPt k (or check Finset.range M)
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / (2 * t0))
      have hRM : rightPt M < t0 := by
        unfold rightPt
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 1 < (M : ℝ) * (2 * t0) := (div_lt_iff₀ (by positivity)).mp hM
        linarith
      -- For every k ≥ M, rightPt k ≤ rightPt M < t0; for k < M, check if t0 ∈ (leftPt k, rightPt k) or outside!
      have hper_k : ∀ k : ℕ, ∃ rk : ℝ, 0 < rk ∧
          ∀ s ∈ Set.Icc (0 : ℝ) 1, ¬ dist (archPt k s) (topArc t0) < rk := by
        intro k
        by_cases h1 : t0 < leftPt k
        · refine ⟨leftPt k - t0, by linarith, fun s hs hd => ?_⟩
          rw [dist_amb_lt] at hd; simp only [archPt, topArc] at hd
          have hge : leftPt k ≤ leftPt k + s * (rightPt k - leftPt k) := by
            nlinarith [leftPt_lt_rightPt k, hs.1]
          rw [abs_lt] at hd; linarith
        · by_cases h2 : rightPt k < t0
          · refine ⟨t0 - rightPt k, by linarith, fun s hs hd => ?_⟩
            rw [dist_amb_lt] at hd; simp only [archPt, topArc] at hd
            have hle : leftPt k + s * (rightPt k - leftPt k) ≤ rightPt k := by
              nlinarith [leftPt_lt_rightPt k, hs.2]
            rw [abs_lt] at hd; linarith
          · -- leftPt k < t0 < rightPt k!
            have hlt1 : leftPt k < t0 := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm (hL k))
            have hlt2 : t0 < rightPt k := lt_of_le_of_ne (not_lt.mp h2) (hR k)
            let δ : ℝ := min (t0 - leftPt k) (rightPt k - t0) / 2
            have hδ_pos : 0 < δ := by
              dsimp only [δ]; positivity
            have hdiff : 0 < rightPt k - leftPt k := sub_pos.mpr (leftPt_lt_rightPt k)
            refine ⟨min δ (δ / (rightPt k - leftPt k)),
              lt_min hδ_pos (div_pos hδ_pos hdiff), fun s hs hd => ?_⟩
            rw [dist_amb_lt] at hd; simp only [archPt, topArc, dist_bump_zero] at hd
            have hx_close : |leftPt k + s * (rightPt k - leftPt k) - t0| < δ :=
              lt_of_lt_of_le hd.1 (min_le_left _ _)
            have hz_close : min s (1 - s) < δ / (rightPt k - leftPt k) := by
              have hmn : 0 ≤ min s (1 - s) := le_min hs.1 (by linarith [hs.2])
              have := lt_of_lt_of_le hd.2.2 (min_le_right _ _)
              rwa [abs_of_nonneg hmn] at this
            rw [abs_lt] at hx_close
            have hδ1 : δ ≤ (t0 - leftPt k) / 2 := by
              dsimp only [δ]; linarith [min_le_left (t0 - leftPt k) (rightPt k - t0)]
            have hδ2 : δ ≤ (rightPt k - t0) / 2 := by
              dsimp only [δ]; linarith [min_le_right (t0 - leftPt k) (rightPt k - t0)]
            have hs_lo : δ < s * (rightPt k - leftPt k) := by linarith
            have hs_hi : δ < (1 - s) * (rightPt k - leftPt k) := by linarith
            have hs_lo' : δ / (rightPt k - leftPt k) < s := (div_lt_iff₀ hdiff).mpr hs_lo
            have hs_hi' : δ / (rightPt k - leftPt k) < 1 - s := (div_lt_iff₀ hdiff).mpr hs_hi
            have : δ / (rightPt k - leftPt k) < min s (1 - s) := lt_min hs_lo' hs_hi'
            linarith
      choose rk hrk_pos hrk_spec using hper_k
      let rfin : ℝ := (Finset.range M).inf' (Finset.nonempty_range_iff.mpr (by
        intro hM0; rw [hM0] at hM; have : (0 : ℝ) < 1 / (2 * t0) := by positivity; linarith)) rk
      have hrfin_pos : 0 < rfin := by
        rw [Finset.lt_inf'_iff]; exact fun k _ => hrk_pos k
      let r : ℝ := min (min ε (min (t0 / 2) ((1 - t0) / 2))) (min (t0 - rightPt M) rfin)
      have hr_pos : 0 < r :=
        lt_min (lt_min hε (lt_min (by linarith [ht0.1]) (by linarith [ht0.2])))
          (lt_min (by linarith) hrfin_pos)
      refine ⟨r, hr_pos, min_le_left _ _, fun k s hs hd => ?_⟩
      by_cases hkM : k < M
      · have hr_le_k : r ≤ rk k :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
            (Finset.inf'_le rk (Finset.mem_range.mpr hkM)))
        exact hrk_spec k s hs (lt_of_lt_of_le hd hr_le_k)
      · push Not at hkM
        rw [dist_amb_lt] at hd; simp only [archPt, topArc] at hd
        have hbk : rightPt k ≤ rightPt M := by
          unfold rightPt
          have : (M : ℝ) ≤ k := by exact_mod_cast hkM
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        have hle : leftPt k + s * (rightPt k - leftPt k) ≤ rightPt k := by
          nlinarith [leftPt_lt_rightPt k, hs.2]
        have hr_le : r ≤ t0 - rightPt M :=
          le_trans (min_le_right _ _) (min_le_left _ _)
        rw [abs_lt] at hd; linarith
  obtain ⟨r, hr_pos, hr_le, hno_arch⟩ := hex_r
  refine hret r hr_pos (le_trans hr_le (min_le_left _ _)) fun q hq => ?_
  rw [Metric.mem_ball, Subtype.dist_eq] at hq
  rcases q.2 with (⟨t, ht, hqt⟩ | ⟨t, ht, hqt⟩) | harch
  · have hdt : |t - t0| < r := by
      rw [dist_amb_lt, ← hpt0, ← hqt] at hq; simpa [topArc] using hq.1
    exact joinable_of_seg_unordered topArc continuous_topArc hpt0.symm hqt.symm fun u hu => by
      have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := by
        rw [Set.mem_uIcc] at hu
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨le_trans (le_of_lt ht0.1) h1, le_trans h2 ht.2⟩
        · exact ⟨le_trans ht.1 h1, le_trans h2 (le_of_lt ht0.2)⟩
      refine ⟨topArc_mem hu_mem, ?_⟩
      rw [Metric.mem_ball, Subtype.dist_eq, dist_amb_lt, ← hpt0]
      simp only [topArc, sub_self, abs_zero, dist_self, hr_pos, and_true]
      rw [Set.mem_uIcc] at hu; rw [abs_lt] at hdt ⊢
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  · exfalso
    rw [← hqt, ← hpt0] at hq
    exact hbot_away r hr_pos (le_trans hr_le (min_le_right _ _)) t ht hq
  · exfalso
    obtain ⟨k, s, hs, hqs⟩ := Set.mem_iUnion.mp harch
    rw [← hqs, ← hpt0] at hq
    exact hno_arch k s hs hq

private lemma w_main :
    ¬ ∀ (X : Type) [TopologicalSpace X] [T3Space X] [Infinite X] [ConnectedSpace X]
        [LocallyConnectedSpace X],
        (∀ x : X, IsConnected ({x}ᶜ : Set X)) →
        ∃ B : Set (Set X), TopologicalSpace.IsTopologicalBasis B ∧
          ∀ U ∈ B, IsPreconnected U ∧ IsPreconnected Uᶜ := by
  intro hall
  haveI : Infinite Space := space_infinite
  haveI : ConnectedSpace Space := space_connected
  haveI : LocallyConnectedSpace Space := space_locally_connected
  obtain ⟨B, hB_basis, hB_conn⟩ := hall Space space_no_cut_points
  let W : Set Space := Metric.ball pt0 (1 / 2)
  have hW_open : IsOpen W := Metric.isOpen_ball
  have hpt0_W : pt0 ∈ W := Metric.mem_ball_self (by norm_num)
  obtain ⟨U, hUB, hpt0_U, hUW⟩ := hB_basis.isOpen_iff.mp hW_open pt0 hpt0_W
  have hU_open : IsOpen U := hB_basis.isOpen hUB
  obtain ⟨δ, hδ_pos, hball_U⟩ := Metric.isOpen_iff.mp hU_open pt0 hpt0_U
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 * δ))
  have hrn_lt : rightPt n < δ := by
    unfold rightPt
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < (n : ℝ) * (2 * δ) := (div_lt_iff₀ (by positivity)).mp hn
    linarith
  have hln_lt : leftPt n < δ := lt_trans (leftPt_lt_rightPt n) hrn_lt
  let footL : Space := ⟨topArc (leftPt n), topArc_mem
    ⟨le_of_lt (leftPt_pos n), le_trans (le_of_lt (leftPt_lt_rightPt n))
      (le_trans (rightPt_le_half n) (by norm_num))⟩⟩
  let footR : Space := ⟨topArc (rightPt n), topArc_mem
    ⟨le_of_lt (lt_trans (leftPt_pos n) (leftPt_lt_rightPt n)),
      le_trans (rightPt_le_half n) (by norm_num)⟩⟩
  have hfootL_U : footL ∈ U := by
    apply hball_U
    rw [Metric.mem_ball, Subtype.dist_eq, dist_amb_lt]
    simp [footL, pt0, topArc, abs_of_nonneg (le_of_lt (leftPt_pos n)), hδ_pos, hln_lt]
  have hfootR_U : footR ∈ U := by
    apply hball_U
    rw [Metric.mem_ball, Subtype.dist_eq, dist_amb_lt]
    simp [footR, pt0, topArc, abs_of_nonneg (le_of_lt (lt_trans (leftPt_pos n) (leftPt_lt_rightPt n))),
      hδ_pos, hrn_lt]
  let mid : Space := ⟨archPt n (1 / 2), archPt_mem n ⟨by norm_num, by norm_num⟩⟩
  have hmid_nU : mid ∈ Uᶜ := by
    intro hmem
    have hW := hUW hmem
    rw [Metric.mem_ball, Subtype.dist_eq, dist_amb_lt] at hW
    have hz := hW.2.2
    simp only [mid, pt0, topArc, archPt, dist_bump_zero] at hz
    norm_num at hz
  have hpt1_nU : pt1 ∈ Uᶜ := by
    intro hmem
    have hW := hUW hmem
    rw [Metric.mem_ball, Subtype.dist_eq, dist_amb_lt] at hW
    have hx := hW.1
    simp only [pt1, pt0, topArc] at hx
    norm_num at hx
  let O1 : Set Space := {q : Space | 0 < q.1.2.2 n}
  let A_n : Set Space := Subtype.val ⁻¹' (archPt n '' Set.Icc 0 1)
  let O2 : Set Space := A_nᶜ
  have hO1_open : IsOpen O1 := by
    have hcont : Continuous (fun q : Space => q.1.2.2 n) :=
      (BoundedContinuousFunction.continuous_eval_const n).comp
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
    exact isOpen_lt continuous_const hcont
  have hO2_open : IsOpen O2 := by
    have hcomp_amb : IsCompact (archPt n '' Set.Icc 0 1) :=
      isCompact_Icc.image (continuous_archPt n)
    have hclosed_amb : IsClosed (archPt n '' Set.Icc 0 1) := hcomp_amb.isClosed
    exact (hclosed_amb.preimage continuous_subtype_val).isOpen_compl
  have hcover : Uᶜ ⊆ O1 ∪ O2 := by
    intro q hq
    by_cases hqA : q ∈ A_n
    · left
      obtain ⟨s, hs, hqs⟩ := hqA
      have hs0 : s ≠ 0 := fun h0 => hq (by
        have : q = footL := Subtype.ext (hqs.symm.trans (by rw [h0, archPt_zero]; rfl))
        rwa [this])
      have hs1 : s ≠ 1 := fun h1 => hq (by
        have : q = footR := Subtype.ext (hqs.symm.trans (by rw [h1, archPt_one]; rfl))
        rwa [this])
      change 0 < q.1.2.2 n
      rw [← hqs]
      simp only [archPt, bump_apply, ↓reduceIte]
      exact lt_min (lt_of_le_of_ne hs.1 (Ne.symm hs0))
        (sub_pos.mpr (lt_of_le_of_ne hs.2 hs1))
    · exact Or.inr hqA
  have hne1 : (Uᶜ ∩ O1).Nonempty := by
    refine ⟨mid, hmid_nU, ?_⟩
    change 0 < mid.1.2.2 n
    simp [mid, archPt, bump_apply]
  have hne2 : (Uᶜ ∩ O2).Nonempty := by
    refine ⟨pt1, hpt1_nU, ?_⟩
    rintro ⟨s, hs, hqs⟩
    have h1 : leftPt n + s * (rightPt n - leftPt n) = 1 := by
      simpa [archPt, pt1, topArc] using congrArg Prod.fst hqs
    have hle : leftPt n + s * (rightPt n - leftPt n) ≤ 1 / 2 := by
      nlinarith [leftPt_lt_rightPt n, rightPt_le_half n, hs.2]
    linarith
  have hdisj : (Uᶜ ∩ (O1 ∩ O2)).Nonempty :=
    (hB_conn U hUB).2 O1 O2 hO1_open hO2_open hcover hne1 hne2
  obtain ⟨q, _, hq1, hq2⟩ := hdisj
  apply hq2
  rcases q.2 with (⟨t, _, h⟩ | ⟨t, _, h⟩) | harch
  · change 0 < q.1.2.2 n at hq1; rw [← h] at hq1; simp [topArc] at hq1
  · change 0 < q.1.2.2 n at hq1; rw [← h] at hq1; simp [botArc] at hq1
  · obtain ⟨k, s, hs, h⟩ := Set.mem_iUnion.mp harch
    change 0 < q.1.2.2 n at hq1; rw [← h] at hq1; simp only [archPt, bump_apply] at hq1
    by_cases hkn : n = k
    · subst hkn; exact ⟨s, hs, h⟩
    · rw [if_neg hkn] at hq1; linarith

end OMA.S_mo_168954

theorem OMA.solution : type_of% @OMA.S_mo_168954.main := OMA.S_mo_168954.w_main
