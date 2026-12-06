import OMAStatements.S_arxiv_2001_00904

open Set Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2001_00904.main := by
  classical
  intro γ hγ
  set S : Set ℝ := {x ∈ Ico (0 : ℝ) 1 | 0 < γ x}
  have hright : ∀ x ∈ S, ∃ δ > 0, Ico x (x + δ) ⊆ S := by
    intro x hx
    have hcont : ContinuousWithinAt γ (Ici x) x := hγ x hx.1
    have hmem : γ ⁻¹' Ioi 0 ∈ 𝓝[≥] x := hcont (Ioi_mem_nhds hx.2)
    rw [Metric.mem_nhdsWithin_iff] at hmem
    obtain ⟨ε, hε, hball⟩ := hmem
    set δ := min ε (1 - x)
    have hδ : 0 < δ := lt_min hε (by linarith [hx.1.2])
    refine ⟨δ, hδ, fun y hy => ?_⟩
    refine ⟨⟨by linarith [hx.1.1, hy.1], by linarith [hy.2, min_le_right ε (1 - x)]⟩, ?_⟩
    apply hball
    refine ⟨?_, hy.1⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hy.1])]
    linarith [hy.2, min_le_left ε (1 - x)]
  -- Equivalence relation on S: uIcc x y ⊆ S
  let comp (x : ℝ) : Set ℝ := {y ∈ S | uIcc x y ⊆ S}
  have hcomp_mem : ∀ x ∈ S, x ∈ comp x := fun x hx => ⟨hx, by simp [hx]⟩
  have huIcc_trans : ∀ a b c : ℝ, uIcc a c ⊆ uIcc a b ∪ uIcc b c := by
    intro a b c u hu
    have hu1 : min a c ≤ u := hu.1
    have hu2 : u ≤ max a c := hu.2
    rcases le_total u b with hub | hbu
    · rcases le_total a c with hac | hca
      · left; rw [min_eq_left hac] at hu1
        exact ⟨le_trans (min_le_left a b) hu1, le_trans hub (le_max_right a b)⟩
      · right; rw [min_eq_right hca] at hu1
        exact ⟨le_trans (min_le_right b c) hu1, le_trans hub (le_max_left b c)⟩
    · rcases le_total a c with hac | hca
      · right; rw [max_eq_right hac] at hu2
        exact ⟨le_trans (min_le_left b c) hbu, le_trans hu2 (le_max_right b c)⟩
      · left; rw [max_eq_left hca] at hu2
        exact ⟨le_trans (min_le_right a b) hbu, le_trans hu2 (le_max_left a b)⟩
  have hcomp_eq : ∀ x ∈ S, ∀ y ∈ comp x, comp y = comp x := by
    intro x hx y hy
    ext z
    simp only [comp, mem_setOf_eq]
    constructor
    · rintro ⟨hz, hyz⟩
      refine ⟨hz, fun w hw => ?_⟩
      rcases huIcc_trans x y z hw with h1 | h2
      · exact hy.2 h1
      · exact hyz h2
    · rintro ⟨hz, hxz⟩
      refine ⟨hz, fun w hw => ?_⟩
      rcases huIcc_trans y x z hw with h1 | h2
      · exact hy.2 (by rwa [uIcc_comm] at h1)
      · exact hxz h2
  -- Simpler characterization: each comp x is an interval Ioo a b or Ico a b with a < b
  have hcomp_int : ∀ x ∈ S, ∃ a b : ℝ, a < b ∧ (comp x = Ioo a b ∨ comp x = Ico a b) := by
    intro x hx
    have hbdd_above : BddAbove (comp x) := ⟨1, fun y hy => hy.1.1.2.le⟩
    have hbdd_below : BddBelow (comp x) := ⟨0, fun y hy => hy.1.1.1⟩
    have hne : (comp x).Nonempty := ⟨x, hcomp_mem x hx⟩
    set a := sInf (comp x)
    set b := sSup (comp x)
    obtain ⟨δ, hδ, hIco⟩ := hright x hx
    have hxd_mem : x + δ / 2 ∈ comp x := by
      refine ⟨hIco ⟨by linarith, by linarith⟩, fun w hw => ?_⟩
      have h1 : x ≤ w := by simpa [min_eq_left (by linarith : x ≤ x + δ / 2)] using hw.1
      have h2 : w ≤ x + δ / 2 := by simpa [max_eq_right (by linarith : x ≤ x + δ / 2)] using hw.2
      exact hIco ⟨h1, by linarith⟩
    have hab : a < b := by
      have ha : a ≤ x := csInf_le hbdd_below (hcomp_mem x hx)
      have hb : x + δ / 2 ≤ b := le_csSup hbdd_above hxd_mem
      linarith
    have hb_not_mem : b ∉ comp x := by
      intro hb
      obtain ⟨δ', hδ', hIco'⟩ := hright b hb.1
      have hbd_mem : b + δ' / 2 ∈ comp b := by
        refine ⟨hIco' ⟨by linarith, by linarith⟩, fun w hw => ?_⟩
        have h1 : b ≤ w := by simpa [min_eq_left (by linarith : b ≤ b + δ' / 2)] using hw.1
        have h2 : w ≤ b + δ' / 2 := by simpa [max_eq_right (by linarith : b ≤ b + δ' / 2)] using hw.2
        exact hIco' ⟨h1, by linarith⟩
      rw [hcomp_eq x hx b hb] at hbd_mem
      have hle : b + δ' / 2 ≤ b := le_csSup hbdd_above hbd_mem
      linarith
    have hIoo_sub : Ioo a b ⊆ comp x := by
      intro y hy
      obtain ⟨u, hu, huy⟩ := exists_lt_of_csInf_lt hne hy.1
      obtain ⟨v, hv, hyv⟩ := exists_lt_of_lt_csSup hne hy.2
      have hv_in_u : v ∈ comp u := by rwa [hcomp_eq x hx u hu]
      have hy_in_u : y ∈ comp u := by
        have hsub : uIcc u y ⊆ uIcc u v := by
          intro w hw
          have h1 : u ≤ w := by simpa [min_eq_left huy.le] using hw.1
          have h2 : w ≤ y := by simpa [max_eq_right huy.le] using hw.2
          exact ⟨by rw [min_eq_left (le_trans huy.le hyv.le)]; exact h1,
            by rw [max_eq_right (le_trans huy.le hyv.le)]; exact le_trans h2 hyv.le⟩
        exact ⟨hv_in_u.2 ⟨by rw [min_eq_left (le_trans huy.le hyv.le)]; exact huy.le,
          by rw [max_eq_right (le_trans huy.le hyv.le)]; exact hyv.le⟩, hsub.trans hv_in_u.2⟩
      rwa [hcomp_eq x hx u hu] at hy_in_u
    have hsub_Ico : comp x ⊆ Ico a b := by
      intro y hy
      refine ⟨csInf_le hbdd_below hy, lt_of_le_of_ne (le_csSup hbdd_above hy) ?_⟩
      intro heq; subst heq; exact hb_not_mem hy
    refine ⟨a, b, hab, ?_⟩
    by_cases ha : a ∈ comp x
    · right
      apply Subset.antisymm hsub_Ico
      intro y hy
      rcases eq_or_lt_of_le hy.1 with rfl | hlt
      · exact ha
      · exact hIoo_sub ⟨hlt, hy.2⟩
    · left
      apply Subset.antisymm
      · intro y hy
        have h1 := hsub_Ico hy
        exact ⟨lt_of_le_of_ne h1.1 (fun heq => ha (heq ▸ hy)), h1.2⟩
      · exact hIoo_sub
  -- Pick one rational representative in each equivalence class
  have hrat : ∀ x ∈ S, ∃ q : ℚ, (q : ℝ) ∈ comp x := by
    intro x hx
    obtain ⟨a, b, hab, hI | hI⟩ := hcomp_int x hx <;>
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hab
      refine ⟨q, ?_⟩
      rw [hI]
      exact ⟨by linarith, hq2⟩
  -- Even simpler: index by rational representatives via canonical choice on the set comp x!
  have hcanon : ∀ C : Set ℝ, (∃ x ∈ S, C = comp x) → ∃ q : ℚ, (q : ℝ) ∈ C := by
    rintro C ⟨x, hx, rfl⟩; exact hrat x hx
  let rep : Set ℝ → ℝ := fun C =>
    if h : ∃ x ∈ S, C = comp x then ((Classical.choose (hcanon C h) : ℚ) : ℝ) else 0
  let A' : Set ℝ := rep '' {C : Set ℝ | ∃ x ∈ S, C = comp x}
  have hA'_sub : A' ⊆ Set.range (Rat.cast : ℚ → ℝ) := by
    rintro _ ⟨C, hC, rfl⟩
    dsimp [rep]; change ∃ x ∈ S, C = comp x at hC; rw [dif_pos hC]
    exact ⟨_, rfl⟩
  have hA'_count : Countable A' := (Set.countable_range (Rat.cast : ℚ → ℝ)).mono hA'_sub
  have hA'_mem : ∀ r : A', r.val ∈ S := by
    rintro ⟨r, C, ⟨x, hx, rfl⟩, rfl⟩
    dsimp [rep]
    have hC : ∃ x' ∈ S, comp x = comp x' := ⟨x, hx, rfl⟩
    rw [dif_pos hC]
    exact (Classical.choose_spec (hcanon (comp x) hC)).1
  refine ⟨A', hA'_count, fun r => comp r.val, ?_, ?_, ?_⟩
  · intro r₁ r₂ hne
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have h1 := hcomp_eq r₁.val (hA'_mem r₁) z hz1
    have h2 := hcomp_eq r₂.val (hA'_mem r₂) z hz2
    have hcomp_eq12 : comp r₁.val = comp r₂.val := h1.symm.trans h2
    -- Both r₁ and r₂ are rep of their own component!
    have hrep : ∀ r : A', r.val = rep (comp r.val) := by
      rintro ⟨r, C, ⟨x, hx, rfl⟩, rfl⟩
      have hC : ∃ x' ∈ S, comp x = comp x' := ⟨x, hx, rfl⟩
      have hmem : rep (comp x) ∈ comp x := by
        dsimp [rep]; rw [dif_pos hC]; exact Classical.choose_spec (hcanon (comp x) hC)
      rw [hcomp_eq x hx _ hmem]
    apply hne
    apply Subtype.ext
    rw [hrep r₁, hrep r₂, hcomp_eq12]
  · intro r
    exact hcomp_int r.val (hA'_mem r)
  · ext x
    simp only [mem_iUnion]
    constructor
    · intro hx
      have hC : ∃ x' ∈ S, comp x = comp x' := ⟨x, hx, rfl⟩
      have hrA : rep (comp x) ∈ A' := ⟨comp x, hC, rfl⟩
      have hrmem : rep (comp x) ∈ comp x := by
        dsimp [rep]; rw [dif_pos hC]; exact Classical.choose_spec (hcanon (comp x) hC)
      refine ⟨⟨rep (comp x), hrA⟩, ?_⟩
      rw [hcomp_eq x hx _ hrmem]
      exact hcomp_mem x hx
    · rintro ⟨r, hxr⟩
      exact hxr.1
