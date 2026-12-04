import OMAStatements.S_mo_302993
open OMA.S_mo_302993
open Set

lemma mo302993_compact_separation {X : Type*} [MetricSpace X]
    {A B : Set X} (hA : IsCompact A) (hB : IsCompact B) (hAB : Disjoint A B) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ A, ∀ y ∈ B, r ≤ dist x y := by
  by_cases hn : (A ×ˢ B).Nonempty
  · obtain ⟨z, hz, hm⟩ :=
      (hA.prod hB).exists_isMinOn hn
        (continuous_dist.continuousOn : ContinuousOn (fun p : X × X => dist p.1 p.2) (A ×ˢ B))
    have hne : z.1 ≠ z.2 := by
      intro he
      exact (Set.disjoint_left.mp hAB hz.1) (he ▸ hz.2)
    refine ⟨dist z.1 z.2, dist_pos.mpr hne, ?_⟩
    intro x hx y hy
    exact hm (show (x, y) ∈ A ×ˢ B from ⟨hx, hy⟩)
  · exact ⟨1, zero_lt_one, fun x hx y hy => (hn ⟨(x, y), hx, hy⟩).elim⟩

lemma mo302993_two_arms {X : Type} [MetricSpace X] (hT : TreeLike X)
    {A B C : Set X} {p : X}
    (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C)
    (cA : IsConnected A) (cB : IsConnected B) (cC : IsConnected C)
    (hp : p ∉ A) (hBC : B ∩ C = {p})
    (hAB : (A ∩ B).Nonempty) (hAC : (A ∩ C).Nonempty) : False := by
  have hp' : p ∈ Aᶜ := hp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hA.isClosed.isOpen_compl p hp'
  let D := B \ Metric.ball p (r / 2)
  have hD : IsCompact D := hB.diff Metric.isOpen_ball
  have hDC : Disjoint D C := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hzc
    have hzp : z = p := by
      have hh : z ∈ B ∩ C := ⟨hz.1, hzc⟩
      simpa [hBC] using hh
    exact hz.2 (by simpa [hzp, Metric.mem_ball] using (half_pos hr))
  obtain ⟨d, hd, hdist⟩ := mo302993_compact_separation hD hC hDC
  obtain ⟨Y, m, f, htree, hf, _, hsmall⟩ :=
    hT (min (r / 2) d) (lt_min (half_pos hr) hd)
  letI : MetricSpace Y := m
  have hsep : (f '' A ∩ (f '' (B ∪ C))) ∩ (f '' B ∩ f '' C) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro z ⟨⟨⟨a, ha, haz⟩, _⟩, ⟨⟨b, hb, hbz⟩, ⟨c, hc, hcz⟩⟩⟩
    have hab := (hsmall a b (haz.trans hbz.symm)).trans_le (min_le_left _ _)
    have harp : r ≤ dist a p := by
      by_contra! h
      exact (hball (Metric.mem_ball.mpr h)) ha
    have hbD : b ∈ D := by
      refine ⟨hb, ?_⟩
      intro hbball
      have ht := dist_triangle a b p
      have hbp := Metric.mem_ball.mp hbball
      linarith
    have hbc := (hsmall b c (hbz.trans hcz.symm)).trans_le (min_le_right _ _)
    exact (not_lt_of_ge (hdist b hbD c hc)) hbc
  have hpn : (B ∩ C).Nonempty := ⟨p, by rw [hBC]; exact mem_singleton p⟩
  have hcon := htree.2.2.2 (f '' A) (f '' (B ∪ C))
    (hA.image hf) ((hB.union hC).image hf)
    (cA.image f hf.continuousOn) ((cB.union hpn cC).image f hf.continuousOn)
  have hcover : f '' A ∩ (f '' (B ∪ C)) ⊆ f '' B ∪ f '' C := by
    rw [Set.image_union]
    exact Set.inter_subset_right
  have hsplit := isPreconnected_iff_subset_of_disjoint_closed.mp hcon
    (f '' B) (f '' C) (hB.image hf).isClosed (hC.image hf).isClosed hcover hsep
  rcases hAB with ⟨x, hxA, hxB⟩
  rcases hAC with ⟨y, hyA, hyC⟩
  have hfx : f x ∈ f '' A ∩ (f '' (B ∪ C)) :=
    ⟨Set.mem_image_of_mem f hxA, Set.mem_image_of_mem f (Or.inl hxB)⟩
  have hfy : f y ∈ f '' A ∩ (f '' (B ∪ C)) :=
    ⟨Set.mem_image_of_mem f hyA, Set.mem_image_of_mem f (Or.inr hyC)⟩
  rcases hsplit with hl | hh
  · have hm : f y ∈ (f '' A ∩ (f '' (B ∪ C))) ∩ (f '' B ∩ f '' C) :=
      ⟨hfy, hl hfy, Set.mem_image_of_mem f hyC⟩
    simp [hsep] at hm
  · have hm : f x ∈ (f '' A ∩ (f '' (B ∪ C))) ∩ (f '' B ∩ f '' C) :=
      ⟨hfx, Set.mem_image_of_mem f hxB, hh hfx⟩
    simp [hsep] at hm

lemma mo302993_linear_interval {X : Type*} [TopologicalSpace X]
    {f : J → X} (hf : Continuous f) (hi : Function.Injective f)
    (u v q : J)
    (hs : ((u : ℝ) < q ∧ (v : ℝ) < q) ∨ ((q : ℝ) < u ∧ (q : ℝ) < v)) :
    ∃ A : Set X, IsCompact A ∧ IsConnected A ∧ f u ∈ A ∧ f v ∈ A ∧ f q ∉ A := by
  let l : ℝ := min (u : ℝ) (v : ℝ)
  let r : ℝ := max (u : ℝ) (v : ℝ)
  have hl : 0 ≤ l := le_min u.property.1 v.property.1
  have hr : r < 1 := max_lt u.property.2 v.property.2
  have hsub : Set.Icc l r ⊆ Set.Ico (0 : ℝ) 1 := Set.Icc_subset_Ico hl hr
  let g : Set.Icc l r → J := fun x => ⟨x.val, hsub x.property⟩
  have hg : Continuous g := continuous_subtype_val.subtype_mk _
  letI : CompactSpace (Set.Icc l r) := inferInstance
  have hlr : l ≤ r := le_trans (min_le_left _ _) (le_max_left _ _)
  letI : ConnectedSpace (Set.Icc l r) := by
    first
    | exact isConnected_iff_connectedSpace.mp (isConnected_Icc hlr)
    | exact (isConnected_Icc hlr).connectedSpace
    | exact?
  refine ⟨Set.range (f ∘ g), isCompact_range (hf.comp hg), isConnected_range (hf.comp hg),
    ?_, ?_, ?_⟩
  · exact ⟨⟨u.val, min_le_left _ _, le_max_left _ _⟩, rfl⟩
  · exact ⟨⟨v.val, min_le_right _ _, le_max_right _ _⟩, rfl⟩
  · rintro ⟨x, hx⟩
    have hq : (q : ℝ) ∈ Set.Icc l r := by
      have he : g x = q := hi hx
      exact (congrArg Subtype.val he) ▸ x.property
    rcases hs with h | h
    · exact (not_lt_of_ge hq.2) (max_lt h.1 h.2)
    · exact (not_lt_of_ge hq.1) (lt_min h.1 h.2)

theorem OMA.solution : type_of% @OMA.S_mo_302993.main := by
  rintro ⟨X, _, _, ⟨f, hf, hi, hsurj⟩, ⟨p, a, ha, hp⟩, ht⟩
  classical
  obtain ⟨q, hq⟩ := hsurj p
  choose t hts using fun i : Fin 3 => hsurj (a i oneI)
  have hne : ∀ i, (t i : ℝ) ≠ q := by
    intro i he
    have h : t i = q := Subtype.ext he
    have haeq : a i oneI = a i zeroI := by
      calc
        a i oneI = f (t i) := (hts i).symm
        _ = f q := congrArg f h
        _ = p := hq
        _ = a i zeroI := (ha i).2.symm
    have hz : oneI = zeroI := (ha i).1.2 haeq
    have hz' : (1 : ℝ) = 0 := congrArg Subtype.val hz
    norm_num at hz'
  have forbid : ∀ i j, i ≠ j →
      (((t i : ℝ) < q ∧ (t j : ℝ) < q) ∨ ((q : ℝ) < t i ∧ (q : ℝ) < t j)) → False := by
    intro i j hij hs
    obtain ⟨A, hA, cA, hiA, hjA, hpA⟩ := mo302993_linear_interval hf hi (t i) (t j) q hs
    rw [hts i] at hiA
    rw [hts j] at hjA
    rw [hq] at hpA
    exact mo302993_two_arms ht hA (isCompact_range (ha i).1.1) (isCompact_range (ha j).1.1)
      cA (isConnected_range (ha i).1.1) (isConnected_range (ha j).1.1) hpA (hp i j hij)
      ⟨a i oneI, hiA, ⟨oneI, rfl⟩⟩ ⟨a j oneI, hjA, ⟨oneI, rfl⟩⟩
  rcases lt_or_gt_of_ne (hne 0) with h0 | h0
  · rcases lt_or_gt_of_ne (hne 1) with h1 | h1
    · exact forbid 0 1 (by decide) (Or.inl ⟨h0, h1⟩)
    · rcases lt_or_gt_of_ne (hne 2) with h2 | h2
      · exact forbid 0 2 (by decide) (Or.inl ⟨h0, h2⟩)
      · exact forbid 1 2 (by decide) (Or.inr ⟨h1, h2⟩)
  · rcases lt_or_gt_of_ne (hne 1) with h1 | h1
    · rcases lt_or_gt_of_ne (hne 2) with h2 | h2
      · exact forbid 1 2 (by decide) (Or.inl ⟨h1, h2⟩)
      · exact forbid 0 2 (by decide) (Or.inr ⟨h0, h2⟩)
    · exact forbid 0 1 (by decide) (Or.inr ⟨h0, h1⟩)
