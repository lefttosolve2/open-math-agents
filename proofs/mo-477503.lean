import OMAStatements.S_mo_477503

open OMA.S_mo_477503

private theorem boundary_mem {tiles : Finset Rect} {t : Rect} (ht : t ∈ tiles) :
    t.OnGrid (grid tiles) := by
  classical
  simp only [Rect.OnGrid, grid, Finset.mem_union]
  exact ⟨Or.inl (Or.inl (Or.inl (Finset.mem_image_of_mem _ ht))),
    Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem _ ht))),
    Or.inl (Or.inr (Finset.mem_image_of_mem _ ht)),
    Or.inr (Finset.mem_image_of_mem _ ht)⟩

private theorem roundAxis {g : Finset ℝ} {a b : ℝ}
    (ha : ∃ z ∈ g, z ≤ a) (hb : ∃ z ∈ g, b ≤ z) :
    ∃ l ∈ g, ∃ u ∈ g, l ≤ a ∧ b ≤ u ∧
      (∀ z ∈ g, z ≤ a → z ≤ l) ∧ (∀ z ∈ g, b ≤ z → u ≤ z) := by
  classical
  let lower := g.filter fun z => z ≤ a
  let upper := g.filter fun z => b ≤ z
  obtain ⟨x, hx, hxa⟩ := ha
  obtain ⟨y, hy, hby⟩ := hb
  have hl : lower.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, hxa⟩⟩
  have hu : upper.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hy, hby⟩⟩
  have hl' := Finset.mem_filter.mp (Finset.max'_mem lower hl)
  have hu' := Finset.mem_filter.mp (Finset.min'_mem upper hu)
  exact ⟨lower.max' hl, hl'.1, upper.min' hu, hu'.1, hl'.2, hu'.2,
    fun z hz hza => Finset.le_max' lower z (Finset.mem_filter.mpr ⟨hz, hza⟩),
    fun z hz hbz => Finset.min'_le upper z (Finset.mem_filter.mpr ⟨hz, hbz⟩)⟩

private theorem withinRounded {g : Finset ℝ} {a b l u x c d : ℝ}
    (hl : ∀ z ∈ g, z ≤ a → z ≤ l) (hu : ∀ z ∈ g, b ≤ z → u ≤ z)
    (hx : x ∈ Set.Icc l u) (hc : c ∈ g) (hd : d ∈ g)
    (hy : max a (min x b) ∈ Set.Icc c d) : x ∈ Set.Icc c d := by
  constructor
  · by_contra! h
    have hca : c ≤ a := by
      rcases le_total a (min x b) with ha | ha
      · have hc' : c ≤ min x b := by simpa [max_eq_right ha] using hy.1
        exact (h.not_ge (hc'.trans (min_le_left _ _))).elim
      · simpa [max_eq_left ha] using hy.1
    exact h.not_ge ((hl c hc hca).trans hx.1)
  · by_contra! h
    have hm : min x b ≤ d := (le_max_right _ _).trans hy.2
    have hbd : b ≤ d := by
      rcases le_total x b with hab | hab
      · have hx' : x ≤ d := by simpa [min_eq_left hab] using hm
        exact (h.not_ge hx').elim
      · simpa [min_eq_right hab] using hm
    exact h.not_ge (hx.2.trans (hu d hd hbd))

private theorem snap {tiles : Finset Rect} {r : Rect}
    (hr : r.Valid) (hsub : r.points ⊆ region tiles) :
    ∃ s : Rect, s.Valid ∧ s.OnGrid (grid tiles) ∧
      r.points ⊆ s.points ∧ s.points ⊆ region tiles := by
  have hll : (r.left, r.bottom) ∈ r.points := ⟨⟨le_rfl, hr.1⟩, ⟨le_rfl, hr.2⟩⟩
  have huu : (r.right, r.top) ∈ r.points := ⟨⟨hr.1, le_rfl⟩, ⟨hr.2, le_rfl⟩⟩
  obtain ⟨q, hq, hqll⟩ := Set.mem_iUnion₂.mp (hsub hll)
  obtain ⟨p, hp, hpuu⟩ := Set.mem_iUnion₂.mp (hsub huu)
  obtain ⟨lx, hlx, ux, hux, ha, hb, hfloorx, hceilx⟩ :=
    roundAxis ⟨q.left, (boundary_mem hq).1, hqll.1.1⟩
      ⟨p.right, (boundary_mem hp).2.1, hpuu.1.2⟩
  obtain ⟨ly, hly, uy, huy, hc, hd, hfloory, hceily⟩ :=
    roundAxis ⟨q.bottom, (boundary_mem hq).2.2.1, hqll.2.1⟩
      ⟨p.top, (boundary_mem hp).2.2.2, hpuu.2.2⟩
  refine ⟨⟨lx, ux, ly, uy⟩, ⟨ha.trans (hr.1.trans hb), hc.trans (hr.2.trans hd)⟩,
    ⟨hlx, hux, hly, huy⟩, ?_, ?_⟩
  · intro z hz
    exact ⟨⟨ha.trans hz.1.1, hz.1.2.trans hb⟩, ⟨hc.trans hz.2.1, hz.2.2.trans hd⟩⟩
  · intro z hz
    let w := (max r.left (min z.1 r.right), max r.bottom (min z.2 r.top))
    have hw : w ∈ r.points :=
      ⟨⟨le_max_left _ _, max_le hr.1 (min_le_right _ _)⟩,
        ⟨le_max_left _ _, max_le hr.2 (min_le_right _ _)⟩⟩
    obtain ⟨t, ht, hwt⟩ := Set.mem_iUnion₂.mp (hsub hw)
    obtain ⟨hL, hR, hB, hT⟩ := boundary_mem ht
    exact Set.mem_iUnion₂.mpr ⟨t, ht,
      withinRounded hfloorx hceilx hz.1 hL hR hwt.1,
      withinRounded hfloory hceily hz.2 hB hT hwt.2⟩

theorem OMA.solution : type_of% @OMA.S_mo_477503.main := by
  classical
  intro tiles k
  let g := grid tiles
  let catalogue : Finset Rect :=
    ((g ×ˢ g) ×ˢ (g ×ˢ g)).image fun p => ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  have hcatalogue (r : Rect) : r ∈ catalogue ↔ r.OnGrid g := by
    rcases r with ⟨l, u, b, t⟩
    constructor
    · intro h
      obtain ⟨⟨⟨l', u'⟩, b', t'⟩, hp, he⟩ := Finset.mem_image.mp h
      cases he
      have hv := Finset.mem_product.mp hp
      exact ⟨(Finset.mem_product.mp hv.1).1, (Finset.mem_product.mp hv.1).2,
        (Finset.mem_product.mp hv.2).1, (Finset.mem_product.mp hv.2).2⟩
    · rintro ⟨hl, hu, hb, ht⟩
      exact Finset.mem_image.mpr ⟨((l, u), (b, t)),
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hl, hu⟩,
          Finset.mem_product.mpr ⟨hb, ht⟩⟩, rfl⟩
  let options := catalogue.powerset.filter (feasible tiles k)
  have hnonempty : options.Nonempty := ⟨∅, by simp [options, feasible]⟩
  obtain ⟨best, hbest, hopt⟩ :=
    Finset.exists_max_image options (fun f => MeasureTheory.volume (region f)) hnonempty
  have hbest' := Finset.mem_filter.mp hbest
  refine ⟨best, hbest'.2, fun r hr => (hcatalogue r).mp
    (Finset.mem_powerset.mp hbest'.1 hr), ?_⟩
  intro cover hcover
  have hext (r : {r // r ∈ cover}) := snap (hcover.2 r r.2).1 (hcover.2 r r.2).2
  choose f hf using hext
  let cover' := cover.attach.image f
  have hmem : cover' ∈ options := by
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_powerset.mpr
      intro s hs
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hs
      exact (hcatalogue _).mpr (hf r).2.1
    · refine ⟨Finset.card_image_le.trans ?_, ?_⟩
      · simpa using hcover.1
      · intro s hs
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hs
        exact ⟨(hf r).1, (hf r).2.2.2⟩
  have hsub : region cover ⊆ region cover' := by
    intro z hz
    obtain ⟨r, hr, hzr⟩ := Set.mem_iUnion₂.mp hz
    let r' : {r // r ∈ cover} := ⟨r, hr⟩
    exact Set.mem_iUnion₂.mpr ⟨f r', Finset.mem_image.mpr ⟨r', by simp, rfl⟩,
      (hf r').2.2.1 hzr⟩
  exact (MeasureTheory.measure_mono hsub).trans (hopt cover' hmem)
