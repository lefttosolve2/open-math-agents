import OMAStatements.S_arxiv_2008_08510

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_08510.main := by
  intro b f hf hf0 hfb hex hder
  have hopen : IsOpen (Set.Ioo (0 : ℝ) b) := isOpen_Ioo
  have hcont : ContinuousOn f (Set.Ioo 0 b) := hf.continuousOn
  have hdcont : ContinuousOn (deriv f) (Set.Ioo 0 b) :=
    hf.continuousOn_deriv_of_isOpen hopen le_rfl
  have hdiff : DifferentiableOn ℝ f (Set.Ioo 0 b) := hf.differentiableOn one_ne_zero
  -- near a root, f is strictly decreasing
  have hloc : ∀ r ∈ Set.Ioo (0 : ℝ) b, f r = 0 → ∃ ε > 0,
      Metric.ball r ε ⊆ Set.Ioo 0 b ∧ StrictAntiOn f (Metric.ball r ε) := by
    intro r hr hfr
    have hd := hder r hr hfr
    have hnhds : {x | deriv f x < 0} ∩ Set.Ioo 0 b ∈ nhds r := by
      have h1 : ∀ᶠ x in nhds r, deriv f x < 0 :=
        ((hdcont r hr).continuousAt (hopen.mem_nhds hr)).eventually (gt_mem_nhds hd)
      exact Filter.inter_mem h1 (hopen.mem_nhds hr)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨ε, hε, fun x hx => (hball hx).2, ?_⟩
    apply strictAntiOn_of_deriv_neg (convex_ball r ε)
    · exact hcont.mono (fun x hx => (hball hx).2)
    · intro x hx
      rw [interior_eq_iff_isOpen.mpr Metric.isOpen_ball] at hx
      exact (hball hx).1
  obtain ⟨x0, hx0, hfx0⟩ := hex
  refine ⟨x0, ⟨hx0, hfx0⟩, ?_⟩
  -- no two roots x < y
  have key : ∀ x y, x ∈ Set.Ioo (0 : ℝ) b → f x = 0 → y ∈ Set.Ioo (0 : ℝ) b → f y = 0 →
      ¬ x < y := by
    intro x y hx hfx hy hfy hxy
    obtain ⟨ε, hε, hεsub, hεanti⟩ := hloc x hx hfx
    set a := x + min ε (y - x) / 2 with ha
    have hmin : 0 < min ε (y - x) := lt_min hε (by linarith)
    have hxa : x < a := by rw [ha]; linarith
    have hay : a < y := by
      have := min_le_right ε (y - x); rw [ha]; linarith
    have haball : a ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
      have := min_le_left ε (y - x); linarith
    have hfa : f a < 0 := by
      rw [← hfx]; exact hεanti (Metric.mem_ball_self hε) haball hxa
    have hsub : Set.Icc a y ⊆ Set.Ioo 0 b := fun t ht =>
      ⟨by linarith [hx.1, ht.1], by linarith [hy.2, ht.2]⟩
    set S := {t | t ∈ Set.Icc a y ∧ 0 ≤ f t} with hS
    have hSclosed : IsClosed S := by
      have := (hcont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_Ici (a := (0 : ℝ)))
      have hSeq : S = Set.Icc a y ∩ f ⁻¹' Set.Ici 0 := rfl
      rw [hSeq]; exact this
    have hyS : y ∈ S := ⟨⟨hay.le, le_rfl⟩, hfy.ge⟩
    have hSne : S.Nonempty := ⟨y, hyS⟩
    have hSbdd : BddBelow S := ⟨a, fun t ht => ht.1.1⟩
    set z := sInf S with hz
    have hzS : z ∈ S := hSclosed.csInf_mem hSne hSbdd
    have hzle : ∀ t ∈ S, z ≤ t := fun t ht => csInf_le hSbdd ht
    have haz : a < z := by
      rcases eq_or_lt_of_le hzS.1.1 with h | h
      · exfalso; have := hzS.2; rw [← h] at this; linarith
      · exact h
    have hzIoo : z ∈ Set.Ioo 0 b := hsub hzS.1
    -- f z = 0 by the intermediate value theorem
    have hfz : f z = 0 := by
      rcases eq_or_lt_of_le hzS.2 with h | h
      · exact h.symm
      · exfalso
        have hcz : ContinuousOn f (Set.Icc a z) :=
          hcont.mono (fun t ht => hsub ⟨ht.1, ht.2.trans hzS.1.2⟩)
        obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc haz.le hcz ⟨hfa.le, h.le⟩
        have hcS : c ∈ S := ⟨⟨hc.1, hc.2.trans hzS.1.2⟩, hfc.ge⟩
        have := hzle c hcS
        have hcz' : c = z := le_antisymm hc.2 this
        rw [hcz'] at hfc; linarith
    obtain ⟨δ, hδ, -, hδanti⟩ := hloc z hzIoo hfz
    set u := z - min δ (z - a) / 2 with hu
    have hmin2 : 0 < min δ (z - a) := lt_min hδ (by linarith)
    have huz : u < z := by rw [hu]; linarith
    have hau : a < u := by
      have := min_le_right δ (z - a); rw [hu]; linarith
    have huball : u ∈ Metric.ball z δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
      have := min_le_left δ (z - a); linarith
    have hfu : 0 < f u := by
      rw [← hfz]; exact hδanti huball (Metric.mem_ball_self hδ) huz
    have huS : u ∈ S := ⟨⟨hau.le, (huz.le.trans hzS.1.2)⟩, hfu.le⟩
    have := hzle u huS
    linarith
  intro y ⟨hy, hfy⟩
  rcases lt_trichotomy y x0 with h | h | h
  · exact absurd h (key y x0 hy hfy hx0 hfx0)
  · exact h
  · exact absurd h (key x0 y hx0 hfx0 hy hfy)
