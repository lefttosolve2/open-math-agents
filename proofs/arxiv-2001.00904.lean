import OMAStatements.S_arxiv_2001_00904

open Set

theorem OMA.S_arxiv_2001_00904.interval_of_right_extension {s : Set ℝ}
    (hne : s.Nonempty) (hlower : BddBelow s) (hupper : BddAbove s)
    (hconn : s.OrdConnected) (hnext : ∀ x ∈ s, ∃ y ∈ s, x < y) :
    sInf s < sSup s ∧ Ioo (sInf s) (sSup s) ⊆ s ∧
      (s = Ioo (sInf s) (sSup s) ∨ s = Ico (sInf s) (sSup s)) := by
  have hlt (x : ℝ) (hx : x ∈ s) : x < sSup s := by
    obtain ⟨y, hy, hxy⟩ := hnext x hx
    exact hxy.trans_le (le_csSup hupper hy)
  have hconnected : IsConnected s := ⟨hne, hconn.isPreconnected⟩
  have hinside : Ioo (sInf s) (sSup s) ⊆ s :=
    hconnected.Ioo_csInf_csSup_subset hlower hupper
  obtain ⟨x, hx⟩ := hne
  refine ⟨(csInf_le hlower hx).trans_lt (hlt x hx), hinside, ?_⟩
  by_cases ha : sInf s ∈ s
  · right
    refine Subset.antisymm (fun z hz => ⟨csInf_le hlower hz, hlt z hz⟩) ?_
    intro z hz
    rcases eq_left_or_mem_Ioo_of_mem_Ico hz with rfl | hz'
    · exact ha
    · exact hinside hz'
  · left
    refine Subset.antisymm ?_ hinside
    intro z hz
    exact ⟨lt_of_le_of_ne (csInf_le hlower hz) (fun heq => ha (heq.symm ▸ hz)), hlt z hz⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2001_00904.main := by
  classical
  intro γ hγ
  let S : Set ℝ := {x ∈ Ico (0 : ℝ) 1 | 0 < γ x}
  have hright (x : ℝ) (hx : x ∈ S) : ∃ b > x, Ico x b ⊆ S := by
    have hpos : γ ⁻¹' Ioi (0 : ℝ) ∈ nhdsWithin x (Ici x) :=
      (hγ x hx.1).tendsto.eventually_mem (Ioi_mem_nhds hx.2)
    obtain ⟨b, hb, hsub⟩ :=
      (mem_nhdsGE_iff_exists_mem_Ioc_Ico_subset hx.1.2).1 hpos
    exact ⟨b, hb.1, fun y hy => ⟨⟨hx.1.1.trans hy.1, hy.2.trans_le hb.2⟩, hsub hy⟩⟩
  let C : ℝ → Set ℝ := ordConnectedComponent S
  have hnext (x y : ℝ) (hy : y ∈ C x) : ∃ z ∈ C x, y < z := by
    obtain ⟨b, hb, hsub⟩ := hright y (ordConnectedComponent_subset hy)
    obtain ⟨z, hyz, hzb⟩ := exists_between hb
    refine ⟨z, mem_ordConnectedComponent_trans hy ?_, hyz⟩
    rw [mem_ordConnectedComponent, uIcc_of_le hyz.le]
    exact fun w hw => hsub ⟨hw.1, hw.2.trans_lt hzb⟩
  let A : Set ℝ := ordConnectedSection S
  let J : A → Set ℝ := fun i => C i
  have hi (i : A) : (i : ℝ) ∈ S := ordConnectedSection_subset i.property
  have hbdd (x : ℝ) : BddBelow (C x) ∧ BddAbove (C x) := by
    refine ⟨⟨0, ?_⟩, ⟨1, ?_⟩⟩
    · intro y hy
      exact (show y ∈ S from ordConnectedComponent_subset hy).1.1
    · intro y hy
      exact (show y ∈ S from ordConnectedComponent_subset hy).1.2.le
  have hinterval (i : A) :
      sInf (J i) < sSup (J i) ∧ Ioo (sInf (J i)) (sSup (J i)) ⊆ J i ∧
        (J i = Ioo (sInf (J i)) (sSup (J i)) ∨ J i = Ico (sInf (J i)) (sSup (J i))) :=
    OMA.S_arxiv_2001_00904.interval_of_right_extension
      ⟨(i : ℝ), self_mem_ordConnectedComponent.2 (hi i)⟩
      (hbdd i).1 (hbdd i).2 (by infer_instance) (hnext i)
  have hdisjoint : Pairwise fun i j => Disjoint (J i) (J j) := by
    intro i j hij
    refine disjoint_left.2 (fun y hyi hyj => hij (Subtype.ext ?_))
    exact eq_of_mem_ordConnectedSection_of_uIcc_subset i.property j.property
      (mem_ordConnectedComponent_trans hyi (mem_ordConnectedComponent_comm.1 hyj))
  have hrat (i : A) : ∃ q : ℚ, (q : ℝ) ∈ J i := by
    obtain ⟨q, hleft, hright⟩ := exists_rat_btwn (hinterval i).1
    exact ⟨q, (hinterval i).2.1 ⟨hleft, hright⟩⟩
  choose q hq using hrat
  have hq_injective : Function.Injective q := by
    intro i j heq
    by_contra hij
    apply disjoint_left.1 (hdisjoint hij) (hq i)
    rw [heq]
    exact hq j
  refine ⟨A, hq_injective.countable, J, hdisjoint, ?_, ?_⟩
  · intro i
    exact ⟨sInf (J i), sSup (J i), (hinterval i).1, (hinterval i).2.2⟩
  · change S = ⋃ i, J i
    ext x
    constructor
    · intro hx
      let y : S := ⟨x, hx⟩
      let i : A := ⟨ordConnectedProj S y, mem_range_self y⟩
      exact mem_iUnion.2 ⟨i, mem_ordConnectedComponent_ordConnectedProj S y⟩
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.1 hx
      exact ordConnectedComponent_subset hxi
