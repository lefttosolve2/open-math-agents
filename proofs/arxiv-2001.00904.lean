import OMAStatements.S_arxiv_2001_00904
import Mathlib

open Set in
lemma OMA.aux_interval (C : Set ℝ) (hoc : OrdConnected C) (hne : C.Nonempty) (hbb : BddBelow C)
    (hba : BddAbove C) (hv : sSup C ∉ C) :
    ∃ u v : ℝ, u < v ∧ (C = Ioo u v ∨ C = Ico u v) := by
  have hIoo : Ioo (sInf C) (sSup C) ⊆ C := by
    intro z hz
    obtain ⟨c1, hc1, hc1z⟩ := exists_lt_of_csInf_lt hne hz.1
    obtain ⟨c2, hc2, hc2z⟩ := exists_lt_of_lt_csSup hne hz.2
    exact hoc.out hc1 hc2 ⟨hc1z.le, hc2z.le⟩
  have hIco : C ⊆ Ico (sInf C) (sSup C) := by
    intro z hz
    refine ⟨csInf_le hbb hz, lt_of_le_of_ne (le_csSup hba hz) ?_⟩
    rintro rfl; exact hv hz
  obtain ⟨c, hc⟩ := hne
  have huv : sInf C < sSup C := lt_of_le_of_lt (hIco hc).1 (hIco hc).2
  refine ⟨sInf C, sSup C, huv, ?_⟩
  by_cases hu : sInf C ∈ C
  · right
    apply Subset.antisymm hIco
    intro z hz
    rcases hz.1.eq_or_lt with h | h
    · rw [← h]; exact hu
    · exact hIoo ⟨h, hz.2⟩
  · left
    apply Subset.antisymm _ hIoo
    intro z hz
    have h0 := hIco hz
    refine ⟨lt_of_le_of_ne h0.1 ?_, h0.2⟩
    rintro rfl; exact hu hz

open Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2001_00904.main := by
  intro γ hγ
  obtain ⟨S, hSdef⟩ : ∃ S : Set ℝ, S = {x ∈ Ico (0 : ℝ) 1 | 0 < γ x} := ⟨_, rfl⟩
  rw [← hSdef]
  have hS01 : S ⊆ Ico 0 1 := by rw [hSdef]; exact fun x hx => hx.1
  have hRO : ∀ x ∈ S, ∃ y, x < y ∧ Ico x y ⊆ S := by
    intro x hx
    rw [hSdef] at hx
    obtain ⟨hx01, hxpos⟩ := hx
    have h1 : ∀ᶠ z in nhdsWithin x (Ici x), 0 < γ z :=
      (hγ x hx01).eventually (lt_mem_nhds hxpos)
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp h1
    refine ⟨min u 1, lt_min hu hx01.2, ?_⟩
    intro z hz
    rw [hSdef]
    exact ⟨⟨hx01.1.trans hz.1, lt_of_lt_of_le hz.2 (min_le_right _ _)⟩,
      hsub ⟨hz.1, lt_of_lt_of_le hz.2 (min_le_left _ _)⟩⟩
  choose! y hy1 hy2 using hRO
  have hcomp : ∀ x ∈ S, Ico x (y x) ⊆ S.ordConnectedComponent x := by
    intro x hx z hz
    rw [mem_ordConnectedComponent, uIcc_of_le hz.1]
    exact fun w hw => hy2 x hx ⟨hw.1, lt_of_le_of_lt hw.2 hz.2⟩
  have hdisj : ∀ a ∈ S.ordConnectedSection, ∀ a' ∈ S.ordConnectedSection, a ≠ a' →
      Disjoint (S.ordConnectedComponent a) (S.ordConnectedComponent a') := by
    intro a ha a' ha' hne
    rw [Set.disjoint_left]
    intro z hz hz'
    apply hne
    apply eq_of_mem_ordConnectedSection_of_uIcc_subset ha ha'
    rw [mem_ordConnectedComponent] at hz hz'
    refine (uIcc_subset_uIcc_union_uIcc (b := z)).trans (union_subset hz ?_)
    rw [uIcc_comm]; exact hz'
  have hAS : S.ordConnectedSection ⊆ S := ordConnectedSection_subset
  have hcount : S.ordConnectedSection.Countable := by
    apply Set.PairwiseDisjoint.countable_of_Ioo (y := y)
    · intro a ha a' ha' hne
      exact (hdisj a ha a' ha' hne).mono (Ioo_subset_Ico_self.trans (hcomp a (hAS ha)))
        (Ioo_subset_Ico_self.trans (hcomp a' (hAS ha')))
    · intro a ha; exact hy1 a (hAS ha)
  refine ⟨S.ordConnectedSection, hcount.to_subtype, fun a => S.ordConnectedComponent a,
    ?_, ?_, ?_⟩
  · intro a a' hne
    exact hdisj a a.2 a' a'.2 (fun h => hne (Subtype.ext h))
  · rintro ⟨a, ha⟩
    have haS := hAS ha
    have hCS : S.ordConnectedComponent a ⊆ S := ordConnectedComponent_subset
    apply OMA.aux_interval (S.ordConnectedComponent a) inferInstance
      ⟨a, self_mem_ordConnectedComponent.mpr haS⟩
      ⟨0, fun z hz => (hS01 (hCS hz)).1⟩ ⟨1, fun z hz => (hS01 (hCS hz)).2.le⟩
    intro hv
    have hvS := hCS hv
    have hlt := hy1 _ hvS
    have hmid : (sSup (S.ordConnectedComponent a) + y (sSup (S.ordConnectedComponent a))) / 2 ∈
        S.ordConnectedComponent a := by
      rw [mem_ordConnectedComponent]
      refine (uIcc_subset_uIcc_union_uIcc (b := sSup (S.ordConnectedComponent a))).trans
        (union_subset (mem_ordConnectedComponent.mp hv) ?_)
      rw [uIcc_of_le (by linarith)]
      exact fun w hw => hy2 _ hvS ⟨hw.1, by linarith [hw.2]⟩
    have h2 := le_csSup (⟨1, fun z hz => (hS01 (hCS hz)).2.le⟩ :
      BddAbove (S.ordConnectedComponent a)) hmid
    linarith
  · ext x
    simp only [mem_iUnion]
    constructor
    · intro hx
      exact ⟨⟨ordConnectedProj S ⟨x, hx⟩, mem_range_self _⟩,
        mem_ordConnectedComponent_ordConnectedProj S ⟨x, hx⟩⟩
    · rintro ⟨a, ha⟩
      exact ordConnectedComponent_subset ha
