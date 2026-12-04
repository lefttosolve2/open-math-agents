import OMAStatements.S_arxiv_2001_00904
import Mathlib

open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2001_00904.main := by
  intro γ hγ
  set P := {x ∈ Ico (0 : ℝ) 1 | 0 < γ x} with hPdef
  -- right neighbourhoods
  have hright : ∀ x ∈ P, ∃ u, x < u ∧ Ico x u ⊆ P := by
    intro x hx
    obtain ⟨⟨hx0, hx1⟩, hxp⟩ := hx
    have hev : ∀ᶠ y in 𝓝[≥] x, 0 < γ y := (hγ x ⟨hx0, hx1⟩).eventually (lt_mem_nhds hxp)
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hev
    refine ⟨min u 1, lt_min hu hx1, fun y hy => ⟨⟨hx0.trans hy.1, lt_of_lt_of_le hy.2 (min_le_right _ _)⟩,
      hsub ⟨hy.1, lt_of_lt_of_le hy.2 (min_le_left _ _)⟩⟩⟩
  have hPsub : P ⊆ Ico 0 1 := fun x hx => hx.1
  -- components
  let A : Set (Set ℝ) := {C | ∃ x ∈ P, C = connectedComponentIn P x}
  have hcompsub : ∀ C ∈ A, C ⊆ P := by
    rintro C ⟨x, hx, rfl⟩
    exact connectedComponentIn_subset _ _
  have hbig : ∀ x ∈ P, ∃ u, x < u ∧ Ico x u ⊆ connectedComponentIn P x := by
    intro x hx
    obtain ⟨u, hxu, hsub⟩ := hright x hx
    exact ⟨u, hxu, (isPreconnected_Ico).subset_connectedComponentIn ⟨le_refl x, hxu⟩ hsub⟩
  have hrat : ∀ C : A, ∃ q : ℚ, (q : ℝ) ∈ C.val := by
    rintro ⟨C, x, hx, rfl⟩
    obtain ⟨u, hxu, hsub⟩ := hbig x hx
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hxu
    exact ⟨q, hsub ⟨hq1.le, hq2⟩⟩
  choose qf hqf using hrat
  have hdisj : ∀ C D : A, (∃ z, z ∈ C.val ∧ z ∈ D.val) → C = D := by
    rintro ⟨C, x, hx, rfl⟩ ⟨D, y, hy, rfl⟩ ⟨z, hzC, hzD⟩
    apply Subtype.ext
    simp only
    rw [connectedComponentIn_eq hzC, connectedComponentIn_eq hzD]
  have hinj : Function.Injective qf := by
    intro C D h
    apply hdisj
    exact ⟨_, hqf C, h ▸ hqf D⟩
  have hshape : ∀ x ∈ P, ∃ a b : ℝ, a < b ∧
      (connectedComponentIn P x = Ioo a b ∨ connectedComponentIn P x = Ico a b) := by
    intro x hx
    set K := connectedComponentIn P x with hK
    have hKP : K ⊆ P := connectedComponentIn_subset _ _
    have hxK : x ∈ K := mem_connectedComponentIn hx
    have hpre : IsPreconnected K := isPreconnected_connectedComponentIn
    have hbddA : BddAbove K := ⟨1, fun y hy => (hPsub (hKP hy)).2.le⟩
    have hbddB : BddBelow K := ⟨0, fun y hy => (hPsub (hKP hy)).1⟩
    obtain ⟨u, hxu, hsub⟩ := hbig x hx
    have hlt : sInf K < sSup K := by
      have h1 : sInf K ≤ x := csInf_le hbddB hxK
      have h2 : (x + u) / 2 ≤ sSup K := le_csSup hbddA (hsub ⟨by linarith, by linarith⟩)
      linarith
    -- the supremum is not attained
    have hsupnot : sSup K ∉ K := by
      intro hb
      obtain ⟨v, hbv, hsubv⟩ := hright (sSup K) (hKP hb)
      have hU : IsPreconnected (K ∪ Ico (sSup K) v) :=
        hpre.union (sSup K) hb ⟨le_refl _, hbv⟩ isPreconnected_Ico
      have hUsub : K ∪ Ico (sSup K) v ⊆ K :=
        hU.subset_connectedComponentIn (Or.inl hxK) (union_subset hKP hsubv)
      have hm : (sSup K + v) / 2 ∈ K := hUsub (Or.inr ⟨by linarith, by linarith⟩)
      have := le_csSup hbddA hm
      linarith
    have hmem := hpre.mem_intervals
    have hax : sInf K ≤ x := csInf_le hbddB hxK
    have hxb : x ≤ sSup K := le_csSup hbddA hxK
    have hx01 := hPsub (hKP hxK)
    have hK01 : ∀ y ∈ K, 0 ≤ y ∧ y < 1 := fun y hy => hPsub (hKP hy)
    set lo := sInf K with hlo
    set hi := sSup K with hhi
    clear_value lo hi
    simp only [mem_insert_iff, mem_singleton_iff] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h
    · exact absurd (h ▸ (right_mem_Icc.mpr hlt.le)) hsupnot
    · exact ⟨_, _, hlt, Or.inr h⟩
    · exact absurd (h ▸ (right_mem_Ioc.mpr hlt)) hsupnot
    · exact ⟨_, _, hlt, Or.inl h⟩
    · exfalso
      have h3 := (hK01 (x + 2) (h ▸ (show x + 2 ∈ Ici lo by simp only [mem_Ici]; linarith))).2
      linarith [hx01.1]
    · exfalso
      have h3 := (hK01 (x + 2) (h ▸ (show x + 2 ∈ Ioi lo by simp only [mem_Ioi]; linarith))).2
      linarith [hx01.1]
    · exfalso
      have h3 := (hK01 (x - 1) (h ▸ (show x - 1 ∈ Iic hi by simp only [mem_Iic]; linarith))).1
      linarith [hx01.2]
    · exfalso
      have h3 := (hK01 (x - 1) (h ▸ (show x - 1 ∈ Iio hi by simp only [mem_Iio]; linarith))).1
      linarith [hx01.2]
    · exfalso
      have h3 := (hK01 2 (h ▸ mem_univ _)).2
      linarith
    · exfalso
      rw [h] at hxK
      exact hxK
  have hcc : ∀ C : A, connectedComponentIn P (qf C : ℝ) = C.val := by
    rintro ⟨C, x, hx, rfl⟩
    exact (connectedComponentIn_eq (hqf ⟨_, x, hx, rfl⟩)).symm
  have hqP : ∀ C : A, (qf C : ℝ) ∈ P := fun C => hcompsub C.val C.property (hqf C)
  haveI : Countable A := hinj.countable
  let R : Set ℝ := range (fun C : A => ((qf C : ℚ) : ℝ))
  haveI : Countable R := (Set.countable_range _).to_subtype
  refine ⟨R, inferInstance, fun t => connectedComponentIn P t.val, ?_, ?_, ?_⟩
  · rintro ⟨t, C, rfl⟩ ⟨t', C', rfl⟩ hne
    rw [Set.disjoint_left]
    intro z hz hz'
    simp only at hz hz'
    apply hne
    have e : C = C' := by
      apply hdisj
      exact ⟨z, (hcc C) ▸ hz, (hcc C') ▸ hz'⟩
    subst e
    rfl
  · rintro ⟨t, C, rfl⟩
    exact hshape _ (hqP C)
  · ext y
    simp only [mem_iUnion]
    constructor
    · intro hy
      let C : A := ⟨connectedComponentIn P y, y, hy, rfl⟩
      refine ⟨⟨(qf C : ℝ), C, rfl⟩, ?_⟩
      show y ∈ connectedComponentIn P (qf C : ℝ)
      rw [hcc C]
      exact mem_connectedComponentIn hy
    · rintro ⟨t, hy⟩
      exact connectedComponentIn_subset _ _ hy
