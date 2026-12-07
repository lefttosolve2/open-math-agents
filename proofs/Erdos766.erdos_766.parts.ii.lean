import FormalConjectures.ErdosProblems.«766»

open Erdos766 SimpleGraph

private lemma ef {V : Type*} {G : SimpleGraph V} {s : Set (Sym2 V)}
    (hs : s ⊆ G.edgeSet) : (fromEdgeSet s).edgeSet = s := by
  ext; simp; exact fun h => G.not_isDiag_of_mem_edgeSet (hs h)

private lemma sw {V : Type*} {G : SimpleGraph V} {l : ℕ}
    (hl : l ≤ G.edgeSet.ncard) : ∃ H ≤ G, H.edgeSet.ncard = l := by
  obtain ⟨s, hs, rfl⟩ := Set.exists_subset_card_eq hl
  exact ⟨fromEdgeSet s, by rwa [← edgeSet_subset_edgeSet, ef hs], by rw [ef hs]⟩

theorem OMA.solution : type_of% @Erdos766.erdos_766.parts.ii := by
  intro k
  filter_upwards [Filter.eventually_ge_atTop k] with n hn l _ l' ⟨h1, h2⟩ hll'
  have hc : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard ∈ {t | ∀ G : SimpleGraph (Fin n), G.edgeSet.ncard = t →
      ∃ H : SimpleGraph (Fin k), H.edgeSet.ncard = l' ∧ H ⊑ G} := fun G hG => by
    obtain ⟨H, -, hH⟩ := sw (G := (⊤ : SimpleGraph (Fin k))) (l := l') (by
      simp [Sym2.ncard_diagSet_compl]; rw [Nat.choose_two_right, Nat.mul_sub_one, ← Nat.pow_two]; omega)
    exact ⟨H, hH, edgeSet_injective (Set.eq_of_subset_of_ncard_le (edgeSet_mono le_top) hG.ge) ▸
      isContained_top_iff.mpr ⟨Fin.castLEEmb hn⟩⟩
  let m := forcingNumber n k l'
  have hforce : m ∈ _ := Nat.sInf_mem ⟨_, hc⟩
  have hmpos : 0 < m := by
    by_contra! h
    obtain ⟨H, hH, hcopy⟩ := hforce ⊥ (by simp; omega)
    exact free_bot (by rintro rfl; simp at hH; omega) hcopy
  suffices forcingNumber n k l ≤ m - 1 by omega
  refine forcingNumber_le fun G hG => ?_
  obtain ⟨s, hGs, hstop, hs⟩ := Set.exists_subsuperset_card_eq (edgeSet_mono le_top)
    (show G.edgeSet.ncard ≤ m by omega) (Nat.sInf_le hc)
  obtain ⟨H, hH, hcopy⟩ := hforce (fromEdgeSet s) (by rwa [ef hstop])
  obtain ⟨f, hf⟩ := isContained_iff_exists_le_comap.mp hcopy
  have hcount : H.edgeSet.ncard ≤ (s \ G.edgeSet).ncard + (G.comap f).edgeSet.ncard :=
    (Set.ncard_le_ncard_sdiff_add_ncard _ _).trans (Nat.add_le_add_right (Set.ncard_le_ncard_of_injOn f.sym2Map
      (by rintro ⟨a, b⟩ he; exact ⟨(hf he.1).1, he.2⟩) f.sym2Map.injective.injOn) _)
  obtain ⟨K, hK, hcard⟩ := sw (G := G.comap f) (l := l) (by have := Set.ncard_sdiff hGs; omega)
  exact ⟨K, hcard, isContained_iff_exists_le_comap.mpr ⟨f, hK⟩⟩
