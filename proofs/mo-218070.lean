import OMAStatements.S_mo_218070
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_218070.main := by
  intro s k m ell h1 h2 p hdist hblocks hint
  constructor
  · have hinj : Function.Injective p := by
      intro i j hij
      by_contra hne
      exact hdist i j hne (by rw [hij])
    have h := Fintype.card_le_of_injective p hinj
    simpa using h
  · set F : Fin m × Fin k → Finset (Finset (Fin (s * k))) := fun ia =>
      ((Finset.univ : Finset (Fin (s * k))).filter
        fun x => p ia.1 x = ia.2).powersetCard (ell + 1) with hF
    have hcardF : ∀ ia, (F ia).card = s.choose (ell + 1) := by
      intro ia
      simp only [hF, Finset.card_powersetCard, hblocks]
    have hdisj : ∀ ia jb : Fin m × Fin k, ia ≠ jb → Disjoint (F ia) (F jb) := by
      intro ia jb hne
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      simp only [hF, Finset.mem_powersetCard] at hT1 hT2
      obtain ⟨hs1, hc1⟩ := hT1
      obtain ⟨hs2, _⟩ := hT2
      by_cases hij : ia.1 = jb.1
      · have hpos : 0 < T.card := by omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        have e1 := (Finset.mem_filter.mp (hs1 hx)).2
        have e2 := (Finset.mem_filter.mp (hs2 hx)).2
        apply hne
        apply Prod.ext hij
        rw [← e1, ← e2, hij]
      · have hsub : T ⊆ (Finset.univ : Finset (Fin (s * k))).filter
            fun x => p ia.1 x = ia.2 ∧ p jb.1 x = jb.2 := by
          intro x hx
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hs1 hx)).2,
            (Finset.mem_filter.mp (hs2 hx)).2⟩
        have hle1 := Finset.card_le_card hsub
        have hle2 := hint ia.1 jb.1 hij ia.2 jb.2
        omega
    have hcard : ((Finset.univ : Finset (Fin m × Fin k)).biUnion F).card
        = m * k * s.choose (ell + 1) := by
      rw [Finset.card_biUnion (fun ia _ jb _ hne => hdisj ia jb hne)]
      simp [hcardF]
    have hsub : (Finset.univ : Finset (Fin m × Fin k)).biUnion F
        ⊆ (Finset.univ : Finset (Fin (s * k))).powersetCard (ell + 1) := by
      rw [Finset.biUnion_subset]
      intro ia _
      exact Finset.powersetCard_mono (Finset.subset_univ _)
    have hfin := Finset.card_le_card hsub
    rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hfin
    exact hfin
