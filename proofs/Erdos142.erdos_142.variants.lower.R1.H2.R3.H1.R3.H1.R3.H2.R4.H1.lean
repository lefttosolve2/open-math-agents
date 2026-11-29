import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3_H2_R4

/-! Delete the left endpoint of each positive-step triple. Target and deletion argument by @drdedge. AP and extremal helpers adapted from lower.R2.H1.R1 and lower.R2. -/
private lemma free_of_noAP {V : Finset ℕ} {k : ℕ} (hk : 1 < k)
    (hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ V) :
    (V : Set ℕ).IsAPOfLengthFree k := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  intro T hsub hT
  obtain ⟨a, d, hcard, hterms⟩ := hT
  have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
    rw [hterms]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  have hd : 0 < d := by
    by_contra! h
    have he : d = 0 := Nat.eq_zero_of_le_zero h
    have hs : T = {a} := by
      apply Set.Subset.antisymm
      · rw [hterms, he]
        rintro _ ⟨i, -, rfl⟩
        simp
      · apply Set.singleton_subset_iff.mpr
        simpa using hmem 0 (by omega)
    rw [hs] at hcard
    exact hk'.ne (by simpa using hcard)
  exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim


private theorem card_le_maxCard {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ Set.IsAPOfLengthFree.maxCard k N := by
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨S, hS, hfree, rfl⟩


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3_H2_R4.H1 := by
  classical
  intro M S sub sparse
  let I := Finset.Icc 1 M
  let E := (S ×ˢ I).filter fun p => p.1+p.2 ∈ S ∧ p.1+2*p.2 ∈ S
  let B := E.image Prod.fst
  let A := S \ B
  have small : B.card ≤ E.card := Finset.card_image_le
  have size : S.card ≤ A.card+B.card := Finset.card_le_card_sdiff_add_card
  have aSub : A⊆Finset.Icc 1 M := (Finset.sdiff_subset).trans sub
  have free : (A:Set ℕ).IsAPOfLengthFree 3 := by
    apply free_of_noAP (by decide : 1<3)
    rintro ⟨x,d,hd,h⟩
    have hx : x∈A := by simpa using h 0 (by decide)
    have hy : x+d∈A := by simpa using h 1 (by decide)
    have hz : x+2*d∈A := h 2 (by decide)
    have xs := (Finset.mem_sdiff.mp hx).1
    have ys := (Finset.mem_sdiff.mp hy).1
    have zs := (Finset.mem_sdiff.mp hz).1
    have zM := (Finset.mem_Icc.mp (sub zs)).2
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_image.mpr
      ⟨(x,d),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨xs,Finset.mem_Icc.mpr ⟨hd,by omega⟩⟩,ys,zs⟩,rfl⟩)
  have bound := card_le_maxCard aSub free
  change A.card ≤ Erdos142.r 3 M at bound
  change E.card ≤ Erdos142.r 3 M at sparse
  omega
