import OMAReductions.R_Erdos1029_erdos_1029_R2_H1_R2

-- Step Erdos1029.erdos_1029.R2.H1.R2.H1: hypothesis H1 of reduction Erdos1029.erdos_1029.R2.H1.R2
-- Credit: @58trgrgy2s-oss
-- Averaging: if C(m,k)*#mono_k(H) <= B*C(M,k), some m-subset T of Fin M (double counting, Nat.choose_mul) contains <= B mono k-sets; pull H back along Fin m -> T.

namespace OMA.P_Erdos1029_erdos_1029_R2_H1_R2_H1

open scoped Classical

/-- Number of `m`-supersets of a `k`-set in `Fin M`. -/
lemma card_supersets {M m k : ℕ} (S : Finset (Fin M)) (hS : S.card = k) (hkm : k ≤ m) :
    (((Finset.univ : Finset (Fin M)).powersetCard m).filter (fun T => S ⊆ T)).card =
      (M - k).choose (m - k) := by
  have h1 : ((Finset.univ \ S).powersetCard (m - k)).card = (M - k).choose (m - k) := by
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hS]
  rw [← h1]
  symm
  apply Finset.card_nbij' (fun U => U ∪ S) (fun T => T \ S)
  · intro U hU
    rw [Finset.mem_coe] at hU ⊢
    simp only [Finset.mem_powersetCard, Finset.mem_filter] at hU ⊢
    refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
    have hd : Disjoint U S := by
      rw [Finset.disjoint_left]; intro a ha haS
      have := hU.1 ha; simp [haS] at this
    rw [Finset.card_union_of_disjoint hd, hU.2, hS]; omega
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.mem_filter] at hT ⊢
    refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl, ?_⟩
    rw [Finset.card_sdiff_of_subset hT.2, hT.1.2, hS]
  · intro U hU
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hU
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact h
      · exact absurd h h'
    · intro h
      refine ⟨Or.inl h, fun haS => ?_⟩
      have := hU.1 h; simp [haS] at this
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.mem_filter] at hT
    exact Finset.sdiff_union_of_subset hT.2

theorem main (M m k B : ℕ) (H : SimpleGraph (Fin M))
    (hkm : k ≤ m) (hmM : m ≤ M)
    (hB : m.choose k * (((Finset.univ : Finset (Fin M)).powersetCard k).filter
      (fun S : Finset (Fin M) =>
        H.IsClique (S : Set (Fin M)) ∨ Hᶜ.IsClique (S : Set (Fin M)))).card ≤
      B * M.choose k) :
    ∃ G : SimpleGraph (Fin m),
      (((Finset.univ : Finset (Fin m)).powersetCard k).filter
        (fun S : Finset (Fin m) =>
          G.IsClique (S : Set (Fin m)) ∨ Gᶜ.IsClique (S : Set (Fin m)))).card ≤ B := by
  classical
  set X := ((Finset.univ : Finset (Fin M)).powersetCard k).filter
      (fun S : Finset (Fin M) =>
        H.IsClique (S : Set (Fin M)) ∨ Hᶜ.IsClique (S : Set (Fin M))) with hX
  set P := (Finset.univ : Finset (Fin M)).powersetCard m with hP
  -- double counting
  have hsum : ∑ T ∈ P, (X.filter (fun S => S ⊆ T)).card = X.card * (M - k).choose (m - k) := by
    have : ∑ T ∈ P, (X.filter (fun S => S ⊆ T)).card
        = ∑ S ∈ X, (P.filter (fun T => S ⊆ T)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [this, Finset.sum_const_nat]
    intro S hS
    rw [hX, Finset.mem_filter, Finset.mem_powersetCard] at hS
    exact card_supersets S hS.1.2 hkm
  have hchoose := Nat.choose_mul (n := M) hkm
  have hpos : 0 < m.choose k := Nat.choose_pos hkm
  have hPcard : P.card = M.choose m := by
    rw [hP, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hle : ∑ T ∈ P, (X.filter (fun S => S ⊆ T)).card ≤ ∑ _T ∈ P, B := by
    rw [Finset.sum_const, smul_eq_mul, hPcard, hsum]
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc m.choose k * (X.card * (M - k).choose (m - k))
        = (m.choose k * X.card) * (M - k).choose (m - k) := by ring
      _ ≤ (B * M.choose k) * (M - k).choose (m - k) := Nat.mul_le_mul_right _ hB
      _ = m.choose k * (M.choose m * B) := by rw [mul_assoc, ← hchoose]; ring
  have hne : P.Nonempty := by
    rw [hP, Finset.powersetCard_nonempty, Finset.card_univ, Fintype.card_fin]; exact hmM
  obtain ⟨T, hT, hTle⟩ := Finset.exists_le_of_sum_le hne hle
  have hTc : T.card = m := (Finset.mem_powersetCard.mp hT).2
  let f : Fin m ↪ Fin M := (T.orderEmbOfFin hTc).toEmbedding
  have hf : ∀ i, f i ∈ T := fun i => T.orderEmbOfFin_mem hTc i
  refine ⟨H.comap f, le_trans ?_ hTle⟩
  apply Finset.card_le_card_of_injOn (fun S => S.map f)
  · intro S hS
    rw [Finset.mem_coe] at hS ⊢
    simp only [Finset.mem_powersetCard, Finset.mem_filter] at hS ⊢
    refine ⟨?_, ?_⟩
    · rw [hX, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_map, hS.1.2]⟩, ?_⟩
      rw [Finset.coe_map]
      rcases hS.2 with h | h
      · left
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
        have hab' : a ≠ b := fun e => hab (e ▸ rfl)
        simpa using h ha hb hab'
      · right
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
        have hab' : a ≠ b := fun e => hab (e ▸ rfl)
        have := h ha hb hab'
        rw [SimpleGraph.compl_adj] at this ⊢
        exact ⟨hab, by simpa using this.2⟩
    · intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨a, -, rfl⟩ := hx
      exact hf a
  · intro S _ S' _ h
    exact Finset.map_injective f h

end OMA.P_Erdos1029_erdos_1029_R2_H1_R2_H1

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R2_H1_R2.H1 := by
  intro M m k B H hkm hmM hB
  exact OMA.P_Erdos1029_erdos_1029_R2_H1_R2_H1.main M m k B H hkm hmM hB

