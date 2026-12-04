import OMAReductions.R_Erdos1029_erdos_1029_R2_H1_R2

-- Step Erdos1029.erdos_1029.R2.H1.R2.H1: hypothesis H1 of reduction Erdos1029.erdos_1029.R2.H1.R2
-- Credit: @ryanchard

open Finset

/-- The `m`-subsets of `Fin M` containing a fixed `k`-set number `C(M - k, m - k)`. -/
lemma OMA_e1029_card_supersets (M m k : ℕ) (S : Finset (Fin M)) (hS : S.card = k)
    (hkm : k ≤ m) :
    (((univ : Finset (Fin M)).powersetCard m).filter (S ⊆ ·)).card = (M - k).choose (m - k) := by
  classical
  have hc : ((univ : Finset (Fin M)) \ S).card = M - k := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hS]
  rw [← hc, ← card_powersetCard]
  refine card_nbij' (fun T => T \ S) (fun U => U ∪ S) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and] at hT ⊢
    refine ⟨sdiff_subset_sdiff (subset_univ _) le_rfl, ?_⟩
    rw [card_sdiff_of_subset hT.2, hT.1, hS]
  · intro U hU
    simp only [mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and] at hU ⊢
    have hdis : Disjoint U S := by
      rw [disjoint_left]; intro a ha haS
      have := hU.1 ha; simp [haS] at this
    refine ⟨?_, subset_union_right⟩
    rw [card_union_of_disjoint hdis, hU.2, hS]; omega
  · intro T hT
    simp only [mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and] at hT
    exact sdiff_union_of_subset hT.2
  · intro U hU
    simp only [mem_coe, mem_powersetCard] at hU
    have hdis : Disjoint U S := by
      rw [disjoint_left]; intro a ha haS
      have := hU.1 ha; simp [haS] at this
    exact union_sdiff_cancel_right hdis

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R2_H1_R2.H1 := by
  intro M m k B H hkm hmM hB
  classical
  set Mono := ((univ : Finset (Fin M)).powersetCard k).filter
      (fun S : Finset (Fin M) => H.IsClique (S : Set (Fin M)) ∨ Hᶜ.IsClique (S : Set (Fin M)))
    with hMono
  set Tm := (univ : Finset (Fin M)).powersetCard m with hTm
  -- double counting
  have hdouble : ∑ T ∈ Tm, (Mono.filter (· ⊆ T)).card = Mono.card * (M - k).choose (m - k) := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Mono) (t := Tm)
      (r := fun S T => S ⊆ T)
    simp only [bipartiteAbove, bipartiteBelow] at this
    rw [← this, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun S hS => ?_
    have hSk : S.card = k := (mem_powersetCard.1 (mem_filter.1 hS).1).2
    exact OMA_e1029_card_supersets M m k S hSk hkm
  have hTne : Tm.Nonempty := powersetCard_nonempty.2 (by simp [hmM])
  obtain ⟨T, hT, hTle⟩ := exists_le_of_sum_le hTne
    (f := fun T => Tm.card * (Mono.filter (· ⊆ T)).card)
    (g := fun _ => ∑ T ∈ Tm, (Mono.filter (· ⊆ T)).card)
    (by rw [← mul_sum, sum_const, smul_eq_mul])
  have hTcard : T.card = m := (mem_powersetCard.1 hT).2
  rw [hdouble] at hTle
  -- the subgraph on `T`
  set e := T.orderEmbOfFin hTcard
  refine ⟨H.comap e.toEmbedding, ?_⟩
  have hinj : (((univ : Finset (Fin m)).powersetCard k).filter
      (fun S : Finset (Fin m) => (H.comap e.toEmbedding).IsClique (S : Set (Fin m)) ∨
        (H.comap e.toEmbedding)ᶜ.IsClique (S : Set (Fin m)))).card ≤
      (Mono.filter (· ⊆ T)).card := by
    refine card_le_card_of_injOn (fun S => S.map e.toEmbedding) ?_ ?_
    · intro S hS
      simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_setOf_eq] at hS ⊢
      refine ⟨?_, ?_⟩
      · rw [hMono, mem_filter, mem_powersetCard]
        refine ⟨⟨subset_univ _, by rw [card_map]; exact hS.1⟩, ?_⟩
        rcases hS.2 with hc | hc
        · left
          intro x hx y hy hxy
          simp only [coe_map, Set.mem_image, mem_coe] at hx hy
          obtain ⟨i, hi, rfl⟩ := hx
          obtain ⟨j, hj, rfl⟩ := hy
          have hij : i ≠ j := fun h => hxy (by rw [h])
          exact hc hi hj hij
        · right
          intro x hx y hy hxy
          simp only [coe_map, Set.mem_image, mem_coe] at hx hy
          obtain ⟨i, hi, rfl⟩ := hx
          obtain ⟨j, hj, rfl⟩ := hy
          have hij : i ≠ j := fun h => hxy (by rw [h])
          have := hc hi hj hij
          rw [SimpleGraph.compl_adj] at this ⊢
          exact ⟨hxy, this.2⟩
      · intro x hx
        obtain ⟨i, _, rfl⟩ := mem_map.1 hx
        exact T.orderEmbOfFin_mem hTcard i
    · intro S _ S' _ h
      exact map_injective e.toEmbedding h
  -- arithmetic
  refine hinj.trans ?_
  set a := (Mono.filter (· ⊆ T)).card
  have hch := Nat.choose_mul (n := M) (k := m) (s := k) hkm
  have hP : 0 < Tm.card := card_pos.2 hTne
  have hc : 0 < m.choose k := Nat.choose_pos hkm
  have hTmc : Tm.card = M.choose m := by
    rw [hTm, card_powersetCard, card_univ, Fintype.card_fin]
  rw [hTmc] at hTle hP
  have key : a * (M.choose m * m.choose k) ≤ B * (M.choose m * m.choose k) := by
    calc a * (M.choose m * m.choose k) = (M.choose m * a) * m.choose k := by ring
      _ ≤ (Mono.card * (M - k).choose (m - k)) * m.choose k :=
          Nat.mul_le_mul_right _ hTle
      _ = (m.choose k * Mono.card) * (M - k).choose (m - k) := by ring
      _ ≤ (B * M.choose k) * (M - k).choose (m - k) := Nat.mul_le_mul_right _ hB
      _ = B * (M.choose m * m.choose k) := by rw [hch]; ring
  exact Nat.le_of_mul_le_mul_right key (Nat.mul_pos hP hc)
