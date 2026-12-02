import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H2_R1

-- Step Erdos19.erdos_19.variants.large_n.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction
-- Erdos19.erdos_19.variants.large_n.R1.H2.R1.H2.R1
-- Credit: @ryanchard

open Finset

/-- The members of `S` other than the pair `{z, w}` passing through `z` have disjoint
complements of `z`, so `2 * #T ≤ (n - 2) + #(two-element members of T)`. -/
lemma e19_key (n : ℕ) (K S : Finset (Finset (Fin n)))
    (huniq : ∀ i j : Fin n, i ≠ j → ∃! A, A ∈ K ∧ i ∈ A ∧ j ∈ A)
    (hK2 : ∀ A ∈ K, 2 ≤ A.card) (hSK : S ⊆ K) (z w : Fin n) (hzw : z ≠ w)
    (hAK : ({z, w} : Finset (Fin n)) ∈ K) :
    2 * ((S.erase {z, w}).filter fun B => z ∈ B).card ≤
      (n - 2) + (((S.erase {z, w}).filter fun B => z ∈ B).filter fun B => B.card = 2).card := by
  set T := (S.erase {z, w}).filter fun B => z ∈ B with hT
  have memT : ∀ B ∈ T, B ∈ K ∧ B ≠ {z, w} ∧ z ∈ B := by
    intro B hB
    rw [hT, mem_filter, mem_erase] at hB
    exact ⟨hSK hB.1.2, hB.1.1, hB.2⟩
  have hw : ∀ B ∈ T, w ∉ B := by
    intro B hB hwB
    obtain ⟨hBK, hne, hz⟩ := memT B hB
    exact hne ((huniq z w hzw).unique ⟨hBK, hz, hwB⟩ ⟨hAK, by simp, by simp⟩)
  have hdisj : (T : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase z) := by
    intro B1 h1 B2 h2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu1 hu2
    rw [mem_erase] at hu1 hu2
    obtain ⟨hK1, -, hz1⟩ := memT B1 h1
    obtain ⟨hK2', -, hz2⟩ := memT B2 h2
    exact hne ((huniq z u (Ne.symm hu1.1)).unique ⟨hK1, hz1, hu1.2⟩ ⟨hK2', hz2, hu2.2⟩)
  have hsub : T.biUnion (fun B => B.erase z) ⊆ ((univ : Finset (Fin n)).erase z).erase w := by
    intro u hu
    rw [mem_biUnion] at hu
    obtain ⟨B, hB, hu⟩ := hu
    rw [mem_erase] at hu
    rw [mem_erase, mem_erase]
    refine ⟨?_, hu.1, mem_univ _⟩
    rintro rfl
    exact hw B hB hu.2
  have hcard : (((univ : Finset (Fin n)).erase z).erase w).card = n - 2 := by
    rw [card_erase_of_mem (by simp [Ne.symm hzw]), card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin]
    omega
  have hsum : ∑ B ∈ T, (B.erase z).card ≤ n - 2 := by
    rw [← card_biUnion hdisj, ← hcard]
    exact card_le_card hsub
  have hpt : ∀ B ∈ T, 2 ≤ (B.erase z).card + (if B.card = 2 then 1 else 0) := by
    intro B hB
    obtain ⟨hBK, -, hz⟩ := memT B hB
    have := hK2 B hBK
    rw [card_erase_of_mem hz]
    split_ifs with h <;> omega
  calc 2 * T.card = ∑ B ∈ T, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ B ∈ T, ((B.erase z).card + (if B.card = 2 then 1 else 0)) := sum_le_sum hpt
    _ = ∑ B ∈ T, (B.erase z).card + (T.filter fun B => B.card = 2).card := by
      rw [sum_add_distrib, card_filter]
    _ ≤ (n - 2) + (T.filter fun B => B.card = 2).card := by omega

theorem OMA.solution : OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H2_R1.H2 := by
  intro n K hK2 huniq S hSK hdeg A hAS hA
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hA
  have hn : 2 ≤ n := by
    have h1 := x.isLt
    have h2 := y.isLt
    have h3 : x.val ≠ y.val := Fin.val_ne_of_ne hxy
    omega
  have hAK := hSK hAS
  have hAK' : ({y, x} : Finset (Fin n)) ∈ K := by rw [pair_comm]; exact hAK
  have kx := e19_key n K S huniq hK2 hSK x y hxy hAK
  have ky := e19_key n K S huniq hK2 hSK y x hxy.symm hAK'
  rw [pair_comm y x] at ky
  have hd := hdeg {x, y} hAS
  set E := S.erase {x, y} with hE
  -- every member meeting `{x, y}` passes through `x` or `y`
  have hcov : (E.filter fun B => ({x, y} ∩ B).Nonempty) ⊆
      (E.filter fun B => x ∈ B) ∪ (E.filter fun B => y ∈ B) := by
    intro B hB
    rw [mem_filter] at hB
    obtain ⟨u, hu⟩ := hB.2
    rw [mem_inter, mem_insert, mem_singleton] at hu
    rw [mem_union, mem_filter, mem_filter]
    rcases hu.1 with h | h
    · left; exact ⟨hB.1, h ▸ hu.2⟩
    · right; exact ⟨hB.1, h ▸ hu.2⟩
  have hT := (card_le_card hcov).trans (card_union_le _ _)
  -- the two-element members through `x` and through `y` are disjoint
  have hsub2 : ((E.filter fun B => x ∈ B).filter fun B => B.card = 2) ∪
      ((E.filter fun B => y ∈ B).filter fun B => B.card = 2) ⊆
      E.filter fun B => ({x, y} ∩ B).Nonempty ∧ B.card = 2 := by
    intro B hB
    simp only [mem_union, mem_filter] at hB ⊢
    rcases hB with ⟨⟨hBE, h⟩, hc⟩ | ⟨⟨hBE, h⟩, hc⟩
    · exact ⟨hBE, ⟨x, by simp [h]⟩, hc⟩
    · exact ⟨hBE, ⟨y, by simp [h]⟩, hc⟩
  have hinter : ((E.filter fun B => x ∈ B).filter fun B => B.card = 2) ∩
      ((E.filter fun B => y ∈ B).filter fun B => B.card = 2) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro B hB
    simp only [mem_inter, mem_filter, hE, mem_erase] at hB
    obtain ⟨⟨⟨⟨hne, hBS⟩, hx⟩, -⟩, ⟨⟨-, hy⟩, -⟩⟩ := hB
    exact hne ((huniq x y hxy).unique ⟨hSK hBS, hx, hy⟩ ⟨hAK, by simp, by simp⟩)
  have hU := card_union_add_card_inter
    ((E.filter fun B => x ∈ B).filter fun B => B.card = 2)
    ((E.filter fun B => y ∈ B).filter fun B => B.card = 2)
  rw [hinter, card_empty, add_zero] at hU
  have h2 := card_le_card hsub2
  by_contra hlt
  push_neg at hlt
  omega
