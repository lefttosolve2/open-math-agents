import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R1

-- Step Erdos19.erdos_19.variants.large_n.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos19.erdos_19.variants.large_n.R1.H2.R1.H1.R1
-- Credit: @ryanchard
-- Counting argument: the blocks through each point of a 2-edge partition the remaining points.

theorem e19h2 : ∀ n : ℕ, ∀ K : Finset (Finset (Fin n)),
    (∀ A ∈ K, 2 ≤ A.card) →
    (∀ i j : Fin n, i ≠ j → ∃! A, A ∈ K ∧ i ∈ A ∧ j ∈ A) →
    ∀ S ⊆ K,
      (∀ A ∈ S, n ≤ ((S.erase A).filter fun B => (A ∩ B).Nonempty).card) →
        ∀ A ∈ S, A.card = 2 →
          2 ≤ ((S.erase A).filter fun B => (A ∩ B).Nonempty ∧ B.card = 2).card := by
  intro n K hcard huniq S hSK hdeg A hA hA2
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hA2
  set T := (S.erase {x, y}).filter fun B => ({x, y} ∩ B).Nonempty with hT
  have hT2 : ((S.erase {x, y}).filter fun B => ({x, y} ∩ B).Nonempty ∧ B.card = 2)
      = T.filter fun B => B.card = 2 := by
    rw [hT, Finset.filter_filter]
  rw [hT2]
  by_contra hlt
  push Not at hlt
  have hmemT : ∀ B ∈ T, B ∈ K ∧ B ≠ {x, y} ∧ ({x, y} ∩ B).Nonempty := by
    intro B hB
    rw [hT, Finset.mem_filter, Finset.mem_erase] at hB
    exact ⟨hSK hB.1.2, hB.1.1, hB.2⟩
  have hAK : ({x, y} : Finset (Fin n)) ∈ K := hSK hA
  have hnot : ∀ B ∈ T, ¬ (x ∈ B ∧ y ∈ B) := by
    intro B hB hxyB
    obtain ⟨hBK, hBne, _⟩ := hmemT B hB
    obtain ⟨C, _, hC⟩ := huniq x y hxy
    have h1 := hC B ⟨hBK, hxyB.1, hxyB.2⟩
    have h2 := hC {x, y} ⟨hAK, by simp, by simp⟩
    exact hBne (h1.trans h2.symm)
  -- disjointness of B \ A over blocks through a common point of A
  have hdisj : ∀ z ∈ ({x, y} : Finset (Fin n)),
      ((T.filter fun B => z ∈ B).sum fun B => (B \ {x, y}).card) ≤ n - 2 := by
    intro z hz
    rw [← Finset.card_biUnion]
    · have hsub : ((T.filter fun B => z ∈ B).biUnion fun B => B \ {x, y})
          ⊆ Finset.univ \ {x, y} := by
        intro w hw
        simp only [Finset.mem_biUnion, Finset.mem_sdiff] at hw
        obtain ⟨_, _, _, hw⟩ := hw
        simp [hw]
      have := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hA2] at this
      exact this
    · intro B hB B' hB' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro w hw hw'
      rw [Finset.coe_filter] at hB hB'
      obtain ⟨hBT, hzB⟩ := hB
      obtain ⟨hB'T, hzB'⟩ := hB'
      rw [Finset.mem_sdiff] at hw hw'
      have hwz : z ≠ w := by
        intro h
        exact hw.2 (h ▸ hz)
      obtain ⟨C, _, hC⟩ := huniq z w hwz
      have h1 := hC B ⟨(hmemT B hBT).1, hzB, hw.1⟩
      have h2 := hC B' ⟨(hmemT B' hB'T).1, hzB', hw'.1⟩
      exact hne (h1.trans h2.symm)
  have hunion : T = (T.filter fun B => x ∈ B) ∪ (T.filter fun B => y ∈ B) := by
    rw [← Finset.filter_or]
    symm
    rw [Finset.filter_eq_self]
    intro B hB
    obtain ⟨w, hw⟩ := (hmemT B hB).2.2
    rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw.1 with h | h
    · left; exact h ▸ hw.2
    · right; exact h ▸ hw.2
  have hupper : (T.sum fun B => (B \ {x, y}).card) ≤ 2 * (n - 2) := by
    have h := Finset.sum_union_inter (s₁ := T.filter fun B => x ∈ B)
      (s₂ := T.filter fun B => y ∈ B) (f := fun B => (B \ {x, y}).card)
    rw [← hunion] at h
    have hx := hdisj x (by simp)
    have hy := hdisj y (by simp)
    omega
  -- each block in T meets A in exactly one point
  have hpt : ∀ B ∈ T, 1 ≤ (B \ {x, y}).card ∧ (B.card ≠ 2 → 2 ≤ (B \ {x, y}).card) := by
    intro B hB
    have hle : (B ∩ {x, y}).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hab
      rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ha hb
      apply hnot B hB
      rcases ha.2 with h | h <;> rcases hb.2 with h' | h'
      · exact absurd (h.trans h'.symm) hab
      · exact ⟨h ▸ ha.1, h' ▸ hb.1⟩
      · exact ⟨h' ▸ hb.1, h ▸ ha.1⟩
      · exact absurd (h.trans h'.symm) hab
    have hc := Finset.card_sdiff_add_card_inter B {x, y}
    have h2 := hcard B (hmemT B hB).1
    constructor
    · omega
    · intro hne; omega
  have hlower : 2 * T.card ≤ (T.sum fun B => (B \ {x, y}).card) + (T.filter fun B => B.card = 2).card := by
    rw [Finset.card_filter (fun B => B.card = 2) T, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro B hB
    obtain ⟨h1, h2⟩ := hpt B hB
    by_cases hc : B.card = 2
    · simp only [hc, if_true]; omega
    · simp only [hc, if_false]; have := h2 hc; omega
  have hdegA : n ≤ T.card := hdeg {x, y} hA
  have hn : 2 ≤ n := by
    have := Finset.card_le_univ ({x, y} : Finset (Fin n))
    rw [hA2, Fintype.card_fin] at this
    exact this
  omega

theorem OMA.solution : OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R1.H2 :=
  e19h2
