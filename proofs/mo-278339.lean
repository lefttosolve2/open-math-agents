import OMAStatements.S_mo_278339

namespace OMA.S_mo_278339

theorem solution : type_of% @main := by
  intro r l k t hr hrk hkl ht htr
  refine ⟨?_, ?_⟩
  · -- lower bound: at most `t * (l - k)` left vertices are excluded
    intro D U V hD hM hU
    obtain ⟨hUr, -, hVne, hV, -⟩ := hM
    have hsum : (U.biUnion D).card ≤ t * (l - k) := by
      calc (U.biUnion D).card ≤ ∑ i ∈ U, (D i).card := Finset.card_biUnion_le
        _ = ∑ i ∈ U, (l - k) := Finset.sum_congr rfl fun i hi => (hD i (hUr hi)).2
        _ = t * (l - k) := by rw [Finset.sum_const, hU, smul_eq_mul]
    have hV1 : 1 ≤ V.card := Finset.card_pos.2 hVne
    have hV2 : l - t * (l - k) ≤ V.card := by
      rw [hV]
      have := Finset.le_card_sdiff (U.biUnion D) (Finset.range l)
      rw [Finset.card_range] at this
      omega
    rw [bound, hU]
    exact Nat.mul_le_mul_left _ (max_le hV1 hV2)
  · -- construction: consecutive blocks of missing neighbors, pushed below `l - 1`
    obtain ⟨m, hm⟩ : ∃ m, m = l - k := ⟨_, rfl⟩
    have hm1 : 1 ≤ m := by omega
    have hml : m + 2 ≤ l := by omega
    let a : ℕ → ℕ := fun i => min (i * m) (l - 1 - m)
    let D : ℕ → Finset ℕ := fun i =>
      if i < t then Finset.Ico (a i) (a i + m) else Finset.Ico (l - m) l
    have hunion : (Finset.range t).biUnion D = Finset.range (min (t * m) (l - 1)) := by
      ext x
      rw [Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, hx⟩
        rw [Finset.mem_range] at hi
        simp only [D, if_pos hi, Finset.mem_Ico, a] at hx
        have h1 : (i + 1) * m ≤ t * m := Nat.mul_le_mul_right _ hi
        have e : (i + 1) * m = i * m + m := by ring
        omega
      · intro hx
        have hlt : x < t * m := lt_of_lt_of_le hx (min_le_left _ _)
        have hq : x / m < t := (Nat.div_lt_iff_lt_mul (by omega)).2 hlt
        refine ⟨x / m, Finset.mem_range.2 hq, ?_⟩
        simp only [D, if_pos hq, Finset.mem_Ico, a]
        have h1 := Nat.div_mul_le_self x m
        have h2 := Nat.lt_div_mul_add (a := x) (b := m) (by omega)
        omega
    have hVmem : l - 1 ∈ Finset.range l \ (Finset.range t).biUnion D := by
      rw [hunion, Finset.mem_sdiff, Finset.mem_range, Finset.mem_range]
      omega
    refine ⟨D, Finset.range t, Finset.range l \ (Finset.range t).biUnion D, ?_, ?_,
      Finset.card_range t, ?_⟩
    · -- every right vertex misses exactly `m = l - k` left vertices
      intro i _
      by_cases hit : i < t
      · simp only [D, if_pos hit]
        refine ⟨fun x hx => ?_, by rw [Nat.card_Ico]; omega⟩
        simp only [Finset.mem_Ico, a] at hx
        rw [Finset.mem_range]
        omega
      · simp only [D, if_neg hit]
        refine ⟨fun x hx => ?_, by rw [Nat.card_Ico]; omega⟩
        rw [Finset.mem_Ico] at hx
        rw [Finset.mem_range]
        omega
    · -- the biclique is maximal
      refine ⟨fun i hi => ?_, ⟨0, Finset.mem_range.2 ht⟩, ⟨l - 1, hVmem⟩, rfl, ?_⟩
      · rw [Finset.mem_range] at hi ⊢
        omega
      · intro i _ hdisj
        rw [Finset.mem_range]
        by_contra hit
        have h1 : l - 1 ∈ D i := by
          simp only [D, if_neg hit, Finset.mem_Ico]
          omega
        exact Finset.disjoint_left.1 hdisj h1 hVmem
    · -- its size is the bound
      rw [hunion, Finset.card_sdiff_of_subset
        (Finset.range_subset_range.2 (le_trans (min_le_right _ _) (Nat.sub_le _ _))),
        Finset.card_range, Finset.card_range, bound, ← hm]
      simp only [Finset.card_range]
      congr 1
      omega

end OMA.S_mo_278339

theorem OMA.solution : type_of% @OMA.S_mo_278339.main := OMA.S_mo_278339.solution
