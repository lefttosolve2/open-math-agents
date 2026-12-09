import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R1

open Finset

theorem OMA.solution : OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R1.H2 := by
  intro n K hK2 hcover S hsub hdeg A hAS hA2
  obtain ⟨i, j, hij, hA⟩ : ∃ i j : Fin n, i ≠ j ∧ A = {i, j} := card_eq_two.mp hA2
  set T := (S.erase A).filter (fun B => (A ∩ B).Nonempty) with hTdef
  set T2 := T.filter (fun B => B.card = 2) with hT2def
  have hgoal : (S.erase A).filter (fun B => (A ∩ B).Nonempty ∧ B.card = 2) = T2 := by
    rw [hT2def, hTdef, filter_filter]
  rw [hgoal]
  have h_n2 : 2 ≤ n := by
    have : A.card ≤ (univ : Finset (Fin n)).card := card_mono (subset_univ A)
    rw [hA2, card_univ, Fintype.card_fin] at this
    exact this
  -- basic facts about the members of T
  have memK : ∀ B ∈ T, B ∈ K := by
    intro B hB
    exact hsub (mem_of_mem_erase (mem_filter.mp hB).1)
  have neA : ∀ B ∈ T, B ≠ A := by
    intro B hB
    exact (mem_erase.mp (mem_filter.mp hB).1).1
  have hTcard : n ≤ T.card := hdeg A hAS
  have notsub : ∀ B ∈ T, ¬A ⊆ B := by
    intro B hB hAB
    obtain ⟨C0, _, hu⟩ := hcover i j hij
    have hiB : i ∈ B := hAB (by rw [hA]; simp)
    have hjB : j ∈ B := hAB (by rw [hA]; simp)
    have hBu : B = C0 := hu B ⟨memK B hB, hiB, hjB⟩
    have hAu : A = C0 := hu A ⟨hsub hAS, by rw [hA]; simp, by rw [hA]; simp⟩
    exact neA B hB (hBu.trans hAu.symm)
  have split : ∀ B ∈ T, (i ∈ B ∧ j ∉ B) ∨ (j ∈ B ∧ i ∉ B) := by
    intro B hB
    obtain ⟨_, hx⟩ := mem_filter.mp hB
    obtain ⟨x, hxAB⟩ := hx
    have hxA : x ∈ A := (mem_inter.mp hxAB).1
    have hxB : x ∈ B := (mem_inter.mp hxAB).2
    rw [hA, mem_insert, mem_singleton] at hxA
    cases hxA with
    | inl hxi =>
      subst hxi
      apply Or.inl
      exact ⟨hxB, fun hjB => notsub B hB
        (by rw [hA, insert_subset_iff, singleton_subset_iff]; exact ⟨hxB, hjB⟩)⟩
    | inr hxj =>
      subst hxj
      apply Or.inr
      exact ⟨hxB, fun hiB => notsub B hB
        (by rw [hA, insert_subset_iff, singleton_subset_iff]; exact ⟨hiB, hxB⟩)⟩
  set Ti := T.filter (fun B => i ∈ B)
  set Tj := T.filter (fun B => j ∈ B)
  have Tunion : T = Ti ∪ Tj := by
    show T = (T.filter (fun B => i ∈ B)) ∪ (T.filter (fun B => j ∈ B))
    ext B
    rw [mem_union]
    constructor
    · intro hB
      exact (split B hB).elim
        (fun h1 => Or.inl (mem_filter.mpr ⟨hB, h1.1⟩))
        (fun h1 => Or.inr (mem_filter.mpr ⟨hB, h1.1⟩))
    · intro h
      exact h.elim (fun h1 => (mem_filter.mp h1).1) (fun h1 => (mem_filter.mp h1).1)
  have Tdisj : Disjoint Ti Tj := by
    rw [Finset.disjoint_left]
    intro B hBi hBj
    obtain ⟨hBT, hiB⟩ := mem_filter.mp hBi
    obtain ⟨_, hjB⟩ := mem_filter.mp hBj
    exact notsub B hBT (by rw [hA, insert_subset_iff, singleton_subset_iff]; exact ⟨hiB, hjB⟩)
  -- the two sides of the pair count: through each point of A the blocks of T spend
  -- their remaining points, and those are disjoint and fit into the n - 2 points outside A
  have hi_union_sub : Ti.biUnion (fun B => B.erase i) ⊆ (univ.erase i).erase j := by
    intro x hx
    rw [mem_biUnion] at hx
    obtain ⟨B, hB, hx'⟩ := hx
    obtain ⟨hBT, hiB⟩ := mem_filter.mp hB
    obtain ⟨hxne, hxB⟩ := mem_erase.mp hx'
    exact mem_erase.mpr
      ⟨fun hxj => notsub B hBT
        (by rw [hA, insert_subset_iff, singleton_subset_iff]; exact ⟨hiB, hxj ▸ hxB⟩),
        mem_erase.mpr ⟨hxne, mem_univ x⟩⟩
  have hj_union_sub : Tj.biUnion (fun B => B.erase j) ⊆ (univ.erase j).erase i := by
    intro x hx
    rw [mem_biUnion] at hx
    obtain ⟨B, hB, hx'⟩ := hx
    obtain ⟨hBT, hjB⟩ := mem_filter.mp hB
    obtain ⟨hxne, hxB⟩ := mem_erase.mp hx'
    exact mem_erase.mpr
      ⟨fun hxi => notsub B hBT
        (by rw [hA, insert_subset_iff, singleton_subset_iff]; exact ⟨hxi ▸ hxB, hjB⟩),
        mem_erase.mpr ⟨hxne, mem_univ x⟩⟩
  have hdisj_i : (Ti : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase i) := by
    intro B hB B' hB' hBB
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨hBT, hiB⟩ := mem_filter.mp hB
    obtain ⟨hB'T, hiB'⟩ := mem_filter.mp hB'
    obtain ⟨hxne, hxB⟩ := mem_erase.mp hx
    obtain ⟨_, hxB'⟩ := mem_erase.mp hx'
    obtain ⟨C0, _, hu⟩ := hcover x i hxne
    have hBu : B = C0 := hu B ⟨memK B hBT, hxB, hiB⟩
    have hB'u : B' = C0 := hu B' ⟨memK B' hB'T, hxB', hiB'⟩
    exact hBB (hBu.trans hB'u.symm)
  have hdisj_j : (Tj : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase j) := by
    intro B hB B' hB' hBB
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨hBT, hjB⟩ := mem_filter.mp hB
    obtain ⟨hB'T, hjB'⟩ := mem_filter.mp hB'
    obtain ⟨hxne, hxB⟩ := mem_erase.mp hx
    obtain ⟨_, hxB'⟩ := mem_erase.mp hx'
    obtain ⟨C0, _, hu⟩ := hcover x j hxne
    have hBu : B = C0 := hu B ⟨memK B hBT, hxB, hjB⟩
    have hB'u : B' = C0 := hu B' ⟨memK B' hB'T, hxB', hjB'⟩
    exact hBB (hBu.trans hB'u.symm)
  have cardX : (((univ : Finset (Fin n)).erase i).erase j).card ≤ n - 2 := by
    have h2 : j ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩
    have h1 : (univ.erase i).card = univ.card - 1 := card_erase_of_mem (mem_univ i)
    have h3 : ((univ.erase i).erase j).card = (univ.erase i).card - 1 := card_erase_of_mem h2
    have h4 : (univ : Finset (Fin n)).card = n := by rw [card_univ, Fintype.card_fin]
    omega
  have upper_i : ∑ B ∈ Ti, (B.card - 1) ≤ n - 2 :=
    calc ∑ B ∈ Ti, (B.card - 1)
        = ∑ B ∈ Ti, (B.erase i).card
          := sum_congr rfl (fun B hB => (card_erase_of_mem (mem_filter.mp hB).2).symm)
      _ = (Ti.biUnion (fun B => B.erase i)).card := (card_biUnion hdisj_i).symm
      _ ≤ ((univ.erase i).erase j).card := card_mono hi_union_sub
      _ ≤ n - 2 := cardX
  have upper_j : ∑ B ∈ Tj, (B.card - 1) ≤ n - 2 :=
    calc ∑ B ∈ Tj, (B.card - 1)
        = ∑ B ∈ Tj, (B.erase j).card
          := sum_congr rfl (fun B hB => (card_erase_of_mem (mem_filter.mp hB).2).symm)
      _ = (Tj.biUnion (fun B => B.erase j)).card := (card_biUnion hdisj_j).symm
      _ ≤ ((univ.erase j).erase i).card := card_mono hj_union_sub
      _ ≤ n - 2 := by
        have h2 : i ∈ univ.erase j := mem_erase.mpr ⟨hij, mem_univ i⟩
        have h1 : (univ.erase j).card = univ.card - 1 := card_erase_of_mem (mem_univ j)
        have h3 : ((univ.erase j).erase i).card = (univ.erase j).card - 1 := card_erase_of_mem h2
        have h4 : (univ : Finset (Fin n)).card = n := by rw [card_univ, Fintype.card_fin]
        omega
  -- total: sum of the block sizes over T, bounded above and below
  have hsumTi : ∑ B ∈ Ti, B.card = Ti.card + ∑ B ∈ Ti, (B.card - 1) := by
    have hterm : ∀ B ∈ Ti, B.card = 1 + (B.card - 1) := by
      intro B hB
      have h5 : 1 ≤ B.card := card_pos.mpr ⟨i, (mem_filter.mp hB).2⟩
      omega
    rw [sum_congr rfl hterm, sum_add_distrib, sum_const, nsmul_eq_mul]
    simp
  have hsumTj : ∑ B ∈ Tj, B.card = Tj.card + ∑ B ∈ Tj, (B.card - 1) := by
    have hterm : ∀ B ∈ Tj, B.card = 1 + (B.card - 1) := by
      intro B hB
      have h5 : 1 ≤ B.card := card_pos.mpr ⟨j, (mem_filter.mp hB).2⟩
      omega
    rw [sum_congr rfl hterm, sum_add_distrib, sum_const, nsmul_eq_mul]
    simp
  have upperT : ∑ B ∈ T, B.card ≤ T.card + ((n - 2) + (n - 2)) := by
    have h1 : ∑ B ∈ T, B.card = ∑ B ∈ Ti, B.card + ∑ B ∈ Tj, B.card := by
      rw [Tunion, sum_union Tdisj]
    have h2 : Ti.card + Tj.card = T.card := by
      rw [Tunion, card_union_of_disjoint Tdisj]
    rw [h1, hsumTi, hsumTj]
    omega
  have T2subT : T2 ⊆ T := filter_subset _ _
  have hsumT2 : ∑ B ∈ T2, B.card = 2 * T2.card := by
    rw [sum_congr rfl (fun B hB => show B.card = 2 from (mem_filter.mp hB).2),
      sum_const, nsmul_eq_mul, mul_comm]
    simp
    exact rfl
  have lowerT : 2 * T2.card + 3 * (T.card - T2.card) ≤ ∑ B ∈ T, B.card := by
    have hc : (T \ T2).card = T.card - T2.card := by
      rw [card_sdiff, inter_eq_left.mpr T2subT]
    have hsum3 : ∑ B ∈ T \ T2, (3 : ℕ) = 3 * (T \ T2).card := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      rfl
    have hge : 3 * (T \ T2).card ≤ ∑ B ∈ T \ T2, B.card := by
      rw [← hsum3]
      refine sum_le_sum ?_
      intro B hB
      have hBT : B ∈ T := (mem_sdiff.mp hB).1
      have h2 : 2 ≤ B.card := hK2 B (memK B hBT)
      have hne : B ∉ T2 := (mem_sdiff.mp hB).2
      have hcard : ¬ B.card = 2 := fun hc2 => hne (by rw [hT2def]; exact mem_filter.mpr ⟨hBT, hc2⟩)
      omega
    have hdisjT : Disjoint T2 (T \ T2) := disjoint_sdiff
    have hun : T2 ∪ (T \ T2) = T := by
      ext B
      rw [mem_union, mem_sdiff]
      exact ⟨fun h => h.elim (T2subT ·) fun h => h.1,
        fun hx => or_iff_not_imp_left.mpr fun hn => ⟨hx, hn⟩⟩
    calc 2 * T2.card + 3 * (T.card - T2.card)
        = ∑ B ∈ T2, B.card + 3 * (T \ T2).card := by rw [hsumT2, hc]
      _ ≤ ∑ B ∈ T2, B.card + ∑ B ∈ T \ T2, B.card := Nat.add_le_add_left hge _
      _ = ∑ B ∈ T2 ∪ (T \ T2), B.card := (sum_union hdisjT).symm
      _ = ∑ B ∈ T, B.card := congrArg (∑ B ∈ ·, B.card) hun
  omega
