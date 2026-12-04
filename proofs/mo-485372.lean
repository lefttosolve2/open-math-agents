import OMAStatements.S_mo_485372
import Mathlib

/-!
Charging argument. By induction on the list (generalising the set of used points), the greedy
family consists of pairwise disjoint members of the list, and any pairwise disjoint family Q of
list members avoiding `used` has weight at most k times the greedy weight: the members of Q
meeting the first chosen block A weigh at most f A each and are at most k in number (they have
distinct points in A), the others are handled by induction. Completion by singletons gives a
bounded partition and only adds nonnegative weight.
-/

open OMA.S_mo_485372 in
theorem OMA.solution : type_of% @OMA.S_mo_485372.main := by
  intro n k f L hk hf hL hsort
  have G1 : ∀ (l : List (Block n)) (used : Block n),
      (∀ B ∈ greedy n used l, B ∈ l ∧ Disjoint B used) ∧
      (∀ B ∈ greedy n used l, ∀ C ∈ greedy n used l, B ≠ C → Disjoint B C) := by
    intro l
    induction l with
    | nil => intro used; simp [greedy]
    | cons A rest ih =>
      intro used
      rw [greedy]
      split_ifs with hA
      · obtain ⟨h1, h2⟩ := ih (used ∪ A)
        have h3 : ∀ B ∈ greedy n (used ∪ A) rest, Disjoint B used ∧ Disjoint B A :=
          fun B hB => Finset.disjoint_union_right.mp (h1 B hB).2
        refine ⟨?_, ?_⟩
        · intro B hB
          rcases Finset.mem_insert.mp hB with rfl | hB
          · exact ⟨List.mem_cons.mpr (Or.inl rfl), hA⟩
          · exact ⟨List.mem_cons.mpr (Or.inr (h1 B hB).1), (h3 B hB).1⟩
        · intro B hB C hC hBC
          rcases Finset.mem_insert.mp hB with rfl | hB
          · rcases Finset.mem_insert.mp hC with rfl | hC
            · exact absurd rfl hBC
            · exact (h3 C hC).2.symm
          · rcases Finset.mem_insert.mp hC with rfl | hC
            · exact (h3 B hB).2
            · exact h2 B hB C hC hBC
      · obtain ⟨h1, h2⟩ := ih used
        exact ⟨fun B hB => ⟨List.mem_cons.mpr (Or.inr (h1 B hB).1), (h1 B hB).2⟩, h2⟩
  have G2 : ∀ (l : List (Block n)) (used : Block n),
      (∀ A ∈ l, A.Nonempty ∧ A.card ≤ k) → l.Pairwise (fun A B => f B ≤ f A) →
      ∀ Q : Finset (Block n), (∀ A ∈ Q, A ∈ l ∧ Disjoint A used) →
      (∀ A ∈ Q, ∀ B ∈ Q, A ≠ B → Disjoint A B) →
      ∑ A ∈ Q, f A ≤ (k : ℝ) * ∑ B ∈ greedy n used l, f B := by
    intro l
    induction l with
    | nil =>
      intro used _ _ Q hQ _
      have hQe : Q = ∅ := Finset.eq_empty_of_forall_notMem fun A hA => by
        have := (hQ A hA).1
        simp at this
      simp [hQe, greedy]
    | cons A rest ih =>
      intro used hl hs Q hQ hQd
      rw [List.pairwise_cons] at hs
      have hrest : ∀ B ∈ rest, B.Nonempty ∧ B.card ≤ k :=
        fun B hB => hl B (List.mem_cons.mpr (Or.inr hB))
      have hAne := (hl A (List.mem_cons.mpr (Or.inl rfl))).1
      rw [greedy]
      split_ifs with hA
      · have hAG : A ∉ greedy n (used ∪ A) rest := by
          intro h
          have := Finset.disjoint_union_right.mp ((G1 rest (used ∪ A)).1 A h).2
          exact hAne.ne_empty ((Finset.disjoint_self_iff_empty _).mp this.2)
        rw [Finset.sum_insert hAG]
        rw [← Finset.sum_filter_add_sum_filter_not Q (fun B => Disjoint B A)]
        have hQ2 : ∑ B ∈ Q.filter (fun B => Disjoint B A), f B
            ≤ (k : ℝ) * ∑ B ∈ greedy n (used ∪ A) rest, f B := by
          refine ih (used ∪ A) hrest hs.2 _ ?_ ?_
          · intro B hB
            rw [Finset.mem_filter] at hB
            obtain ⟨hBl, hBu⟩ := hQ B hB.1
            refine ⟨?_, Finset.disjoint_union_right.mpr ⟨hBu, hB.2⟩⟩
            rcases List.mem_cons.mp hBl with rfl | h
            · exact absurd ((Finset.disjoint_self_iff_empty _).mp hB.2) hAne.ne_empty
            · exact h
          · intro B hB C hC hBC
            exact hQd B (Finset.mem_filter.mp hB).1 C (Finset.mem_filter.mp hC).1 hBC
        have hQ1 : ∑ B ∈ Q.filter (fun B => ¬ Disjoint B A), f B ≤ (k : ℝ) * f A := by
          have hcard : (Q.filter (fun B => ¬ Disjoint B A)).card ≤ k := by
            have hg : ∀ B ∈ Q.filter (fun B => ¬ Disjoint B A), ∃ x, x ∈ B ∧ x ∈ A := by
              intro B hB
              rw [Finset.mem_filter, Finset.not_disjoint_iff] at hB
              exact hB.2
            have : Nonempty (Fin n) := ⟨hAne.choose⟩
            choose! g hgB hgA using hg
            calc (Q.filter (fun B => ¬ Disjoint B A)).card ≤ A.card :=
                  Finset.card_le_card_of_injOn g (fun B hB => hgA B hB) (by
                    intro B hB C hC hBC
                    by_contra hne
                    have hd := hQd B (Finset.mem_filter.mp hB).1 C (Finset.mem_filter.mp hC).1 hne
                    exact Finset.disjoint_left.mp hd (hgB B hB) (by rw [hBC]; exact hgB C hC))
              _ ≤ k := (hl A (List.mem_cons.mpr (Or.inl rfl))).2
          calc ∑ B ∈ Q.filter (fun B => ¬ Disjoint B A), f B
              ≤ (Q.filter (fun B => ¬ Disjoint B A)).card • f A := by
                apply Finset.sum_le_card_nsmul
                intro B hB
                rcases List.mem_cons.mp (hQ B (Finset.mem_filter.mp hB).1).1 with h | h
                · rw [h]
                · exact hs.1 B h
            _ = ((Q.filter (fun B => ¬ Disjoint B A)).card : ℝ) * f A := nsmul_eq_mul _ _
            _ ≤ (k : ℝ) * f A := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hf A)
        linarith
      · refine ih used hrest hs.2 Q ?_ hQd
        intro B hB
        obtain ⟨hBl, hBu⟩ := hQ B hB
        refine ⟨?_, hBu⟩
        rcases List.mem_cons.mp hBl with rfl | h
        · exact absurd hBu hA
        · exact h
  intro P
  obtain ⟨G1a, G1b⟩ := G1 L ∅
  have hPdef : P = greedy n ∅ L ∪
      (Finset.univ \ (greedy n ∅ L).biUnion id).image (fun i : Fin n => ({i} : Block n)) := rfl
  have hBP : boundedPartition n k P := by
    refine ⟨?_, ?_, ?_⟩
    · intro A hA
      rw [hPdef, Finset.mem_union, Finset.mem_image] at hA
      rcases hA with hA | ⟨i, -, rfl⟩
      · exact (hL A).mp (G1a A hA).1
      · exact ⟨Finset.singleton_nonempty i, by rw [Finset.card_singleton]; exact hk⟩
    · intro A hA B hB hAB
      rw [hPdef, Finset.mem_union, Finset.mem_image] at hA hB
      rcases hA with hA | ⟨i, hi, rfl⟩
      · rcases hB with hB | ⟨j, hj, rfl⟩
        · exact G1b A hA B hB hAB
        · rw [Finset.disjoint_singleton_right]
          intro hjA
          rw [Finset.mem_sdiff] at hj
          exact hj.2 (Finset.mem_biUnion.mpr ⟨A, hA, hjA⟩)
      · rcases hB with hB | ⟨j, -, rfl⟩
        · rw [Finset.disjoint_singleton_left]
          intro hiB
          rw [Finset.mem_sdiff] at hi
          exact hi.2 (Finset.mem_biUnion.mpr ⟨B, hB, hiB⟩)
        · rw [Finset.disjoint_singleton]
          intro hij
          exact hAB (by rw [hij])
    · rw [Finset.eq_univ_iff_forall]
      intro i
      rw [Finset.mem_biUnion]
      by_cases hi : i ∈ (greedy n ∅ L).biUnion id
      · obtain ⟨A, hA, hiA⟩ := Finset.mem_biUnion.mp hi
        exact ⟨A, by rw [hPdef]; exact Finset.mem_union_left _ hA, hiA⟩
      · refine ⟨{i}, ?_, Finset.mem_singleton_self i⟩
        rw [hPdef]
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩)
  refine ⟨hBP, fun Q hQ => ?_⟩
  have h1 : ∑ A ∈ Q, f A ≤ (k : ℝ) * ∑ B ∈ greedy n ∅ L, f B :=
    G2 L ∅ (fun A hA => (hL A).mp hA) hsort Q
      (fun A hA => ⟨(hL A).mpr (hQ.1 A hA), Finset.disjoint_empty_right A⟩) hQ.2.1
  have h2 : ∑ B ∈ greedy n ∅ L, f B ≤ ∑ B ∈ P, f B := by
    rw [hPdef]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun B _ _ => hf B)
  show ∑ A ∈ Q, f A ≤ (k : ℝ) * ∑ B ∈ P, f B
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) k)
  linarith
