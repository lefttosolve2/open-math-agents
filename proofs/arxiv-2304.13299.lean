import OMAStatements.S_arxiv_2304_13299

/-!
Uncross two overlapping incomparable subsets by replacing them with their union
and intersection. The cost is preserved and edge coverage can only increase.
The sum of squared cardinalities strictly increases and is bounded.
-/

open scoped BigOperators

namespace OMA.S_arxiv_2304_13299

open Multiset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private def score (D : Clusters V) : ℕ :=
  (D.map fun A => A.card ^ 2).sum

omit [DecidableEq V] in
private theorem score_bound (D : Clusters V) : score D ≤ D.card * (Fintype.card V)^2 := by
  induction D using Multiset.induction_on with
  | empty => simp [score]
  | cons A D ih =>
    have hc : A.card ≤ Fintype.card V := Finset.card_le_univ A
    have h2 : A.card ^ 2 ≤ (Fintype.card V)^2 := Nat.pow_le_pow_left hc _
    simp only [score, map_cons, sum_cons, card_cons] at ih ⊢
    rw [Nat.add_mul]
    omega

omit [Fintype V] in
private theorem clusterCost_uncross (A B : Finset V) (D : Clusters V)
    (h : (A ∩ B).Nonempty) :
    clusterCost ((A ∪ B) ::ₘ (A ∩ B) ::ₘ D) = clusterCost (A ::ₘ B ::ₘ D) := by
  have hA := Finset.card_pos.mpr (h.mono Finset.inter_subset_left)
  have hB := Finset.card_pos.mpr (h.mono Finset.inter_subset_right)
  have hU : 0 < (A ∪ B).card := Finset.card_pos.mpr (h.mono (Finset.inter_subset_left.trans Finset.subset_union_left))
  have hI := Finset.card_pos.mpr h
  have hc := Finset.card_union_add_card_inter A B
  simp only [clusterCost, map_cons, sum_cons]
  omega

omit [Fintype V] in
private theorem count_uncross (A B : Finset V) (D : Clusters V) (i j : V) :
    coverCount (A ::ₘ B ::ₘ D) i j ≤ coverCount ((A ∪ B) ::ₘ (A ∩ B) ::ₘ D) i j := by
  by_cases hiA : i ∈ A <;> by_cases hjA : j ∈ A <;>
    by_cases hiB : i ∈ B <;> by_cases hjB : j ∈ B <;>
    simp [coverCount, hiA, hjA, hiB, hjB]

omit [Fintype V] in
private theorem score_uncross (A B : Finset V) (D : Clusters V)
    (hAB : ¬ A ⊆ B) (hBA : ¬ B ⊆ A) :
    score (A ::ₘ B ::ₘ D) < score ((A ∪ B) ::ₘ (A ∩ B) ::ₘ D) := by
  have h1 : (A ∩ B).card < A.card :=
    Finset.card_lt_card (ssubset_of_subset_not_subset Finset.inter_subset_left (by
      intro h; exact hAB (h.trans Finset.inter_subset_right)))
  have h2 : (A ∩ B).card < B.card :=
    Finset.card_lt_card (ssubset_of_subset_not_subset Finset.inter_subset_right (by
      intro h; exact hBA (h.trans Finset.inter_subset_left)))
  have hc := Finset.card_union_add_card_inter A B
  simp only [score, map_cons, sum_cons]
  have hmul := Nat.mul_pos (Nat.sub_pos_of_lt h1) (Nat.sub_pos_of_lt h2)
  have ha : (A ∩ B).card + (A.card - (A ∩ B).card) = A.card := by omega
  have hb : (A ∩ B).card + (B.card - (A ∩ B).card) = B.card := by omega
  have hu : (A ∩ B).card + (A.card - (A ∩ B).card) + (B.card - (A ∩ B).card) =
      (A ∪ B).card := by omega
  calc
    _ < A.card ^ 2 + (B.card ^ 2 + (D.map fun A => A.card ^ 2).sum) +
        2 * ((A.card - (A ∩ B).card) * (B.card - (A ∩ B).card)) := by omega
    _ = _ := by
      conv_lhs =>
        congr
        · congr
          · rw [← ha]
          · congr
            · rw [← hb]
            · skip
        · skip
      rw [← hu]
      ring

private theorem laminarize (G : SimpleGraph V) (m : ℕ) (a : V → ℕ)
    (D : Clusters V) (hD : Covers G m a D) :
    ∃ E : Clusters V, Covers G m a E ∧ laminar E ∧ clusterCost E = clusterCost D := by
  generalize hN : D.card * (Fintype.card V)^2 - score D = N
  induction N using Nat.strong_induction_on generalizing D with
  | h N ih =>
    by_cases hl : laminar D
    · exact ⟨D, hD, hl, rfl⟩
    · unfold laminar at hl
      push Not at hl
      obtain ⟨A, hA, B, hB, hAB, hBA, hd⟩ := hl
      have hne : B ≠ A := fun h => hAB (h ▸ Finset.Subset.refl A)
      have hI : (A ∩ B).Nonempty := by
        simpa only [Finset.disjoint_iff_inter_eq_empty, Finset.nonempty_iff_ne_empty] using hd
      obtain ⟨D', rfl⟩ := Multiset.exists_cons_of_mem hA
      have hB' : B ∈ D' := (Multiset.mem_cons.mp hB).resolve_left hne
      obtain ⟨D'', rfl⟩ := Multiset.exists_cons_of_mem hB'
      let F := (A ∪ B) ::ₘ (A ∩ B) ::ₘ D''
      have hF : Covers G m a F := by
        constructor
        · intro C hC
          simp only [F, Multiset.mem_cons] at hC
          rcases hC with rfl | rfl | hC
          · exact hI.mono (Finset.inter_subset_left.trans Finset.subset_union_left)
          · exact hI
          · exact hD.1 _ (by simp [hC])
        · intro i j hij
          have h := hD.2 i j hij
          have hc := count_uncross A B D'' i j
          change m ≤ a i + a j + coverCount ((A ∪ B) ::ₘ (A ∩ B) ::ₘ D'') i j
          omega
      have hlt : F.card * (Fintype.card V)^2 - score F < N := by
        have hcard : F.card = (A ::ₘ B ::ₘ D'').card := by simp [F]
        have hmax := score_bound F
        have hscore := score_uncross A B D'' hAB hBA
        change score (A ::ₘ B ::ₘ D'') < score F at hscore
        rw [← hN, hcard]
        rw [hcard] at hmax
        omega
      obtain ⟨E, hE, hL, hcost⟩ := ih _ hlt F hF rfl
      exact ⟨E, hE, hL, hcost.trans (clusterCost_uncross A B D'' hI)⟩

theorem packing_eq_threshold (G : SimpleGraph V) : logCanonicalThreshold G = packingOptimum G := by
  unfold logCanonicalThreshold packingOptimum
  congr 1
  ext s
  constructor
  · rintro ⟨m, a, D, hm, hD, _, rfl⟩
    exact ⟨m, a, D, hm, hD, rfl⟩
  · rintro ⟨m, a, D, hm, hD, rfl⟩
    obtain ⟨E, hE, hLam, heq⟩ := laminarize G m a D hD
    exact ⟨m, a, E, hm, hE, hLam, by simp [price, heq]⟩

end

end OMA.S_arxiv_2304_13299

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13299.main :=
  @OMA.S_arxiv_2304_13299.packing_eq_threshold
