import OMAStatements.S_arxiv_2304_13299
import Mathlib


theorem OMA.lam_cover_cons {V : Type} [Fintype V] [DecidableEq V] (X : Finset V)
    (D : OMA.S_arxiv_2304_13299.Clusters V) (i j : V) :
    OMA.S_arxiv_2304_13299.coverCount (X ::ₘ D) i j = (if i ∈ X ∧ j ∈ X then 1 else 0) + OMA.S_arxiv_2304_13299.coverCount D i j := by
  by_cases h : i ∈ X ∧ j ∈ X <;> simp [OMA.S_arxiv_2304_13299.coverCount, Multiset.filter_cons, h, add_comm]

theorem OMA.lam_arith (a b x y S : ℕ) (h : x + y = a + b) (h1 : y < a) (h2 : y < b) :
    a ^ 2 + (b ^ 2 + S) < x ^ 2 + (y ^ 2 + S) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h1
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt h2
  have hx : x = y + p + q + 2 := by omega
  subst hx
  nlinarith [Nat.zero_le (p * q)]

theorem OMA.lam_key (N P0 P1 k : ℕ) (h1 : P1 ≤ N) (h2 : P0 < P1) (h3 : N - P0 ≤ k) :
    N - P1 < k := by
  omega

theorem OMA.lam_bound {V : Type} [Fintype V] [DecidableEq V] (D : OMA.S_arxiv_2304_13299.Clusters V) :
    (D.map fun X => X.card ^ 2).sum ≤ Multiset.card D * (Fintype.card V) ^ 2 := by
  have h := Multiset.sum_le_card_nsmul (D.map fun X => X.card ^ 2) ((Fintype.card V) ^ 2) (by
    intro x hx
    obtain ⟨X, -, rfl⟩ := Multiset.mem_map.1 hx
    exact Nat.pow_le_pow_left (Finset.card_le_univ X) 2)
  simpa using h

theorem OMA.lam_step {V : Type} [Fintype V] [DecidableEq V] (A B : Finset V) (D : OMA.S_arxiv_2304_13299.Clusters V)
    (hAB : ¬ A ⊆ B) (hBA : ¬ B ⊆ A) (hd : ¬ Disjoint A B) :
    OMA.S_arxiv_2304_13299.clusterCost ((A ∪ B) ::ₘ (A ∩ B) ::ₘ D) = OMA.S_arxiv_2304_13299.clusterCost (A ::ₘ B ::ₘ D) ∧
    (∀ i j, OMA.S_arxiv_2304_13299.coverCount (A ::ₘ B ::ₘ D) i j ≤ OMA.S_arxiv_2304_13299.coverCount ((A ∪ B) ::ₘ (A ∩ B) ::ₘ D) i j) ∧
    ((A ::ₘ B ::ₘ D).map fun X => X.card ^ 2).sum <
      (((A ∪ B) ::ₘ (A ∩ B) ::ₘ D).map fun X => X.card ^ 2).sum ∧
    (A ∩ B).Nonempty := by
  have hne : (A ∩ B).Nonempty := Finset.not_disjoint_iff_nonempty_inter.1 hd
  have hcard := Finset.card_union_add_card_inter A B
  have h1 : (A ∩ B).card < A.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
    ⟨Finset.inter_subset_left, fun h => hAB (Finset.inter_eq_left.1 h)⟩)
  have h2 : (A ∩ B).card < B.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
    ⟨Finset.inter_subset_right, fun h => hBA (Finset.inter_eq_right.1 h)⟩)
  have h3 : 0 < (A ∩ B).card := Finset.card_pos.2 hne
  refine ⟨?_, ?_, ?_, hne⟩
  · simp only [OMA.S_arxiv_2304_13299.clusterCost, Multiset.map_cons, Multiset.sum_cons]
    omega
  · intro i j
    simp only [OMA.lam_cover_cons, Finset.mem_union, Finset.mem_inter]
    by_cases a1 : i ∈ A <;> by_cases a2 : j ∈ A <;> by_cases b1 : i ∈ B <;>
      by_cases b2 : j ∈ B <;> simp [a1, a2, b1, b2]
  · simp only [Multiset.map_cons, Multiset.sum_cons]
    exact OMA.lam_arith _ _ _ _ _ hcard h1 h2

theorem OMA.lam_uncross {V : Type} [Fintype V] [DecidableEq V] (n : ℕ) :
    ∀ (k : ℕ) (D : OMA.S_arxiv_2304_13299.Clusters V), Multiset.card D = n →
    n * (Fintype.card V) ^ 2 - (D.map fun X => X.card ^ 2).sum ≤ k →
    (∀ A ∈ D, A.Nonempty) →
    ∃ D' : OMA.S_arxiv_2304_13299.Clusters V, OMA.S_arxiv_2304_13299.laminar D' ∧ (∀ A ∈ D', A.Nonempty) ∧
      OMA.S_arxiv_2304_13299.clusterCost D' = OMA.S_arxiv_2304_13299.clusterCost D ∧ ∀ i j, OMA.S_arxiv_2304_13299.coverCount D i j ≤ OMA.S_arxiv_2304_13299.coverCount D' i j := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro D hn hk hne
    by_cases hl : OMA.S_arxiv_2304_13299.laminar D
    · exact ⟨D, hl, hne, rfl, fun _ _ => le_rfl⟩
    · unfold OMA.S_arxiv_2304_13299.laminar at hl
      push_neg at hl
      obtain ⟨A, hA, B, hB, hAB, hBA, hd⟩ := hl
      have hBne : B ≠ A := fun h => hAB (h ▸ subset_rfl)
      have hB' : B ∈ D.erase A := (Multiset.mem_erase_of_ne hBne).2 hB
      obtain ⟨D₂, rfl⟩ : ∃ D₂ : OMA.S_arxiv_2304_13299.Clusters V, D = A ::ₘ B ::ₘ D₂ :=
        ⟨(D.erase A).erase B, by rw [Multiset.cons_erase hB', Multiset.cons_erase hA]⟩
      obtain ⟨hc, hcov, hphi, hne'⟩ := OMA.lam_step A B D₂ hAB hBA hd
      have hcard1 : Multiset.card ((A ∪ B) ::ₘ (A ∩ B) ::ₘ D₂) = n := by
        rw [← hn]
        simp
      have hb1 := OMA.lam_bound ((A ∪ B) ::ₘ (A ∩ B) ::ₘ D₂)
      rw [hcard1] at hb1
      have hne1 : ∀ X ∈ (A ∪ B) ::ₘ (A ∩ B) ::ₘ D₂, X.Nonempty := by
        intro X hX
        simp only [Multiset.mem_cons] at hX
        rcases hX with rfl | rfl | hX
        · exact (hne A (by simp)).mono Finset.subset_union_left
        · exact hne'
        · exact hne X (by simp [hX])
      obtain ⟨D', hl', hne'', hc', hcov'⟩ := ih _ (OMA.lam_key _ _ _ _ hb1 hphi hk)
        ((A ∪ B) ::ₘ (A ∩ B) ::ₘ D₂) hcard1 le_rfl hne1
      exact ⟨D', hl', hne'', hc'.trans hc, fun i j => (hcov i j).trans (hcov' i j)⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13299.main := by
  intro V _ _ G
  unfold OMA.S_arxiv_2304_13299.logCanonicalThreshold OMA.S_arxiv_2304_13299.packingOptimum
  have hbdd : BddBelow {s : ℝ | ∃ (m : ℕ) (a : V → ℕ) (D : OMA.S_arxiv_2304_13299.Clusters V),
      0 < m ∧ OMA.S_arxiv_2304_13299.Covers G m a D ∧ s = OMA.S_arxiv_2304_13299.price m a D} := by
    refine ⟨0, ?_⟩
    rintro s ⟨m, a, D, hm, hC, rfl⟩
    unfold OMA.S_arxiv_2304_13299.price
    positivity
  have hbdd2 : BddBelow {s : ℝ | ∃ (m : ℕ) (a : V → ℕ) (D : OMA.S_arxiv_2304_13299.Clusters V),
      0 < m ∧ OMA.S_arxiv_2304_13299.Covers G m a D ∧ OMA.S_arxiv_2304_13299.laminar D ∧ s = OMA.S_arxiv_2304_13299.price m a D} := by
    refine ⟨0, ?_⟩
    rintro s ⟨m, a, D, hm, hC, hl, rfl⟩
    unfold OMA.S_arxiv_2304_13299.price
    positivity
  have hcov0 : OMA.S_arxiv_2304_13299.Covers G 1 (fun _ => 1) (0 : OMA.S_arxiv_2304_13299.Clusters V) :=
    ⟨by simp, fun i j _ => by
      show 1 ≤ 1 + 1 + _
      omega⟩
  apply le_antisymm
  · refine le_csInf ⟨OMA.S_arxiv_2304_13299.price 1 (fun _ => 1) (0 : OMA.S_arxiv_2304_13299.Clusters V), 1, fun _ => 1, 0, one_pos, hcov0, rfl⟩ ?_
    rintro s ⟨m, a, D, hm, hC, rfl⟩
    obtain ⟨D', hl, hne, hc, hcov⟩ := OMA.lam_uncross (Multiset.card D) _ D rfl le_rfl hC.1
    refine csInf_le hbdd2 ⟨m, a, D', hm, ⟨hne, fun i j hij =>
      le_trans (hC.2 i j hij) (Nat.add_le_add_left (hcov i j) _)⟩, hl, ?_⟩
    unfold OMA.S_arxiv_2304_13299.price
    rw [hc]
  · refine csInf_le_csInf hbdd ⟨OMA.S_arxiv_2304_13299.price 1 (fun _ => 1) (0 : OMA.S_arxiv_2304_13299.Clusters V), 1, fun _ => 1, 0, one_pos,
      hcov0, by simp [OMA.S_arxiv_2304_13299.laminar], rfl⟩ ?_
    rintro s ⟨m, a, D, hm, hC, hl, rfl⟩
    exact ⟨m, a, D, hm, hC, rfl⟩
