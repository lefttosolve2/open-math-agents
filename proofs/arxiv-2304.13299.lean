import OMAStatements.S_arxiv_2304_13299

-- Problem: Invariants of Binomial Edge Ideals via Linear Programs
-- Upstream: formal-conjectures statements/arxiv-2304.13299.lean:0 (declaration OMA.S_arxiv_2304_13299.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Arxiv2304_13299_Proof

open OMA.S_arxiv_2304_13299 Multiset

private def pot {V : Type} (D : Clusters V) : ℕ :=
  (D.map fun A => A.card ^ 2).sum

private lemma pot_le {V : Type} [Fintype V] (D : Clusters V) :
    pot D ≤ D.card * Fintype.card V ^ 2 := by
  induction D using Multiset.induction_on with
  | empty =>
    simp [pot]
  | cons A D ih =>
    simp only [pot, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at ih ⊢
    have hA : A.card ≤ Fintype.card V := Finset.card_le_univ A
    have hA2 : A.card ^ 2 ≤ Fintype.card V ^ 2 := Nat.pow_le_pow_left hA 2
    nlinarith

private lemma uncross_pair_coverCount {V : Type} [DecidableEq V]
    (A B : Finset V) (D₀ : Clusters V) (i j : V) :
    coverCount (A ::ₘ B ::ₘ D₀) i j ≤ coverCount ((A ∪ B) ::ₘ (A ∩ B) ::ₘ D₀) i j := by
  classical
  simp only [coverCount, Multiset.filter_cons]
  by_cases hiA : i ∈ A <;> by_cases hjA : j ∈ A <;>
    by_cases hiB : i ∈ B <;> by_cases hjB : j ∈ B <;>
    simp [Finset.mem_union, Finset.mem_inter, hiA, hjA, hiB, hjB]

private lemma uncross_pair_cost {V : Type} [DecidableEq V]
    (A B : Finset V) (D₀ : Clusters V)
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : (A ∩ B).Nonempty) :
    clusterCost ((A ∪ B) ::ₘ (A ∩ B) ::ₘ D₀) = clusterCost (A ::ₘ B ::ₘ D₀) := by
  simp only [clusterCost, Multiset.map_cons, Multiset.sum_cons]
  have h1 : 0 < A.card := hA.card_pos
  have h2 : 0 < B.card := hB.card_pos
  have h3 : 0 < (A ∩ B).card := hAB.card_pos
  have h4 : 0 < (A ∪ B).card := (hA.mono Finset.subset_union_left).card_pos
  have hcard : (A ∪ B).card + (A ∩ B).card = A.card + B.card :=
    Finset.card_union_add_card_inter A B
  omega

private lemma uncross_pair_pot_lt {V : Type} [DecidableEq V]
    (A B : Finset V) (D₀ : Clusters V)
    (h1 : ¬ A ⊆ B) (h2 : ¬ B ⊆ A) :
    pot (A ::ₘ B ::ₘ D₀) < pot ((A ∪ B) ::ₘ (A ∩ B) ::ₘ D₀) := by
  simp only [pot, Multiset.map_cons, Multiset.sum_cons]
  have hu : 1 ≤ (A \ B).card := by
    rcases Finset.not_subset.mp h1 with ⟨x, hxA, hxB⟩
    exact Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxA, hxB⟩⟩
  have hv : 1 ≤ (B \ A).card := by
    rcases Finset.not_subset.mp h2 with ⟨x, hxB, hxA⟩
    exact Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxB, hxA⟩⟩
  have hA : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
  have hB : (B \ A).card + (A ∩ B).card = B.card := by
    rw [Finset.inter_comm]
    exact Finset.card_sdiff_add_card_inter B A
  have hU : (A ∪ B).card + (A ∩ B).card = A.card + B.card :=
    Finset.card_union_add_card_inter A B
  nlinarith

private lemma exists_laminar_same_cost {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : ℕ) (a : V → ℕ) :
    ∀ k : ℕ, ∀ D : Clusters V,
      D.card * Fintype.card V ^ 2 - pot D = k →
      Covers G m a D →
      ∃ D' : Clusters V, Covers G m a D' ∧ laminar D' ∧ clusterCost D' = clusterCost D := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro D hk hcov
    by_cases hlam : laminar D
    · exact ⟨D, hcov, hlam, rfl⟩
    · simp only [laminar, not_forall, not_or] at hlam
      rcases hlam with ⟨A, hAD, B, hBD, hAB_nsub, hBA_nsub, hndisj⟩
      have hne : B ≠ A := by
        intro hEq
        exact hBA_nsub (hEq ▸ Finset.Subset.rfl)
      have hBD_erase : B ∈ D.erase A := (Multiset.mem_erase_of_ne hne).mpr hBD
      set D₀ : Clusters V := (D.erase A).erase B
      have hD_eq : D = A ::ₘ B ::ₘ D₀ := by
        rw [Multiset.cons_erase hBD_erase, Multiset.cons_erase hAD]
      have hA_ne : A.Nonempty := hcov.1 A hAD
      have hB_ne : B.Nonempty := hcov.1 B hBD
      have hInter_ne : (A ∩ B).Nonempty := by
        rcases Finset.not_disjoint_iff.mp hndisj with ⟨x, hxA, hxB⟩
        exact ⟨x, Finset.mem_inter.mpr ⟨hxA, hxB⟩⟩
      set D₁ : Clusters V := (A ∪ B) ::ₘ (A ∩ B) ::ₘ D₀
      have hcov₁ : Covers G m a D₁ := by
        refine ⟨?_, ?_⟩
        · intro C hC
          simp only [D₁, Multiset.mem_cons] at hC
          rcases hC with rfl | rfl | hC₀
          · exact hA_ne.mono Finset.subset_union_left
          · exact hInter_ne
          · exact hcov.1 C (hD_eq.symm ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hC₀))
        · intro i j hij
          have h0 := hcov.2 i j hij
          rw [hD_eq] at h0
          exact le_trans h0 (Nat.add_le_add_left (uncross_pair_coverCount A B D₀ i j) (a i + a j))
      have hcost₁ : clusterCost D₁ = clusterCost D := by
        rw [hD_eq]
        exact uncross_pair_cost A B D₀ hA_ne hB_ne hInter_ne
      have hcard₁ : D₁.card = D.card := by
        rw [hD_eq]
        simp [D₁]
      have hpot_lt : pot D < pot D₁ := by
        rw [hD_eq]
        exact uncross_pair_pot_lt A B D₀ hAB_nsub hBA_nsub
      have hpot₁_le : pot D₁ ≤ D₁.card * Fintype.card V ^ 2 := pot_le D₁
      have hk₁ : D₁.card * Fintype.card V ^ 2 - pot D₁ < k := by
        rw [hcard₁] at hpot₁_le ⊢
        omega
      rcases ih _ hk₁ D₁ rfl hcov₁ with ⟨D', hcov', hlam', hcost'⟩
      exact ⟨D', hcov', hlam', hcost'.trans hcost₁⟩

end Arxiv2304_13299_Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13299.main := by
  intro V _ _ G
  unfold OMA.S_arxiv_2304_13299.logCanonicalThreshold OMA.S_arxiv_2304_13299.packingOptimum
  congr 1
  ext s
  constructor
  · rintro ⟨m, a, D, hm, hcov, _, rfl⟩
    exact ⟨m, a, D, hm, hcov, rfl⟩
  · rintro ⟨m, a, D, hm, hcov, rfl⟩
    rcases Arxiv2304_13299_Proof.exists_laminar_same_cost G m a _ D rfl hcov with
      ⟨D', hcov', hlam', hcost'⟩
    refine ⟨m, a, D', hm, hcov', hlam', ?_⟩
    simp only [OMA.S_arxiv_2304_13299.price, hcost']
