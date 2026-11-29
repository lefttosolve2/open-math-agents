import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R4

/-!
# Iterative low-degree line pruning

By induction on `S.card`, if every point `p ∈ S` incident to at least one line in `A`
lies on at least `δ * n` lines in `A`, we take `A' = A`. Otherwise we pick a point
`p ∈ S` with fewer than `δ * n` incident lines in `A`, delete those lines from `A` and
remove `p` from `S`, and apply the induction hypothesis. Each removed point costs at
most `δ * n` deleted lines, so at most `δ * n * S.card` lines are removed in total.
-/

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R3.H1.R4.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R3.H1.R4
-- Credit: @tarnhold

open EuclideanGeometry
open scoped Classical

private lemma prune_aux (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    ∀ k : ℕ, ∀ S : Finset ℝ², S.card = k → ∀ A : Finset (AffineSubspace ℝ ℝ²),
      ∃ A' ⊆ A,
        (A.card : ℝ) ≤ (A'.card : ℝ) + δ * (n : ℝ) * (S.card : ℝ) ∧
        ∀ p ∈ S, (∃ L ∈ A', p ∈ L) → δ * (n : ℝ) ≤ ((A'.filter (fun L => p ∈ L)).card : ℝ) := by
  classical
  intro k
  induction k with
  | zero =>
    intro S hS A
    have hSe : S = ∅ := Finset.card_eq_zero.mp hS
    subst hSe
    exact ⟨A, Finset.Subset.refl A, by simp, fun p hp => (Finset.notMem_empty p hp).elim⟩
  | succ k ih =>
    intro S hS A
    by_cases hgood : ∀ p ∈ S, (∃ L ∈ A, p ∈ L) → δ * (n : ℝ) ≤ ((A.filter (fun L => p ∈ L)).card : ℝ)
    · refine ⟨A, Finset.Subset.refl A, ?_, hgood⟩
      have hnn : 0 ≤ δ * (n : ℝ) * (S.card : ℝ) := by positivity
      linarith
    · push Not at hgood
      obtain ⟨p, hpS, _, hlow⟩ := hgood
      let A1 := A.filter (fun L => p ∉ L)
      let S1 := S.erase p
      have hS1_card : S1.card = k := by
        have h := Finset.card_erase_add_one hpS
        dsimp [S1]
        omega
      obtain ⟨A', hA'sub, hA'card, hA'deg⟩ := ih S1 hS1_card A1
      have hA_split : A.card = A1.card + (A.filter (fun L => p ∈ L)).card := by
        have hdisj : Disjoint A1 (A.filter (fun L => p ∈ L)) :=
          Finset.disjoint_filter.mpr fun _ _ hnp hp => hnp hp
        have hunion : A1 ∪ A.filter (fun L => p ∈ L) = A := by
          ext L
          simp only [Finset.mem_union, A1, Finset.mem_filter]
          constructor
          · rintro (⟨hL, _⟩ | ⟨hL, _⟩) <;> exact hL
          · intro hL
            by_cases hpL : p ∈ L
            · exact Or.inr ⟨hL, hpL⟩
            · exact Or.inl ⟨hL, hpL⟩
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hA_split_R : (A.card : ℝ) = (A1.card : ℝ) + ((A.filter (fun L => p ∈ L)).card : ℝ) := by
        exact_mod_cast hA_split
      have hS_cast : (S.card : ℝ) = (S1.card : ℝ) + 1 := by
        have h := Finset.card_erase_add_one hpS
        exact_mod_cast h.symm
      refine ⟨A', hA'sub.trans (Finset.filter_subset _ A), ?_, ?_⟩
      · nlinarith
      · intro q hqS hqinc
        by_cases hqp : q = p
        · subst hqp
          obtain ⟨L, hLA', hpL⟩ := hqinc
          have hLA1 := hA'sub hLA'
          exact ((Finset.mem_filter.mp hLA1).2 hpL).elim
        · exact hA'deg q (Finset.mem_erase.mpr ⟨hqp, hqS⟩) hqinc

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R4.H1 := by
  intro δ hδ n S A
  exact prune_aux δ hδ n S.card S rfl A
