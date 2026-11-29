import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3_H3_R2

-- Step Erdos101.erdos_101.R2.H1.R2.H2.R3.H2.R3.H3.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R2.H2.R3.H2.R3.H3.R2
-- Credit: @theopavlove
-- H1 := ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) (d : ℝ), 0 ≤ d →     ∃ C ⊆ A, (A.card : ℝ) - d * (S.card : ℝ) ≤ C.card ∧       ∀ p ∈ S, 0 < (C.filter (fun L => p ∈ L)).card →         d ≤ ((C.filter (fun L => p ∈ L)).card : ℝ)

open Finset
open scoped EuclideanGeometry Classical

namespace OMA.Erdos101Prune

/-- Degree-pruning by strong induction on `A.card`. We track the set `T` of pruned points;
each pruned point `q` comes with a witness line of the *current* `A` that was deleted with
it, so a point whose lines are all deleted can never enter `T` twice. This gives
`#(A \ C) < d * #T ≤ d * #S`, and every point of `S` has `C`-degree `0` or at least `d`. -/
theorem prune (S : Finset ℝ²) (d : ℝ) (hd : 0 ≤ d) :
    ∀ n : ℕ, ∀ A : Finset (AffineSubspace ℝ ℝ²), A.card ≤ n →
    ∃ C : Finset (AffineSubspace ℝ ℝ²), ∃ T : Finset ℝ²,
      C ⊆ A ∧ T ⊆ S ∧
      (∀ q ∈ T, ∃ L, L ∈ A ∧ q ∈ L ∧ L ∉ C) ∧
      ((A \ C).card : ℝ) ≤ d * (T.card : ℝ) ∧
      ∀ q ∈ S, 0 < (C.filter (fun L => q ∈ L)).card →
        d ≤ ((C.filter (fun L => q ∈ L)).card : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro A hAn
    have hA : A = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hAn)
    subst hA
    refine ⟨∅, ∅, empty_subset _, empty_subset _, fun q hq => absurd hq (by simp), ?_, ?_⟩
    · simp
    · intro q hqS hq0
      simp at hq0
  | succ n ih =>
    intro A hAn
    by_cases hex : ∃ p ∈ S, 0 < (A.filter (fun L => p ∈ L)).card ∧
        ((A.filter (fun L => p ∈ L)).card : ℝ) < d
    · obtain ⟨p, hpS, hp0, hpd⟩ := hex
      obtain ⟨L₀, hL₀⟩ := Finset.card_pos.mp hp0
      have hDA : (A.filter (fun L => p ∈ L)) ⊆ A := Finset.filter_subset _ _
      have hUAD : A ∪ (A.filter (fun L => p ∈ L)) = A := by
        ext L
        simp only [Finset.mem_union]
        refine ⟨fun h => ?_, Or.inl⟩
        rcases h with h | h
        · exact h
        · exact hDA h
      have hAA' : (A \ (A.filter (fun L => p ∈ L))).card + (A.filter (fun L => p ∈ L)).card
          = A.card := by
        have h1 := Finset.card_sdiff_add_card A (A.filter (fun L => p ∈ L))
        rw [hUAD] at h1
        exact h1
      have hA'le : (A \ (A.filter (fun L => p ∈ L))).card ≤ n := by omega
      obtain ⟨C, T, hCsubA', hTsubS, hTwit, hsize, hprop⟩ :=
        ih (A \ (A.filter (fun L => p ∈ L))) hA'le
      have hpnotT : p ∉ T := by
        intro hpT
        obtain ⟨L, hLA', hpL, -⟩ := hTwit p hpT
        exact (Finset.mem_sdiff.mp hLA').2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hLA').1, hpL⟩)
      have hCsubA : C ⊆ A := fun L hL => (Finset.mem_sdiff.mp (hCsubA' hL)).1
      have hUAC : A ∪ C = A := by
        ext L
        simp only [Finset.mem_union]
        refine ⟨fun h => ?_, Or.inl⟩
        rcases h with h | h
        · exact h
        · exact hCsubA h
      have hUA'C : (A \ (A.filter (fun L => p ∈ L))) ∪ C
          = A \ (A.filter (fun L => p ∈ L)) := by
        ext L
        simp only [Finset.mem_union, Finset.mem_sdiff]
        refine ⟨fun h => ?_, Or.inl⟩
        rcases h with h | h
        · exact h
        · exact Finset.mem_sdiff.mp (hCsubA' h)
      have hcard : (A \ C).card
          = ((A \ (A.filter (fun L => p ∈ L))) \ C).card
            + (A.filter (fun L => p ∈ L)).card := by
        have e1 := Finset.card_sdiff_add_card A C
        rw [hUAC] at e1
        have e2 := Finset.card_sdiff_add_card (A \ (A.filter (fun L => p ∈ L))) C
        rw [hUA'C] at e2
        omega
      refine ⟨C, insert p T, hCsubA, Finset.insert_subset hpS hTsubS, ?_, ?_, hprop⟩
      · intro q hq
        by_cases hqp : q = p
        · subst hqp
          refine ⟨L₀, hDA hL₀, (Finset.mem_filter.mp hL₀).2, ?_⟩
          intro hcon
          exact (Finset.mem_sdiff.mp (hCsubA' hcon)).2 hL₀
        · have hqT : q ∈ T := by
            by_contra hqT'
            rcases Finset.mem_insert.mp hq with h | h
            · exact hqp h
            · exact hqT' h
          obtain ⟨L, hLA', hqL, hLnC⟩ := hTwit q hqT
          exact ⟨L, (Finset.mem_sdiff.mp hLA').1, hqL, hLnC⟩
      · have hinscard : (insert p T).card = T.card + 1 :=
          Finset.card_insert_of_notMem hpnotT
        have h4 : d * ((T.card : ℝ) + 1) = d * (T.card : ℝ) + d := by ring
        have h5 : ((A \ C).card : ℝ)
            = (((A \ (A.filter (fun L => p ∈ L))) \ C).card : ℝ)
              + ((A.filter (fun L => p ∈ L)).card : ℝ) := by
          rw [hcard]; push_cast; ring
        rw [hinscard]
        push_cast
        linarith
    · refine ⟨A, ∅, subset_rfl, empty_subset _, fun q hq => absurd hq (by simp), ?_, ?_⟩
      · simp
      · intro q hqS hq0
        have hq' : ¬(((A.filter (fun L => q ∈ L)).card : ℝ) < d) := by
          intro hlt
          exact hex ⟨q, hqS, hq0, hlt⟩
        rcases lt_or_ge ((A.filter (fun L => q ∈ L)).card : ℝ) d with h | h
        · exact absurd h hq'
        · exact h

end OMA.Erdos101Prune

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3_H3_R2.H1 := by
  intro S A d hd
  obtain ⟨C, T, hCsubA, hTsubS, -, hsize, hprop⟩ :=
    OMA.Erdos101Prune.prune S d hd A.card A (le_refl _)
  refine ⟨C, hCsubA, ?_, hprop⟩
  have hUAC : A ∪ C = A := by
    ext L
    simp only [Finset.mem_union]
    refine ⟨fun h => ?_, Or.inl⟩
    rcases h with h | h
    · exact h
    · exact hCsubA h
  have h1 : (A \ C).card + C.card = A.card := by
    have h2 := Finset.card_sdiff_add_card A C
    rw [hUAC] at h2
    exact h2
  have h2 : (T.card : ℝ) ≤ (S.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hTsubS)
  have h3 : ((A \ C).card : ℝ) ≤ d * (S.card : ℝ) :=
    hsize.trans (mul_le_mul_of_nonneg_left h2 hd)
  have h4 : (A.card : ℝ) = ((A \ C).card : ℝ) + (C.card : ℝ) := by
    rw [← h1]; push_cast; ring
  linarith
