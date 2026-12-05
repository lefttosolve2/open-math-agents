import OMAStatements.S_arxiv_2105_04147
import Mathlib

/-!
Every word in the bb set starts with `true`, every word in the ab and ba sets starts with `false`,
and the ab and ba sets are nested. This invariant holds at every index, by induction: the head
conditions come from `addBit`, and nesting is preserved by each branch of the recursion.
Disjointness follows from the head conditions.
-/

open OMA.S_arxiv_2105_04147 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2105_04147.main := by
  classical
  intro ℓ F _ i _
  have hcons : ∀ (b : Bool) (s : Set (List Bool)), ∀ w ∈ addBit b s, w.head? = some b := by
    rintro b s _ ⟨w, _, rfl⟩
    rfl
  have hs : ∀ j, partialWeights ℓ F (j + 1) =
      (addBit true (if sameClass (F j).1 (F j).2
          then (partialWeights ℓ F j).2.1 ∪ (partialWeights ℓ F j).2.2
          else (partialWeights ℓ F j).1),
        addBit false (if sameClass (F (j + 1)).1 (F j).1 then (partialWeights ℓ F j).2.1
          else (partialWeights ℓ F j).2.2 ∪ (partialWeights ℓ F j).1),
        addBit false (if sameClass (F (j + 1)).2 (F j).2 then (partialWeights ℓ F j).2.2
          else (partialWeights ℓ F j).2.1 ∪ (partialWeights ℓ F j).1)) := fun _ => rfl
  have claim : ∀ n, (∀ w ∈ (partialWeights ℓ F n).1, w.head? = some true) ∧
      (∀ w ∈ (partialWeights ℓ F n).2.1, w.head? = some false) ∧
      (∀ w ∈ (partialWeights ℓ F n).2.2, w.head? = some false) ∧
      ((partialWeights ℓ F n).2.1 ⊆ (partialWeights ℓ F n).2.2 ∨
        (partialWeights ℓ F n).2.2 ⊆ (partialWeights ℓ F n).2.1) := by
    intro n
    induction n with
    | zero =>
      have h0 : partialWeights ℓ F 0 =
          (if ℓ = 1 ∧ ((F 0).1 = .A ∨ (F 0).1 = .B ∨ (F 0).2 = .A ∨ (F 0).2 = .B)
            then ∅ else {[true]},
            if (F 0).1 = .O then ∅ else {[false]},
            if (F 0).2 = .O then ∅ else {[false]}) := rfl
      rw [h0]
      dsimp only
      split_ifs <;> simp
    | succ j ih =>
      rw [hs j]
      generalize partialWeights ℓ F j = t at ih
      obtain ⟨bb, ab, ba⟩ := t
      dsimp only at ih ⊢
      obtain ⟨-, -, -, h4⟩ := ih
      refine ⟨hcons _ _, hcons _ _, hcons _ _, ?_⟩
      have key : (if sameClass (F (j + 1)).1 (F j).1 then ab else ba ∪ bb) ⊆
            (if sameClass (F (j + 1)).2 (F j).2 then ba else ab ∪ bb) ∨
          (if sameClass (F (j + 1)).2 (F j).2 then ba else ab ∪ bb) ⊆
            (if sameClass (F (j + 1)).1 (F j).1 then ab else ba ∪ bb) := by
        split_ifs
        · exact h4
        · exact Or.inl Set.subset_union_left
        · exact Or.inr Set.subset_union_left
        · rcases h4 with h | h
          · exact Or.inr (Set.union_subset_union_left bb h)
          · exact Or.inl (Set.union_subset_union_left bb h)
      rcases key with h | h
      · exact Or.inl (Set.image_mono h)
      · exact Or.inr (Set.image_mono h)
  have hI := claim i
  generalize partialWeights ℓ F i = t at hI ⊢
  obtain ⟨bb, ab, ba⟩ := t
  dsimp only at hI ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hI
  refine ⟨Set.disjoint_left.2 fun w hw hw' => ?_, Set.disjoint_left.2 fun w hw hw' => ?_, h4⟩
  · have e := (h2 w hw).symm.trans (h1 w hw')
    simp at e
  · have e := (h3 w hw).symm.trans (h1 w hw')
    simp at e
