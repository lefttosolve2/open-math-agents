import OMAStatements.S_arxiv_2105_04147
import Mathlib

namespace P210504147
open OMA.S_arxiv_2105_04147

def Good (t : Set (List Bool) × Set (List Bool) × Set (List Bool)) : Prop :=
  Disjoint t.2.1 t.1 ∧ Disjoint t.2.2 t.1 ∧ (t.2.1 ⊆ t.2.2 ∨ t.2.2 ⊆ t.2.1)

theorem disj_ft (X Z : Set (List Bool)) : Disjoint (addBit false X) (addBit true Z) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, -, rfl⟩ ⟨z, -, hz⟩
  simp at hz

theorem step_ok (bb ab ba X Y Z : Set (List Bool)) (h : ab ⊆ ba ∨ ba ⊆ ab)
    (hX : X = ab ∨ X = ba ∪ bb) (hY : Y = ba ∨ Y = ab ∪ bb) :
    Good (addBit true Z, addBit false X, addBit false Y) := by
  refine ⟨disj_ft X Z, disj_ft Y Z, ?_⟩
  have hXY : X ⊆ Y ∨ Y ⊆ X := by
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · exact h
    · exact Or.inl Set.subset_union_left
    · exact Or.inr Set.subset_union_left
    · rcases h with h | h
      · exact Or.inr (Set.union_subset_union_left bb h)
      · exact Or.inl (Set.union_subset_union_left bb h)
  rcases hXY with h' | h'
  · exact Or.inl (Set.image_mono h')
  · exact Or.inr (Set.image_mono h')

theorem all_good (ℓ : ℕ) (F : ℕ → Letter × Letter) : ∀ i, Good (partialWeights ℓ F i) := by
  classical
  intro i
  induction i with
  | zero =>
    have e : partialWeights ℓ F 0 =
        (if ℓ = 1 ∧ ((F 0).1 = .A ∨ (F 0).1 = .B ∨ (F 0).2 = .A ∨ (F 0).2 = .B)
          then ∅ else {[true]},
          if (F 0).1 = .O then ∅ else {[false]},
          if (F 0).2 = .O then ∅ else {[false]}) := rfl
    rw [e]
    unfold Good
    split_ifs <;> simp
  | succ j ih =>
    have e : partialWeights ℓ F (j + 1) =
        (fun (x : Set (List Bool) × Set (List Bool) × Set (List Bool)) => match x with
          | (bb, ab, ba) =>
            (addBit true (if sameClass (F j).1 (F j).2 then ab ∪ ba else bb),
              addBit false (if sameClass (F (j + 1)).1 (F j).1 then ab else ba ∪ bb),
              addBit false (if sameClass (F (j + 1)).2 (F j).2 then ba else ab ∪ bb)))
          (partialWeights ℓ F j) := rfl
    rw [e]
    generalize partialWeights ℓ F j = t at ih ⊢
    obtain ⟨bb, ab, ba⟩ := t
    obtain ⟨-, -, h⟩ := ih
    dsimp only
    apply step_ok bb ab ba _ _ _ h
    · split_ifs <;> simp
    · split_ifs <;> simp

end P210504147

open OMA.S_arxiv_2105_04147 P210504147 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2105_04147.main := by
  intro ℓ F _ i _
  have h := all_good ℓ F i
  generalize partialWeights ℓ F i = t at h ⊢
  obtain ⟨bb, ab, ba⟩ := t
  exact h
