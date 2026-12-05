import OMAStatements.S_arxiv_2105_04147
import Mathlib

open OMA.S_arxiv_2105_04147

theorem OMA.aux_rec {T : Type} (base : T) (step : ℕ → T → T) (P : T → Prop) (h0 : P base)
    (hs : ∀ j x, P x → P (step j x)) : ∀ i : ℕ, P (@Nat.rec (fun _ => T) base step i) := by
  intro i
  induction i with
  | zero => exact h0
  | succ j ih => exact hs j _ ih

theorem OMA.aux_key (ℓ : ℕ) (F : ℕ → Letter × Letter) (i : ℕ) :
    (fun x : Set (List Bool) × Set (List Bool) × Set (List Bool) =>
      Disjoint x.2.1 x.1 ∧ Disjoint x.2.2 x.1 ∧ (x.2.1 ⊆ x.2.2 ∨ x.2.2 ⊆ x.2.1))
      (partialWeights ℓ F i) := by
  unfold partialWeights
  refine OMA.aux_rec _ _ (fun x : Set (List Bool) × Set (List Bool) × Set (List Bool) =>
      Disjoint x.2.1 x.1 ∧ Disjoint x.2.2 x.1 ∧ (x.2.1 ⊆ x.2.2 ∨ x.2.2 ⊆ x.2.1)) ?_ ?_ i
  · dsimp only
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> simp
  · rintro j ⟨bb, ab, ba⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    have hd : ∀ X Y : Set (List Bool), Disjoint (addBit false X) (addBit true Y) := by
      intro X Y
      rw [Set.disjoint_left]
      rintro _ ⟨u, _, rfl⟩ ⟨v, _, h⟩
      simp at h
    have hm : ∀ X Y : Set (List Bool), X ⊆ Y → addBit false X ⊆ addBit false Y :=
      fun X Y h => Set.image_mono h
    refine ⟨hd _ _, hd _ _, ?_⟩
    by_cases c1 : sameClass (F (j + 1)).1 (F j).1 <;>
      by_cases c2 : sameClass (F (j + 1)).2 (F j).2 <;>
      simp only [c1, c2, if_true, if_false]
    · exact h3.imp (hm _ _) (hm _ _)
    · exact Or.inl (hm _ _ Set.subset_union_left)
    · exact Or.inr (hm _ _ Set.subset_union_left)
    · exact h3.symm.imp (fun h => hm _ _ (Set.union_subset_union_left _ h))
        (fun h => hm _ _ (Set.union_subset_union_left _ h))

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_04147.main := by
  intro ℓ F _ i _
  have h := OMA.aux_key ℓ F i
  revert h
  generalize partialWeights ℓ F i = x
  obtain ⟨bb, ab, ba⟩ := x
  exact fun h => h
