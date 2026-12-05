import OMAStatements.S_arxiv_2105_04147

-- Proof of pending statement arxiv-2105.04147 (pull request 140678), faithful to
-- Caruso, David, and Mezard, Lemma 2.2.2.
-- Direct induction on i:
--   Base i = 0: bb subset {[true]} and ab, ba subset {[false]} give disjointness,
--     and (F 0).1 = .O or (F 0).2 = .O forces one of ab, ba to be empty, hence nested.
--   Step j -> j + 1: bb' is prefixed by true while ab', ba' are prefixed by false,
--     so ab' and ba' are disjoint from bb'; all four sameClass branches preserve nesting.

namespace Arxiv210504147Proof

open OMA.S_arxiv_2105_04147

lemma addBit_disjoint_false_true (s t : Set (List Bool)) :
    Disjoint (addBit false s) (addBit true t) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩
  cases h

lemma addBit_mono {b : Bool} {s t : Set (List Bool)} (h : s ⊆ t) :
    addBit b s ⊆ addBit b t :=
  Set.image_mono h

theorem main_proof : ∀ (ℓ : ℕ) (F : ℕ → Letter × Letter), IsFragment ℓ F →
    ∀ (i : ℕ), i < ℓ →
    let (bb, ab, ba) := partialWeights ℓ F i
    Disjoint ab bb ∧ Disjoint ba bb ∧ (ab ⊆ ba ∨ ba ⊆ ab) := by
  intro ℓ F hF i hi
  induction i with
  | zero =>
    have hO : (F 0).1 = .O ∨ (F 0).2 = .O := hF.2.1
    dsimp only [partialWeights]
    refine ⟨?_, ?_, ?_⟩
    · split_ifs <;> simp
    · split_ifs <;> simp
    · split_ifs with h1 h2 h2
      · left; exact Set.Subset.rfl
      · left; exact Set.empty_subset _
      · right; exact Set.empty_subset _
      · rcases hO with hO | hO
        · exact absurd hO h1
        · exact absurd hO h2
  | succ j ih =>
    have hj : j < ℓ := by omega
    have hih := ih hj
    rcases hprev : partialWeights ℓ F j with ⟨bb, ab, ba⟩
    rw [hprev] at hih
    rcases hih with ⟨_, _, hnest⟩
    have hsucc : partialWeights ℓ F (j + 1) =
        (letI := Classical.propDecidable
         (addBit true (if sameClass (F j).1 (F j).2 then ab ∪ ba else bb),
          addBit false (if sameClass (F (j + 1)).1 (F j).1 then ab else ba ∪ bb),
          addBit false (if sameClass (F (j + 1)).2 (F j).2 then ba else ab ∪ bb))) := by
      unfold partialWeights at hprev ⊢
      dsimp only at hprev ⊢
      rw [hprev]
    rw [hsucc]
    dsimp only
    refine ⟨addBit_disjoint_false_true _ _, addBit_disjoint_false_true _ _, ?_⟩
    split_ifs
    · rcases hnest with h | h
      · exact Or.inl (addBit_mono h)
      · exact Or.inr (addBit_mono h)
    · exact Or.inl (addBit_mono Set.subset_union_left)
    · exact Or.inr (addBit_mono Set.subset_union_left)
    · rcases hnest with h | h
      · exact Or.inr (addBit_mono (Set.union_subset_union_left bb h))
      · exact Or.inl (addBit_mono (Set.union_subset_union_left bb h))

end Arxiv210504147Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_04147.main :=
  Arxiv210504147Proof.main_proof
