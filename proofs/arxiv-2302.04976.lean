import OMAStatements.S_arxiv_2302_04976
import Mathlib

/-!
Define the strict partial order Q i j := R i j ∨ (P i j ∧ ¬ P j i), extend its reflexive closure to a
linear order s (`extend_partialOrder`), and send i to the number of elements strictly below it in s.
This rank map is injective, hence a permutation, and has both required properties.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_04976.main := by
  classical
  intro n R P hR hP hRa hPt hRP
  obtain ⟨hR1, hR2⟩ := hR
  obtain ⟨hP1, hP2⟩ := hP
  let Q : Fin n → Fin n → Prop := fun i j => R i j ∨ (P i j ∧ ¬ P j i)
  have hQi : ∀ i, ¬ Q i i := by
    rintro i (h | ⟨h, _⟩)
    · exact hR1 i h
    · exact hP1 i h
  have hQt : ∀ i j k, Q i j → Q j k → Q i k := by
    intro i j k h1 h2
    rcases h1 with h1 | ⟨h1, n1⟩ <;> rcases h2 with h2 | ⟨h2, n2⟩
    · have hik : i ≠ k := by
        rintro rfl
        exact hRa h1 h2
      exact Or.inl (hR2 hik h1 h2)
    · have hij := hRP h1
      have hik : i ≠ k := by
        rintro rfl
        exact n2 hij
      refine Or.inr ⟨hP2 hik hij h2, fun hki => ?_⟩
      have hkj : k ≠ j := by
        rintro rfl
        exact hP1 k h2
      exact n2 (hP2 hkj hki hij)
    · have hjk := hRP h2
      have hik : i ≠ k := by
        rintro rfl
        exact n1 hjk
      refine Or.inr ⟨hP2 hik h1 hjk, fun hki => ?_⟩
      have hji : j ≠ i := by
        rintro rfl
        exact hP1 j h1
      exact n1 (hP2 hji hjk hki)
    · have hik : i ≠ k := by
        rintro rfl
        exact n1 h2
      refine Or.inr ⟨hP2 hik h1 h2, fun hki => ?_⟩
      have hkj : k ≠ j := by
        rintro rfl
        exact hP1 k h2
      exact n2 (hP2 hkj hki h1)
  let r : Fin n → Fin n → Prop := fun i j => i = j ∨ Q i j
  have inst : IsPartialOrder (Fin n) r :=
    { refl := fun a => Or.inl rfl
      trans := by
        rintro a b c (rfl | h1) (rfl | h2)
        · exact Or.inl rfl
        · exact Or.inr h2
        · exact Or.inr h1
        · exact Or.inr (hQt a b c h1 h2)
      antisymm := by
        rintro a b (rfl | h1) (h2 | h2)
        · rfl
        · rfl
        · exact h2.symm
        · exact absurd (hQt a b a h1 h2) (hQi a) }
  obtain ⟨s, hs, hrs⟩ := @extend_partialOrder _ r inst
  have sT : ∀ a b c, s a b → s b c → s a c := fun a b c => IsTrans.trans (r := s) a b c
  have sA : ∀ a b, s a b → s b a → a = b := fun a b => Std.Antisymm.antisymm (r := s) a b
  have sL : ∀ a b, s a b ∨ s b a := fun a b => Std.Total.total (r := s) a b
  have hQs : ∀ i j, Q i j → s i j := fun i j h => hrs i j (Or.inr h)
  let F : Fin n → Finset (Fin n) := fun i => Finset.univ.filter (fun j => s j i ∧ j ≠ i)
  have hFlt : ∀ i, (F i).card < n := by
    intro i
    have : F i ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
      exact ⟨i, Finset.mem_univ _, by simp [F]⟩
    simpa using Finset.card_lt_card this
  have key : ∀ i j, s i j → i ≠ j → (F i).card < (F j).card := by
    intro i j hij hne
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨i, by simp [F, hij, hne], by simp [F]⟩
    · intro k hk
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      refine ⟨sT k i j hk.1 hij, ?_⟩
      rintro rfl
      exact hne (sA i k hij hk.1)
  let w₀ : Fin n → Fin n := fun i => ⟨(F i).card, hFlt i⟩
  have hinj : Function.Injective w₀ := by
    intro i j h
    by_contra hne
    have h' : (F i).card = (F j).card := congrArg Fin.val h
    rcases sL i j with hij | hji
    · exact absurd h' (key i j hij hne).ne
    · exact absurd h' (key j i hji (Ne.symm hne)).ne'
  let w : Equiv.Perm (Fin n) := Equiv.ofBijective w₀ (Finite.injective_iff_bijective.mp hinj)
  have hw : ∀ i j, w i < w j ↔ (F i).card < (F j).card := by
    intro i j
    rfl
  refine ⟨w, fun i j h => ?_, fun i j h => ?_⟩
  · rw [hw]
    exact key i j (hQs i j (Or.inl h)) (fun e => hR1 i (e ▸ h))
  · rw [hw] at h
    have hne : i ≠ j := by
      rintro rfl
      exact lt_irrefl _ h
    rcases hPt hne with h1 | h1
    · exact h1
    · by_contra h2
      have := key j i (hQs j i (Or.inr ⟨h1, h2⟩)) (Ne.symm hne)
      omega
