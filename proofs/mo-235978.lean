import OMAStatements.S_mo_235978
import Mathlib

/-!
The dual function satisfies the polymatroid axioms via the bound f (A ∪ D) ≤ f A + 2 |D|
(induction on D, using submodularity and f {x} ≤ 2), together with the complement identities
for cardinalities and sums. The matching/spanning correspondences follow by complementation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_235978.main := by
  intro S _ _ P
  have L : ∀ A D : Finset S, P.f (A ∪ D) ≤ P.f A + 2 * (D.card : ℤ) := by
    intro A D
    induction D using Finset.induction_on with
    | empty => simp
    | insert x D hx ih =>
      have h1 := P.submod (A ∪ D) {x}
      have h2 := P.mono ∅ ((A ∪ D) ∩ {x}) (Finset.empty_subset _)
      have h3 := P.singleton x
      have e : A ∪ insert x D = (A ∪ D) ∪ {x} := by
        ext y
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [P.empty] at h2
      rw [e, Finset.card_insert_of_notMem hx]
      push_cast
      linarith
  have h5 : ∀ X : Finset S, OMA.S_mo_235978.IsMatching (OMA.S_mo_235978.dualFun P) X ↔
      OMA.S_mo_235978.IsSpanning (P.f) (Finset.univ \ X) := by
    intro X
    unfold OMA.S_mo_235978.IsMatching OMA.S_mo_235978.IsSpanning OMA.S_mo_235978.dualFun
    constructor <;> intro h <;> linarith
  have h6 : ∀ X : Finset S, OMA.S_mo_235978.IsSpanning (OMA.S_mo_235978.dualFun P) X ↔
      OMA.S_mo_235978.IsMatching (P.f) (Finset.univ \ X) := by
    intro X
    unfold OMA.S_mo_235978.IsMatching OMA.S_mo_235978.IsSpanning OMA.S_mo_235978.dualFun
    have e : P.f (Finset.univ \ Finset.univ) = 0 := by simp [P.empty]
    have hc : (((Finset.univ \ X).card : ℕ) : ℤ) + X.card = (Finset.univ : Finset S).card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.subset_univ X)
    constructor <;> intro h <;> linarith
  have h7 : ∀ (w : S → ℤ) (X : Finset S), OMA.S_mo_235978.weight w (Finset.univ \ X) =
      OMA.S_mo_235978.weight w Finset.univ - OMA.S_mo_235978.weight w X := by
    intro w X
    unfold OMA.S_mo_235978.weight
    have := Finset.sum_sdiff (f := w) (Finset.subset_univ X)
    linarith
  refine ⟨?_, ?_, ?_, ?_, h5, h6, h7, ?_, ?_⟩
  · simp [OMA.S_mo_235978.dualFun]
  · intro X Y h
    unfold OMA.S_mo_235978.dualFun
    have e : Finset.univ \ X = (Finset.univ \ Y) ∪ (Y \ X) := by
      ext z
      have hz : z ∈ X → z ∈ Y := fun hx => h hx
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and]
      tauto
    have hc : (((Y \ X).card : ℕ) : ℤ) + X.card = Y.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card h
    have := L (Finset.univ \ Y) (Y \ X)
    rw [e]
    linarith
  · intro X Y
    unfold OMA.S_mo_235978.dualFun
    have e1 : Finset.univ \ (X ∪ Y) = (Finset.univ \ X) ∩ (Finset.univ \ Y) := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Finset.mem_univ, true_and]
      tauto
    have e2 : Finset.univ \ (X ∩ Y) = (Finset.univ \ X) ∪ (Finset.univ \ Y) := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Finset.mem_univ, true_and]
      tauto
    have hc : (((X ∪ Y).card : ℕ) : ℤ) + (X ∩ Y).card = X.card + Y.card := by
      exact_mod_cast Finset.card_union_add_card_inter X Y
    have := P.submod (Finset.univ \ X) (Finset.univ \ Y)
    rw [e1, e2]
    linarith
  · intro x
    unfold OMA.S_mo_235978.dualFun
    have := P.mono (Finset.univ \ {x}) Finset.univ (Finset.subset_univ _)
    simp only [Finset.card_singleton, Nat.cast_one]
    linarith
  · intro w t
    constructor
    · rintro ⟨X, hX, hw⟩
      refine ⟨Finset.univ \ X, ?_, ?_⟩
      · rw [h6, Finset.sdiff_sdiff_eq_self (Finset.subset_univ X)]
        exact hX
      · rw [h7, hw]
    · rintro ⟨Y, hY, hw⟩
      refine ⟨Finset.univ \ Y, (h6 Y).mp hY, ?_⟩
      rw [h7, hw, sub_sub_cancel]
  · intro w t
    constructor
    · rintro ⟨X, hX, hw⟩
      refine ⟨Finset.univ \ X, ?_, ?_⟩
      · rw [h5, Finset.sdiff_sdiff_eq_self (Finset.subset_univ X)]
        exact hX
      · rw [h7, hw]
    · rintro ⟨Y, hY, hw⟩
      refine ⟨Finset.univ \ Y, (h5 Y).mp hY, ?_⟩
      rw [h7, hw, sub_sub_cancel]
