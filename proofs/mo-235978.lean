import OMAStatements.S_mo_235978
import Mathlib

open OMA.S_mo_235978

theorem OMA.le_two_card {S : Type*} [Fintype S] [DecidableEq S] (P : TwoPolymatroid S)
    (A : Finset S) : P.f A ≤ 2 * (A.card : ℤ) := by
  induction A using Finset.induction_on with
  | empty => simp [P.empty]
  | insert a A ha ih =>
    have h1 := P.submod {a} A
    have h2 := P.mono ∅ ({a} ∩ A) (Finset.empty_subset _)
    have h3 := P.singleton a
    rw [P.empty] at h2
    rw [Finset.card_insert_of_notMem ha]
    have : insert a A = {a} ∪ A := rfl
    rw [this]
    push_cast
    linarith

theorem OMA.card_compl' {S : Type*} [Fintype S] [DecidableEq S] (X : Finset S) :
    ((Finset.univ \ X).card : ℤ) = ((Finset.univ : Finset S).card : ℤ) - X.card := by
  have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ X)
  omega

theorem OMA.solution : type_of% @OMA.S_mo_235978.main := by
  intro S _ _ P
  have hL := OMA.le_two_card P
  have hU : dualFun P Finset.univ = 2 * ((Finset.univ : Finset S).card : ℤ) - P.f Finset.univ := by
    simp [dualFun, P.empty]
  have hM : ∀ X : Finset S, IsMatching (dualFun P) X ↔ IsSpanning (P.f) (Finset.univ \ X) := by
    intro X
    simp only [IsMatching, IsSpanning, dualFun]
    constructor <;> intro h <;> linarith
  have hSp : ∀ X : Finset S, IsSpanning (dualFun P) X ↔ IsMatching (P.f) (Finset.univ \ X) := by
    intro X
    simp only [IsMatching, IsSpanning]
    rw [hU, OMA.card_compl' X]
    simp only [dualFun]
    constructor <;> intro h <;> linarith
  have hW : ∀ (w : S → ℤ) (X : Finset S),
      weight w (Finset.univ \ X) = weight w Finset.univ - weight w X := by
    intro w X
    simp only [weight]
    have := Finset.sum_sdiff (f := w) (Finset.subset_univ X)
    linarith
  refine ⟨?_, ?_, ?_, ?_, hM, hSp, hW, ?_, ?_⟩
  · simp [dualFun]
  · intro X Y hXY
    simp only [dualFun]
    have e : Finset.univ \ X = (Finset.univ \ Y) ∪ (Y \ X) := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hz; by_cases hy : z ∈ Y <;> tauto
      · rintro (h | h)
        · exact fun hx => h (hXY hx)
        · exact h.2
    have h1 := P.submod (Finset.univ \ Y) (Y \ X)
    have h2 := P.mono ∅ ((Finset.univ \ Y) ∩ (Y \ X)) (Finset.empty_subset _)
    rw [P.empty] at h2
    rw [← e] at h1
    have h3 := hL (Y \ X)
    have h4 := Finset.card_sdiff_add_card_eq_card hXY
    have h5 : ((Y \ X).card : ℤ) + X.card = Y.card := by exact_mod_cast h4
    linarith
  · intro X Y
    simp only [dualFun]
    have h1 := P.submod (Finset.univ \ X) (Finset.univ \ Y)
    have e1 : Finset.univ \ (X ∪ Y) = (Finset.univ \ X) ∩ (Finset.univ \ Y) := by
      ext z; simp
    have e2 : Finset.univ \ (X ∩ Y) = (Finset.univ \ X) ∪ (Finset.univ \ Y) := by
      ext z; simp; tauto
    have hc := Finset.card_union_add_card_inter X Y
    have hc' : ((X ∪ Y).card : ℤ) + (X ∩ Y).card = X.card + Y.card := by exact_mod_cast hc
    rw [e1, e2]
    linarith
  · intro x
    simp only [dualFun]
    have := P.mono (Finset.univ \ {x}) Finset.univ (Finset.subset_univ _)
    simp only [Finset.card_singleton]
    push_cast
    linarith
  · intro w t
    constructor
    · rintro ⟨X, hX, hw⟩
      refine ⟨Finset.univ \ X, ?_, ?_⟩
      · rw [hSp]; simpa using hX
      · rw [hW, hw]
    · rintro ⟨Y, hY, hw⟩
      refine ⟨Finset.univ \ Y, (hSp Y).1 hY, ?_⟩
      rw [hW, hw]; ring
  · intro w t
    constructor
    · rintro ⟨X, hX, hw⟩
      refine ⟨Finset.univ \ X, ?_, ?_⟩
      · rw [hM]; simpa using hX
      · rw [hW, hw]
    · rintro ⟨Y, hY, hw⟩
      refine ⟨Finset.univ \ Y, (hM Y).1 hY, ?_⟩
      rw [hW, hw]; ring
