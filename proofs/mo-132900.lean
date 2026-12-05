import OMAStatements.S_mo_132900
import Mathlib

/-!
If a functor `T` sends `f` to an isomorphism and is bijective on maps out of `A` into the source
and target of `f`, then composing with `f` is bijective on maps out of `A`. Applied to the unit
and the counit of the adjunction, the detection hypotheses make them isomorphisms, so the
adjunction is an adjoint equivalence.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_132900.main := by
  intro C D _ _ I J P Q hp hq U V _ _ r s hr hs F G a hu hc
  have factC : ∀ (i : I) {X Y : C} (f : X ⟶ Y), IsIso ((r i).map f) →
      Function.Bijective (fun g : P i ⟶ X => g ≫ f) := by
    intro i X Y f hf
    have hψ : Function.Bijective
        (fun k : (r i).obj (P i) ⟶ (r i).obj X => k ≫ (r i).map f) := by
      constructor
      · intro k₁ k₂ h
        exact (cancel_mono ((r i).map f)).mp h
      · intro m
        exact ⟨m ≫ inv ((r i).map f), by simp⟩
    have heq : (fun g : P i ⟶ Y => (r i).map g) ∘ (fun g : P i ⟶ X => g ≫ f) =
        (fun k : (r i).obj (P i) ⟶ (r i).obj X => k ≫ (r i).map f) ∘
          (fun g : P i ⟶ X => (r i).map g) := by
      funext g
      exact (r i).map_comp g f
    exact ((hr i Y).of_comp_iff' _).mp (by rw [heq]; exact hψ.comp (hr i X))
  have factD : ∀ (j : J) {X Y : D} (f : X ⟶ Y), IsIso ((s j).map f) →
      Function.Bijective (fun g : Q j ⟶ X => g ≫ f) := by
    intro j X Y f hf
    have hψ : Function.Bijective
        (fun k : (s j).obj (Q j) ⟶ (s j).obj X => k ≫ (s j).map f) := by
      constructor
      · intro k₁ k₂ h
        exact (cancel_mono ((s j).map f)).mp h
      · intro m
        exact ⟨m ≫ inv ((s j).map f), by simp⟩
    have heq : (fun g : Q j ⟶ Y => (s j).map g) ∘ (fun g : Q j ⟶ X => g ≫ f) =
        (fun k : (s j).obj (Q j) ⟶ (s j).obj X => k ≫ (s j).map f) ∘
          (fun g : Q j ⟶ X => (s j).map g) := by
      funext g
      exact (s j).map_comp g f
    exact ((hs j Y).of_comp_iff' _).mp (by rw [heq]; exact hψ.comp (hs j X))
  have hunit : ∀ X, IsIso (a.unit.app X) :=
    fun X => hp (a.unit.app X) (fun i => factC i _ (hu i X))
  have hcounit : ∀ Y, IsIso (a.counit.app Y) :=
    fun Y => hq (a.counit.app Y) (fun j => factD j _ (hc j Y))
  exact a.toEquivalence.isEquivalence_functor
