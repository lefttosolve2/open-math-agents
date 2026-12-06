import OMAStatements.S_mo_442083
import Mathlib
open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_442083.main := by
  intro C D _ _ _ _ _ _ _ _ _ _ _ _ _ _ F G _ _ _ _ α Z i p hd hv
  classical
  let T := fun A => Triangle.mk (α.app A) (i A) (p A)
  have ex {A B : C} (f : A ⟶ B) : ∃ c : Z A ⟶ Z B,
      i A ≫ c = G.map f ≫ i B ∧ p A ≫ (shiftFunctor D (1 : ℤ)).map (F.map f) = c ≫ p B := by
    exact complete_distinguished_triangle_morphism (T A) (T B) (hd A) (hd B) (F.map f) (G.map f) (α.naturality f).symm
  let m {A B : C} (f : A ⟶ B) := (ex f).choose
  have hm {A B : C} (f : A ⟶ B) := (ex f).choose_spec
  have cancel {A B : C} (x y : Z A ⟶ Z B) (h : x ≫ p B = y ≫ p B) : x = y := by
    have hz : (x - y) ≫ p B = 0 := by rw [Preadditive.sub_comp, h, sub_self]
    obtain ⟨a, ha⟩ := Triangle.coyoneda_exact₃ (T B) (hd B) (x - y) hz
    have h0 : a = 0 := (hv A B).allEq _ _
    rw [h0, zero_comp] at ha
    exact sub_eq_zero.mp ha
  refine ⟨@m, ?_, ?_, ?_⟩
  · intro A
    apply cancel
    simpa [m] using (hm (𝟙 A)).2.symm
  · intro A B E f g
    apply cancel
    change m (f ≫ g) ≫ p E = (m f ≫ m g) ≫ p E
    rw [Category.assoc, ← (hm g).2, ← Category.assoc, ← (hm f).2, ← (hm (f ≫ g)).2]
    simp
  · intro A B f
    exact ⟨(hm f).1.symm, (hm f).2.symm⟩
