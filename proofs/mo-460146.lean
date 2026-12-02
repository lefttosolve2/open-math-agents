import OMAStatements.S_mo_460146
import Mathlib
open CategoryTheory Opposite OMA.S_mo_460146
theorem OMA.solution : type_of% @OMA.S_mo_460146.main := by
  intro C inst L R adj e he
  let val := fun (A : P C) (X : C) (f : A ⟶ yoneda.obj X) => ((L.map f).unop.app X) (e X)
  have compv (A B : P C) (X : C) (f : A ⟶ B) (g : B ⟶ yoneda.obj X) :
      val A X (f ≫ g) = ((L.map f).unop.app X) (val B X g) := by simp [val]
  let a (A : P C) : (conjugate.obj A).unop ⟶ (L.obj A).unop := {
    app := fun X => ↾(val A X)
    naturality := by
      intro X Y g
      ext f
      change val A Y (f ≫ yoneda.map g) = ((L.obj A).unop.map g) (val A X f)
      calc
        _ = _ := compv A (yoneda.obj X) Y f (yoneda.map g)
        _ = ((L.map f).unop.app Y) (((L.obj (yoneda.obj X)).unop.map g) (e X)) := congrArg _ (he g).symm
        _ = _ := ConcreteCategory.congr_hom ((L.map f).unop.naturality g) (e X) }
  let t : L ⟶ conjugate := {
    app := fun A => (a A).op
    naturality := by
      intro A B f
      apply Quiver.Hom.unop_inj
      ext X g
      exact (compv A B X f g).symm }
  let m : 𝟭 (P C) ⟶ conjugate ⋙ R := adj.unit ≫ Functor.whiskerRight t R
  refine ⟨(t,m), ?_, ?_⟩
  · constructor
    · intro X
      change ((L.map (𝟙 (yoneda.obj X))).unop.app X) (e X) = _
      simp
    · intro A
      rfl
  · rintro ⟨s,n⟩ ⟨hs0,hn⟩
    suffices hst : s = t by
      subst s
      aesop
    ext A
    apply Quiver.Hom.unop_inj
    ext X f
    have h := congrArg (fun k => (k.unop.app X) (𝟙 (yoneda.obj X))) (s.naturality f)
    change ((L.map f).unop.app X) (((s.app (yoneda.obj X)).unop.app X) (𝟙 _)) = _ at h
    rw [hs0] at h
    change _ = ((s.app A).unop.app X) (f ≫ 𝟙 (yoneda.obj X)) at h
    exact ((fun a ↦ a) ∘ fun a ↦ a) (id (Eq.symm h))
