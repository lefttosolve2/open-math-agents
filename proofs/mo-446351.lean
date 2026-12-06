import OMAStatements.S_mo_446351

open CategoryTheory CategoryTheory.CartesianMonoidalCategory Topology
open scoped MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_446351.main := by
  intro S
  letI := Over.cartesianMonoidalCategory S
  intro G X _ _
  let α := ModObj.smul (M := G) (X := X)
  let β := snd G X
  let r (u v : X.left) : Prop :=
    ∃ z : (G ⊗ X).left, α.left z = u ∧ β.left z = v
  have hfree {Y : Over S} (f : X ⟶ Y) (hf : α ≫ f = β ≫ f) :
      ∀ u v, r u v → f.left u = f.left v := by
    rintro u v ⟨z,rfl,rfl⟩
    exact congrArg (fun k : G ⊗ X ⟶ Y => k.left z) hf
  have hBase : ∀ u v, r u v → X.hom u = X.hom v := by
    rintro u v ⟨z,rfl,rfl⟩
    exact (congrArg (fun k : (G ⊗ X).left ⟶ S => k z) α.w).trans
      (congrArg (fun k : (G ⊗ X).left ⟶ S => k z) β.w).symm
  let B : TopCat := TopCat.of (Quot r)
  let toS : B ⟶ S := TopCat.ofHom ⟨Quot.lift X.hom hBase,
    continuous_quot_lift hBase X.hom.hom.continuous⟩
  let Q := Over.mk toS
  let mk : X.left ⟶ Q.left := TopCat.ofHom ⟨Quot.mk r,continuous_quot_mk⟩
  let q : X ⟶ Q := Over.homMk mk (by
    apply TopCat.hom_ext
    rfl)
  refine ⟨Q,q,isQuotientMap_quot_mk,?_,?_⟩
  · apply Over.OverMorphism.ext
    apply TopCat.ext
    intro z
    exact Quot.sound ⟨z,rfl,rfl⟩
  · intro Y f hf
    have h := hfree f hf
    let d₀ : Q.left ⟶ Y.left := TopCat.ofHom
      ⟨Quot.lift f.left h,continuous_quot_lift h f.left.hom.continuous⟩
    let d : Q ⟶ Y := Over.homMk d₀ (by
      apply TopCat.ext
      intro x
      induction x using Quot.ind with
      | _ y => exact congrArg (fun k : X.left ⟶ S => k y) f.w)
    refine ⟨d,?_,?_⟩
    · apply Over.OverMorphism.ext
      apply TopCat.hom_ext
      rfl
    · intro d' hd'
      apply Over.OverMorphism.ext
      apply TopCat.ext
      intro x
      induction x using Quot.ind with
      | _ y => exact congrArg (fun k : X ⟶ Y => k.left y) hd'
