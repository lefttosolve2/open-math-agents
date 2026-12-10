import Mathlib

/-!
# Pseudo-codescent objects of discrete opfibrations in Cat

Source: https://mathoverflow.net/questions/500399

Given a cartesian natural transformation `γ : D' ⟶ D` between truncated simplicial diagrams
`D', D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat` whose components `γ.app i` are discrete
opfibrations, the induced functor between their pseudo-codescent objects in `Cat` is again a
discrete opfibration.
-/

namespace OMA.S_mo_500399

open CategoryTheory Simplicial

universe u

/-- A functor `p : E ⥤ B` is a discrete opfibration if every morphism `f : p.obj e ⟶ b` in `B`
admits a unique lift `(e', g)` starting at `e` with `p.obj e' = b` and `p.map g = f`. -/
def IsDiscreteOpfibration {E B : Type u} [Category.{u} E] [Category.{u} B] (p : E ⥤ B) : Prop :=
  ∀ (e : E) (b : B) (f : p.obj e ⟶ b),
    ∃ (e' : E) (g : e ⟶ e') (h : p.obj e' = b),
      p.map g ≫ eqToHom h = f ∧
      ∀ (e'' : E) (g' : e ⟶ e'') (h' : p.obj e'' = b),
        p.map g' ≫ eqToHom h' = f →
        ∃ he : e'' = e', g' ≫ eqToHom he = g

/-- Object `[0]` in `(SimplexCategory.Truncated 3)ᵒᵖ`. -/
abbrev obj0 : (SimplexCategory.Truncated 3)ᵒᵖ :=
  Opposite.op ⟨⦋0⦌, Nat.zero_le 3⟩

/-- Object `[1]` in `(SimplexCategory.Truncated 3)ᵒᵖ`. -/
abbrev obj1 : (SimplexCategory.Truncated 3)ᵒᵖ :=
  Opposite.op ⟨⦋1⦌, Nat.succ_le_succ (Nat.zero_le 2)⟩

/-- Object `[2]` in `(SimplexCategory.Truncated 3)ᵒᵖ`. -/
abbrev obj2 : (SimplexCategory.Truncated 3)ᵒᵖ :=
  Opposite.op ⟨⦋2⦌, Nat.le_succ 2⟩

/-- Face map `d₀ : D₁ ⥤ D₀` of a 3-truncated simplicial diagram in `Cat`. -/
def d0 (D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}) :
    D.obj obj1 ⥤ D.obj obj0 :=
  (D.map (SimplexCategory.Truncated.δ 3 (0 : Fin 2)
    (Nat.zero_le 3) (Nat.succ_le_succ (Nat.zero_le 2))).op).toFunctor

/-- Face map `d₁ : D₁ ⥤ D₀` of a 3-truncated simplicial diagram in `Cat`. -/
def d1 (D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}) :
    D.obj obj1 ⥤ D.obj obj0 :=
  (D.map (SimplexCategory.Truncated.δ 3 (1 : Fin 2)
    (Nat.zero_le 3) (Nat.succ_le_succ (Nat.zero_le 2))).op).toFunctor

/-- Degeneracy map `s₀ : D₀ ⥤ D₁` of a 3-truncated simplicial diagram in `Cat`. -/
def s0 (D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}) :
    D.obj obj0 ⥤ D.obj obj1 :=
  (D.map (SimplexCategory.Truncated.σ 3 (0 : Fin 1)
    (Nat.succ_le_succ (Nat.zero_le 2)) (Nat.zero_le 3)).op).toFunctor

/-- Face map `d₀ : D₂ ⥤ D₁` of a 3-truncated simplicial diagram in `Cat`. -/
def d20 (D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}) :
    D.obj obj2 ⥤ D.obj obj1 :=
  (D.map (SimplexCategory.Truncated.δ 3 (0 : Fin 3)
    (Nat.succ_le_succ (Nat.zero_le 2)) (Nat.le_succ 2)).op).toFunctor

/-- Face map `d₁ : D₂ ⥤ D₁` of a 3-truncated simplicial diagram in `Cat`. -/
def d21 (D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}) :
    D.obj obj2 ⥤ D.obj obj1 :=
  (D.map (SimplexCategory.Truncated.δ 3 (1 : Fin 3)
    (Nat.succ_le_succ (Nat.zero_le 2)) (Nat.le_succ 2)).op).toFunctor

/-- Face map `d₂ : D₂ ⥤ D₁` of a 3-truncated simplicial diagram in `Cat`. -/
def d22 (D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}) :
    D.obj obj2 ⥤ D.obj obj1 :=
  (D.map (SimplexCategory.Truncated.δ 3 (2 : Fin 3)
    (Nat.succ_le_succ (Nat.zero_le 2)) (Nat.le_succ 2)).op).toFunctor

/-- A pseudo-codescent cone from a 3-truncated simplicial diagram `D` in `Cat` to a category `Y`. -/
structure PsCodescentCone (D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}) (Y : Cat.{u, u}) where
  q : D.obj obj0 ⥤ Y
  θ : d1 D ⋙ q ≅ d0 D ⋙ q
  unit : ∀ (x : D.obj obj0)
      (h : (d1 D).obj ((s0 D).obj x) = (d0 D).obj ((s0 D).obj x)),
    θ.hom.app ((s0 D).obj x) = eqToHom (congrArg q.obj h)
  cocycle : ∀ (w : D.obj obj2)
      (h₁ : (d1 D).obj ((d21 D).obj w) = (d1 D).obj ((d22 D).obj w))
      (h₂ : (d0 D).obj ((d22 D).obj w) = (d1 D).obj ((d20 D).obj w))
      (h₃ : (d0 D).obj ((d20 D).obj w) = (d0 D).obj ((d21 D).obj w)),
    θ.hom.app ((d21 D).obj w) =
      eqToHom (congrArg q.obj h₁) ≫
      θ.hom.app ((d22 D).obj w) ≫
      eqToHom (congrArg q.obj h₂) ≫
      θ.hom.app ((d20 D).obj w) ≫
      eqToHom (congrArg q.obj h₃)

/-- A morphism (2-cell) between pseudo-codescent cones from `D` to `Y`. -/
structure PsCodescentConeHom {D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}} {Y : Cat.{u, u}}
    (c₁ c₂ : PsCodescentCone D Y) where
  val : c₁.q ⟶ c₂.q
  compat : ∀ y : D.obj obj1,
    c₁.θ.hom.app y ≫ val.app ((d0 D).obj y) = val.app ((d1 D).obj y) ≫ c₂.θ.hom.app y

/-- Postcomposition (right whiskering) of a pseudo-codescent cone by a functor `H : C ⥤ Y`. -/
def whiskerCone {D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}} {C Y : Cat.{u, u}}
    (c : PsCodescentCone D C) (H : C ⥤ Y) : PsCodescentCone D Y where
  q := c.q ⋙ H
  θ := Functor.isoWhiskerRight c.θ H
  unit x h :=
    (congrArg H.map (c.unit x h)).trans (eqToHom_map H (congrArg c.q.obj h))
  cocycle w h₁ h₂ h₃ :=
    (congrArg H.map (c.cocycle w h₁ h₂ h₃)).trans
      ((H.map_comp _ _).trans
        (congrArg₂ CategoryStruct.comp
          (eqToHom_map H (congrArg c.q.obj h₁))
          ((H.map_comp _ _).trans
            (congrArg₂ CategoryStruct.comp rfl
              ((H.map_comp _ _).trans
                (congrArg₂ CategoryStruct.comp
                  (eqToHom_map H (congrArg c.q.obj h₂))
                  ((H.map_comp _ _).trans
                    (congrArg₂ CategoryStruct.comp rfl
                      (eqToHom_map H (congrArg c.q.obj h₃))))))))))

/-- `(C, c)` is a pseudo-codescent object of `D` in the 2-category `Cat`. -/
def IsPseudoCodescent (D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u})
    (C : Cat.{u, u}) (c : PsCodescentCone D C) : Prop :=
  (∀ (Y : Cat.{u, u}) (d : PsCodescentCone D Y),
    ∃! H : C ⥤ Y, whiskerCone c H = d) ∧
  (∀ (Y : Cat.{u, u}) (H₁ H₂ : C ⥤ Y)
      (η : PsCodescentConeHom (whiskerCone c H₁) (whiskerCone c H₂)),
    ∃! α : H₁ ⟶ H₂, Functor.whiskerLeft c.q α = η.val)

/-- A natural transformation `γ : D' ⟶ D` in `Cat` is cartesian if every naturality square is a
pullback square in `Cat`. -/
def IsCartesianNatTrans {D' D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}}
    (γ : D' ⟶ D) : Prop :=
  ∀ ⦃i j : (SimplexCategory.Truncated 3)ᵒᵖ⦄ (f : i ⟶ j),
    IsPullback (D'.map f) (γ.app i) (γ.app j) (D.map f)

/-- Characterization of the functor `u : C' ⥤ C` induced by `γ : D' ⟶ D` between pseudo-codescent
objects `(C', c')` of `D'` and `(C, c)` of `D`. -/
def IsInducedFun {D' D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}} (γ : D' ⟶ D)
    {C' C : Cat.{u, u}} (c' : PsCodescentCone D' C') (c : PsCodescentCone D C)
    (u : C' ⥤ C) : Prop :=
  c'.q ⋙ u = (γ.app obj0).toFunctor ⋙ c.q ∧
  ∀ (z : D'.obj obj1)
      (h₁ : (γ.app obj0).toFunctor.obj ((d1 D').obj z) =
            (d1 D).obj ((γ.app obj1).toFunctor.obj z))
      (h₀ : (d0 D).obj ((γ.app obj1).toFunctor.obj z) =
            (γ.app obj0).toFunctor.obj ((d0 D').obj z))
      (hq : c'.q ⋙ u = (γ.app obj0).toFunctor ⋙ c.q),
    u.map (c'.θ.hom.app z) =
      eqToHom (Functor.congr_obj hq ((d1 D').obj z)) ≫
      eqToHom (congrArg c.q.obj h₁) ≫
      c.θ.hom.app ((γ.app obj1).toFunctor.obj z) ≫
      eqToHom (congrArg c.q.obj h₀) ≫
      eqToHom (Functor.congr_obj hq ((d0 D').obj z)).symm

/-- The induced functor between pseudo-codescent objects of a cartesian natural transformation of
discrete opfibrations in `Cat` is a discrete opfibration. -/
theorem main :
    ∀ (D' D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}) (γ : D' ⟶ D),
      IsCartesianNatTrans γ →
      (∀ i : (SimplexCategory.Truncated 3)ᵒᵖ, IsDiscreteOpfibration (γ.app i).toFunctor) →
      ∀ (C' C : Cat.{u, u}) (c' : PsCodescentCone D' C') (c : PsCodescentCone D C),
        IsPseudoCodescent D' C' c' →
        IsPseudoCodescent D C c →
        ∀ u : C' ⥤ C, IsInducedFun γ c' c u → IsDiscreteOpfibration u := by
  sorry

end OMA.S_mo_500399
