import OMAStatements.S_mo_332236
import Mathlib

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace W332236

def mapH {X Y : Scheme.{u}} (φ : X ⟶ Y) :
    Multiplicative Γ(Y, ⊤) →* Multiplicative Γ(X, ⊤) where
  toFun x := Multiplicative.ofAdd (φ.appTop (Multiplicative.toAdd x))
  map_one' := map_zero φ.appTop.hom
  map_mul' _ _ := map_add φ.appTop.hom _ _

lemma mapH_apply {X Y : Scheme.{u}} (φ : X ⟶ Y) (x) :
  mapH φ x = Multiplicative.ofAdd (φ.appTop (Multiplicative.toAdd x)) := rfl

lemma mapH_id (X : Scheme.{u}) : mapH (𝟙 X) = MonoidHom.id _ := by
  refine MonoidHom.ext fun x => ?_
  rw [mapH_apply, Scheme.Hom.id_appTop]
  rfl

lemma mapH_comp {X Y Z : Scheme.{u}} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    mapH (φ ≫ ψ) = (mapH φ).comp (mapH ψ) := by
  refine MonoidHom.ext fun x => ?_
  rw [MonoidHom.comp_apply, mapH_apply, mapH_apply, mapH_apply, Scheme.Hom.comp_appTop]
  rfl

noncomputable def Hf (S : Scheme.{u}) : (Over S)ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (Multiplicative Γ(T.unop.left, ⊤))
  map f := GrpCat.ofHom (mapH f.unop.left)
  map_id X := by
    apply GrpCat.hom_ext
    exact mapH_id _
  map_comp f g := by
    apply GrpCat.hom_ext
    exact mapH_comp _ _


def Ksub (X : Scheme.{u}) : Subgroup (Multiplicative Γ(X, ⊤)) where
  carrier := {x | ∃ n : ℤ, (n : Γ(X, ⊤)) = Multiplicative.toAdd x}
  one_mem' := ⟨0, Int.cast_zero⟩
  mul_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨n + m, by rw [Int.cast_add, hn, hm]; rfl⟩
  inv_mem' := by
    rintro a ⟨n, hn⟩
    exact ⟨-n, by rw [Int.cast_neg, hn]; rfl⟩

def Kmap {X Y : Scheme.{u}} (φ : X ⟶ Y) : Ksub Y →* Ksub X :=
  MonoidHom.codRestrict ((mapH φ).comp (Ksub Y).subtype) (Ksub X) (by
    rintro ⟨x, n, hn⟩
    refine ⟨n, ?_⟩
    show _ = φ.appTop (Multiplicative.toAdd x)
    rw [← hn, map_intCast])

noncomputable def Kf (S : Scheme.{u}) : (Over S)ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (Ksub T.unop.left)
  map f := GrpCat.ofHom (Kmap f.unop.left)
  map_id X := by
    apply GrpCat.hom_ext
    refine MonoidHom.ext fun x => Subtype.ext ?_
    exact congrArg (fun φ : _ →* _ => φ x.1) (mapH_id _)
  map_comp f g := by
    apply GrpCat.hom_ext
    refine MonoidHom.ext fun x => Subtype.ext ?_
    exact congrArg (fun φ : _ →* _ => φ x.1) (mapH_comp g.unop.left f.unop.left)

noncomputable def iK (S : Scheme.{u}) : Kf S ⟶ Hf S where
  app _ := GrpCat.ofHom (Ksub _).subtype
  naturality _ _ _ := rfl

noncomputable def Gobj (S : Scheme.{u}) : Over S := Over.mk (𝔸(PUnit.{u+1}; S) ↘ S)

noncomputable def homEq (S : Scheme.{u}) (T : Over S) : (T ⟶ Gobj S) ≃ Γ(T.left, ⊤) where
  toFun f := f.left.appTop (AffineSpace.coord S PUnit.unit)
  invFun a := Over.homMk (AffineSpace.homOfVector T.hom (fun _ => a)) (by simp [Gobj])
  left_inv f := by
    ext1
    apply AffineSpace.hom_ext
    · simpa [Gobj] using (Over.w f).symm
    · intro i
      cases i
      exact AffineSpace.homOfVector_appTop_coord _ _ _
  right_inv a := by
    exact AffineSpace.homOfVector_appTop_coord _ _ _

noncomputable def isoG (S : Scheme.{u}) : yoneda.obj (Gobj S) ≅ (Hf S ⋙ forget GrpCat.{u}) :=
  NatIso.ofComponents (fun T => Equiv.toIso ((homEq S T.unop).trans Multiplicative.ofAdd)) (by
    intro X Y f
    ext g
    show Multiplicative.ofAdd ((f.unop ≫ g).left.appTop (AffineSpace.coord S PUnit.unit)) =
      Multiplicative.ofAdd (f.unop.left.appTop (g.left.appTop (AffineSpace.coord S PUnit.unit)))
    rw [Over.comp_left, Scheme.Hom.comp_appTop]
    rfl)

end W332236

namespace W332236

lemma aux (hall : ∀ (S : Scheme.{u}) (G : Over S) (H K : (Over S)ᵒᵖ ⥤ GrpCat.{u}),
        Nonempty (yoneda.obj G ≅ (H ⋙ forget GrpCat.{u})) →
        ∀ (i : K ⟶ H), (∀ T : (Over S)ᵒᵖ, Mono (i.app T)) →
          ∃ R : Over S, Nonempty (yoneda.obj R ≅ (K ⋙ forget GrpCat.{u}))) : False := by
  let S0 : Scheme.{u} := Spec (CommRingCat.of (ULift.{u} ℤ))
  obtain ⟨R, ⟨e⟩⟩ := hall S0 (Gobj S0) (Hf S0) (Kf S0) ⟨isoG S0⟩ (iK S0) (fun T => by
    rw [GrpCat.mono_iff_injective]
    exact Subtype.val_injective)
  let T0 : Over S0 := Over.mk (𝟙 S0)
  let P : Over S0 := Over.mk (coprod.desc (𝟙 S0) (𝟙 S0))
  let inl : T0 ⟶ P := Over.homMk coprod.inl (by simp only [T0, P, Over.mk_hom, coprod.inl_desc])
  let inr : T0 ⟶ P := Over.homMk coprod.inr (by simp only [T0, P, Over.mk_hom, coprod.inr_desc])
  let x0 : (Kf S0 ⋙ forget GrpCat).obj (Opposite.op T0) :=
    ⟨Multiplicative.ofAdd 0, ⟨0, Int.cast_zero⟩⟩
  let x1 : (Kf S0 ⋙ forget GrpCat).obj (Opposite.op T0) :=
    ⟨Multiplicative.ofAdd 1, ⟨1, Int.cast_one⟩⟩
  let f : T0 ⟶ R := e.inv.app (Opposite.op T0) x0
  let g : T0 ⟶ R := e.inv.app (Opposite.op T0) x1
  let h : P ⟶ R := Over.homMk (coprod.desc f.left g.left) (by
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, Over.w f]; exact (coprod.inl_desc _ _).symm
    · rw [coprod.inr_desc_assoc, Over.w g]; exact (coprod.inr_desc _ _).symm)
  have hf : inl ≫ h = f := by ext1; exact coprod.inl_desc _ _
  have hg : inr ≫ h = g := by ext1; exact coprod.inr_desc _ _
  have e1 := NatTrans.naturality_apply e.hom inl.op h
  have e2 := NatTrans.naturality_apply e.hom inr.op h
  have k1 : e.hom.app (Opposite.op T0) f = x0 := Iso.inv_hom_id_app_apply e _ x0
  have k2 : e.hom.app (Opposite.op T0) g = x1 := Iso.inv_hom_id_app_apply e _ x1
  replace e1 := k1.symm.trans ((congrArg (e.hom.app (Opposite.op T0)) hf.symm).trans e1)
  replace e2 := k2.symm.trans ((congrArg (e.hom.app (Opposite.op T0)) hg.symm).trans e2)
  obtain ⟨n, hn⟩ := (e.hom.app (Opposite.op P) h).2
  have h0 := congrArg (fun z => Multiplicative.toAdd z.1) e1
  have h1 := congrArg (fun z => Multiplicative.toAdd z.1) e2
  change (0 : Γ(S0, ⊤)) = inl.left.appTop (Multiplicative.toAdd (e.hom.app (Opposite.op P) h).1) at h0
  change (1 : Γ(S0, ⊤)) = inr.left.appTop (Multiplicative.toAdd (e.hom.app (Opposite.op P) h).1) at h1
  rw [← hn, map_intCast] at h0 h1
  have h01 : (0 : Γ(S0, ⊤)) = 1 := h0.trans h1.symm
  have := congrArg (Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℤ))).hom.hom h01
  rw [map_zero, map_one] at this
  exact zero_ne_one this

end W332236

open AlgebraicGeometry CategoryTheory Limits W332236 in
theorem OMA.solution : type_of% @OMA.S_mo_332236.main := fun hall => aux hall
