import OMAStatements.S_mo_148836
import Mathlib

/-!
Proof of the Borceux–Dejean equivalence PSh(C̄) ≌ PSh(C), with C̄ the full subcategory of
retracts of representables. Idea: the formal Karoubi envelope `Karoubi Cᵒᵖ` is equivalent to
`C̄ᵒᵖ` (an idempotent `p` on `c` goes to the presheaf of maps `f` into `c` with `f ≫ p = f`),
and Mathlib's `karoubiUniversal` identifies functors out of `Karoubi Cᵒᵖ` into the idempotent
complete category `Type u` with functors out of `Cᵒᵖ`.
-/

open OMA.S_mo_148836

namespace OMA.P_mo_148836

open CategoryTheory Opposite Idempotents

universe u

instance typeIdemComplete : IsIdempotentComplete (Type u) := by
  rw [isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent]
  intro X p hp
  infer_instance

variable {C : Type u} [SmallCategory C]

abbrev Yp (X : C) (p : X ⟶ X) : Cᵒᵖ ⥤ Type u where
  obj c := {f : c.unop ⟶ X // f ≫ p = f}
  map g := ↾fun f => ⟨g.unop ≫ f.1, by rw [Category.assoc, f.2]⟩
  map_id := by intros; ext f; simp
  map_comp := by intros; ext f; simp

def Yret (X : C) (p : X ⟶ X) (hp : p ≫ p = p) : Retract (Yp X p) (yoneda.obj X) where
  i := { app := fun c => ↾fun f => f.1 }
  r := { app := fun c => ↾fun f => ⟨f ≫ p, by rw [Category.assoc, hp]⟩,
         naturality := by intros; ext f; simp [Yp] }
  retract := by ext c f; exact f.2

def DY (X : C) (p : X ⟶ X) (hp : p ≫ p = p) : KaroubiEnvelope C :=
  ⟨Yp X p, X, ⟨Yret X p hp⟩⟩

lemma app_eq {X X' : C} {p : X ⟶ X} {p' : X' ⟶ X'} (hp : p ≫ p = p)
    (α : Yp X p ⟶ Yp X' p') {c : Cᵒᵖ} (f : (Yp X p).obj c) :
    (α.app c f).1 = f.1 ≫ (α.app (op X) ⟨p, hp⟩).1 := by
  have h1 : f = (Yp X p).map f.1.op ⟨p, hp⟩ := Subtype.ext f.2.symm
  conv_lhs => rw [h1]
  rw [NatTrans.naturality_apply]
  rfl

lemma unop_idem (P : Karoubi Cᵒᵖ) : P.p.unop ≫ P.p.unop = P.p.unop := by
  rw [← unop_comp, P.idem]

def Phi : Karoubi Cᵒᵖ ⥤ (KaroubiEnvelope C)ᵒᵖ where
  obj P := op (DY P.X.unop P.p.unop (unop_idem P))
  map {P Q} φ := (ObjectProperty.homMk
    { app := fun c => ↾fun f => ⟨f.1 ≫ φ.f.unop, by
        rw [Category.assoc, ← unop_comp, Karoubi.p_comp]⟩
      naturality := by intros; ext f; exact Subtype.ext (Category.assoc _ _ _) } :
      DY Q.X.unop Q.p.unop (unop_idem Q) ⟶ DY P.X.unop P.p.unop (unop_idem P)).op
  map_id := by
    intro P
    apply Quiver.Hom.unop_inj
    ext c f
    exact Subtype.ext f.2
  map_comp := by
    intros
    apply Quiver.Hom.unop_inj
    ext c f
    exact Subtype.ext (Category.assoc _ _ _).symm

def phiFF : (Phi (C := C)).FullyFaithful where
  preimage {P Q} g :=
    { f := ((g.unop.hom.app (op Q.X.unop) ⟨Q.p.unop, unop_idem Q⟩).1).op
      comm := by
        apply Quiver.Hom.unop_inj
        simp only [unop_comp, Quiver.Hom.unop_op]
        have h2 := (g.unop.hom.app (op Q.X.unop) ⟨Q.p.unop, unop_idem Q⟩).2
        have h3 := app_eq (unop_idem Q) g.unop.hom (c := op Q.X.unop) ⟨Q.p.unop, unop_idem Q⟩
        rw [Category.assoc, h2]
        exact h3.symm }
  map_preimage := by
    intro P Q g
    apply Quiver.Hom.unop_inj
    ext c f
    exact Subtype.ext (app_eq (unop_idem Q) g.unop.hom f).symm
  preimage_map := by
    intro P Q φ
    refine Karoubi.hom_ext _ _ ?_
    apply Quiver.Hom.unop_inj
    change Q.p.unop ≫ φ.f.unop = φ.f.unop
    rw [← unop_comp, Karoubi.comp_p]

lemma yo_app {c : C} (α : yoneda.obj c ⟶ yoneda.obj c) {c' : Cᵒᵖ} (f : c'.unop ⟶ c) :
    α.app c' f = f ≫ α.app (op c) (𝟙 c) := by
  have h1 : f = (yoneda.obj c).map f.op (𝟙 c) := by simp
  conv_lhs => rw [h1]
  rw [NatTrans.naturality_apply]
  simp

instance : (Phi (C := C)).EssSurj where
  mem_essImage Z := by
    obtain ⟨c, ⟨R⟩⟩ := Z.unop.property
    have hRi : ∀ {c' : Cᵒᵖ} (x : Z.unop.obj.obj c'), R.r.app c' (R.i.app c' x) = x := by
      intro c' x
      have := congr_arg (fun t => t.app c' x) R.retract
      exact this
    have he : ∀ {c' : Cᵒᵖ} (f : c'.unop ⟶ c),
        (R.r ≫ R.i).app c' f = f ≫ (R.r ≫ R.i).app (op c) (𝟙 c) := fun f => yo_app _ f
    have hidem : (R.r ≫ R.i).app (op c) (𝟙 c) ≫ (R.r ≫ R.i).app (op c) (𝟙 c) =
        (R.r ≫ R.i).app (op c) (𝟙 c) := by
      rw [← he]
      simp [hRi]
    have hfix : ∀ {c' : Cᵒᵖ} (x : Z.unop.obj.obj c'),
        R.i.app c' x ≫ (R.r ≫ R.i).app (op c) (𝟙 c) = R.i.app c' x := by
      intro c' x
      rw [← he]
      simp [hRi]
    let K : Karoubi Cᵒᵖ := ⟨op c, ((R.r ≫ R.i).app (op c) (𝟙 c)).op, by
      apply Quiver.Hom.unop_inj; simpa using hidem⟩
    let eqv : ∀ c' : Cᵒᵖ, Z.unop.obj.obj c' ≃
        {f : c'.unop ⟶ c // f ≫ (R.r ≫ R.i).app (op c) (𝟙 c) = f} := fun c' =>
      { toFun := fun x => ⟨R.i.app c' x, hfix x⟩
        invFun := fun f => R.r.app c' f.1
        left_inv := fun x => hRi x
        right_inv := fun f => by
          apply Subtype.ext
          change (R.r ≫ R.i).app c' f.1 = f.1
          rw [he]
          exact f.2 }
    refine ⟨K, ⟨?_⟩⟩
    refine Iso.op (ObjectProperty.isoMk _ (NatIso.ofComponents (fun c' => (eqv c').toIso) ?_))
    intro c₁ c₂ g
    ext x
    apply Subtype.ext
    exact NatTrans.naturality_apply R.i g x

end OMA.P_mo_148836

open OMA.P_mo_148836 CategoryTheory Idempotents in
theorem OMA.solution : type_of% @OMA.S_mo_148836.main := by
  intro C _
  have : (Phi (C := C)).Full := phiFF.full
  have : (Phi (C := C)).Faithful := phiFF.faithful
  have : (Phi (C := C)).IsEquivalence := {}
  exact ⟨(Phi (C := C)).asEquivalence.symm.congrLeft.trans
    (karoubiUniversal (Opposite C) (Type _)).symm⟩
