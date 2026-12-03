import OMAStatements.S_mo_148836
import Mathlib

namespace OMA.X_mo_148836

open CategoryTheory Idempotents

universe w₁ w₂ v₁ v₂ w₃ v₃

variable {A : Type w₁} {B : Type w₂} [Category.{v₁} A] [Category.{v₂} B]

/-- Extension of `F` to Karoubi envelopes. -/
def Φ (F : A ⥤ B) : Karoubi A ⥤ Karoubi B where
  obj P := ⟨F.obj P.X, F.map P.p, by rw [← F.map_comp, P.idem]⟩
  map f := ⟨F.map f.f, by simp only [← F.map_comp, f.comm]⟩
  map_id P := by ext; rfl
  map_comp f g := by ext; simp

def Φff {F : A ⥤ B} (hF : F.FullyFaithful) : (Φ F).FullyFaithful where
  preimage {P Q} g := ⟨hF.preimage g.f, hF.map_injective (by
    rw [F.map_comp, F.map_comp]
    erw [hF.map_preimage]
    exact g.comm)⟩
  map_preimage g := by ext; simp [Φ]
  preimage_map f := by ext; simp [Φ]

lemma Φess {F : A ⥤ B} (hF : F.FullyFaithful)
    (hR : ∀ Y : B, ∃ a : A, Nonempty (Retract Y (F.obj a))) : (Φ F).EssSurj where
  mem_essImage Q := by
    obtain ⟨a, ⟨R⟩⟩ := hR Q.X
    have hid : F.map (hF.preimage (R.r ≫ Q.p ≫ R.i)) ≫ F.map (hF.preimage (R.r ≫ Q.p ≫ R.i))
        = F.map (hF.preimage (R.r ≫ Q.p ≫ R.i)) := by
      simp only [hF.map_preimage, Category.assoc]
      rw [R.retract_assoc, Q.idem_assoc]
    let P0 : Karoubi A := ⟨a, hF.preimage (R.r ≫ Q.p ≫ R.i), hF.map_injective (by
      rw [F.map_comp]; exact hid)⟩
    refine ⟨P0, ⟨Iso.mk (⟨R.r ≫ Q.p, ?_⟩ : (Φ F).obj P0 ⟶ Q) (⟨Q.p ≫ R.i, ?_⟩ : Q ⟶ (Φ F).obj P0) ?_ ?_⟩⟩
    · simp only [Φ, P0, hF.map_preimage, Category.assoc]
      rw [R.retract_assoc, Q.idem_assoc, Q.idem]
    · simp only [Φ, P0, hF.map_preimage, Category.assoc]
      rw [R.retract_assoc, Q.idem_assoc, Q.idem_assoc]
    · ext; simp only [Φ, P0, Karoubi.comp_f, Karoubi.id_f, hF.map_preimage, Category.assoc]
      rw [Q.idem_assoc]
    · ext; simp only [Φ, P0, Karoubi.comp_f, Karoubi.id_f, Category.assoc]
      rw [R.retract_assoc, Q.idem]

lemma restrict_equiv {F : A ⥤ B} (hF : F.FullyFaithful)
    (hR : ∀ Y : B, ∃ a : A, Nonempty (Retract Y (F.obj a)))
    (D : Type w₃) [Category.{v₃} D] [IsIdempotentComplete D] :
    Nonempty ((B ⥤ D) ≌ (A ⥤ D)) := by
  have := (Φff hF).full
  have := (Φff hF).faithful
  have := Φess hF hR
  have : (Φ F).IsEquivalence := { }
  exact ⟨(karoubiUniversal B D).trans
    (((Φ F).asEquivalence.congrLeft).symm.trans (karoubiUniversal A D).symm)⟩

lemma restrict_equiv_type {F : A ⥤ B} (hF : F.FullyFaithful)
    (hR : ∀ Y : B, ∃ a : A, Nonempty (Retract Y (F.obj a))) :
    Nonempty ((B ⥤ Type w₃) ≌ (A ⥤ Type w₃)) := by
  have : IsIdempotentComplete (Type w₃) :=
    (isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent (Type w₃)).mpr
      (fun _ _ _ => inferInstance)
  exact restrict_equiv hF hR (Type w₃)

end OMA.X_mo_148836

open CategoryTheory Idempotents OMA.X_mo_148836 in
theorem OMA.solution : type_of% @OMA.S_mo_148836.main := by
  intro C _
  let ι : C ⥤ OMA.S_mo_148836.KaroubiEnvelope C :=
    { obj c := ⟨yoneda.obj c, c, ⟨Retract.refl _⟩⟩
      map f := ObjectProperty.homMk (yoneda.map f) }
  have hι : ι.FullyFaithful :=
    { preimage g := Yoneda.fullyFaithful.preimage g.hom
      map_preimage g := by ext1; exact Yoneda.fullyFaithful.map_preimage g.hom
      preimage_map f := Yoneda.fullyFaithful.preimage_map f }
  refine restrict_equiv_type (F := ι.op) hι.op ?_
  intro Y
  obtain ⟨c, ⟨R⟩⟩ := Y.unop.property
  refine ⟨Opposite.op c, ⟨?_⟩⟩
  have R' : Retract Y.unop (ι.obj c) :=
    { i := ObjectProperty.homMk R.i, r := ObjectProperty.homMk R.r,
      retract := by ext1; exact R.retract }
  exact R'.op
