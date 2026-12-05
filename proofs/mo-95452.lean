import OMAStatements.S_mo_95452
import Mathlib

/-!
All four parts follow from the mapping-out bijections. The comparison map L ⟶ F is built
objectwise by surjectivity and is natural (and unique) by injectivity. The unit at a local
object has a retraction, which is a two-sided inverse by injectivity. For an f-equivalence a,
F.map a has an explicit inverse obtained from the bijections, so L.map (F.map a) is an iso.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_95452.main := by
  intro C _ localF L F i j hL lL lF hF
  have iN : ∀ {X Y : C} (f : X ⟶ Y), f ≫ i.app Y = i.app X ≫ L.map f := fun f => i.naturality f
  have jN : ∀ {X Y : C} (f : X ⟶ Y), f ≫ j.app Y = j.app X ≫ F.map f := fun f => j.naturality f
  choose t ht using fun X => (hL X (F.obj X) (lF X)).2 (j.app X)
  have ht' : ∀ X, i.app X ≫ t X = j.app X := ht
  have nat : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), L.map f ≫ t Y = t X ≫ F.map f := by
    intro X Y f
    apply (hL X (F.obj Y) (lF Y)).1
    show i.app X ≫ (L.map f ≫ t Y) = i.app X ≫ (t X ≫ F.map f)
    rw [← Category.assoc, ← iN f, Category.assoc, ht' Y, ← Category.assoc, ht' X, jN f]
  refine ⟨⟨{ app := t, naturality := nat }, fun X => ht' X, fun t' h' => ?_⟩,
    fun X => (iN (j.app X)).symm, ?_, ?_⟩
  · ext X
    apply (hL X (F.obj X) (lF X)).1
    show i.app X ≫ t'.app X = i.app X ≫ t X
    rw [h' X, ht' X]
  · intro X
    obtain ⟨r, hr⟩ := (hL (F.obj X) (F.obj X) (lF X)).2 (𝟙 (F.obj X))
    have hr' : i.app (F.obj X) ≫ r = 𝟙 (F.obj X) := hr
    have hr2 : r ≫ i.app (F.obj X) = 𝟙 (L.obj (F.obj X)) := by
      apply (hL (F.obj X) (L.obj (F.obj X)) (lL _)).1
      show i.app (F.obj X) ≫ (r ≫ i.app (F.obj X)) = i.app (F.obj X) ≫ 𝟙 (L.obj (F.obj X))
      rw [← Category.assoc, hr']
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    exact ⟨⟨r, hr', hr2⟩⟩
  · intro X Y a ha
    obtain ⟨b, hb⟩ := (ha (F.obj X) (lF X)).2 (j.app X)
    have hb' : a ≫ b = j.app X := hb
    obtain ⟨c, hc⟩ := (hF Y X).2 b
    have hc' : j.app Y ≫ c = b := hc
    have h1 : F.map a ≫ c = 𝟙 (F.obj X) := by
      apply (hF X X).1
      show j.app X ≫ (F.map a ≫ c) = j.app X ≫ 𝟙 (F.obj X)
      rw [← Category.assoc, ← jN a, Category.assoc, hc', hb']
      exact (Category.comp_id _).symm
    have h3 : b ≫ F.map a = j.app Y := by
      apply (ha (F.obj Y) (lF Y)).1
      show a ≫ (b ≫ F.map a) = a ≫ j.app Y
      rw [← Category.assoc, hb', jN a]
    have h2 : c ≫ F.map a = 𝟙 (F.obj Y) := by
      apply (hF Y Y).1
      show j.app Y ≫ (c ≫ F.map a) = j.app Y ≫ 𝟙 (F.obj Y)
      rw [← Category.assoc, hc', h3]
      exact (Category.comp_id _).symm
    have : IsIso (F.map a) := ⟨⟨c, h1, h2⟩⟩
    infer_instance
