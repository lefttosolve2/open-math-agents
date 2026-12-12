import OMAStatements.S_mo_208926

namespace OMA.S_mo_208926.Aux
open CategoryTheory OMA.S_mo_208926

universe u v w i j k

variable {M : Type u} {D : Type v} {B : Type w}
  [Category.{i} M] [Category.{j} D] [Category.{k} B]

lemma comparison_hom (F : M ⥤ D) (q : D ⥤ B) (x : M) (a : vertical (F ⋙ q) x) :
    (comparison F q x a).val.hom = F.map a.val.hom := rfl

lemma identifies_of_bij (F : M ⥤ D) (q : D ⥤ B)
    (bij : ∀ x, Function.Bijective (comparison F q x))
    (back : ∀ (x y : M) (f : x ⟶ y) (a : vertical (F ⋙ q) x) (b : vertical (F ⋙ q) y),
      F.map a.val.hom ≫ F.map f = F.map f ≫ F.map b.val.hom → a.val.hom ≫ f = f ≫ b.val.hom) :
    Identifies F q := by
  refine ⟨fun x => MulEquiv.ofBijective (comparison F q x) (bij x), fun x a => rfl, ?_⟩
  intro x y f a b
  constructor
  · intro h
    change F.map a.val.hom ≫ F.map f = F.map f ≫ F.map b.val.hom
    rw [← F.map_comp, h, F.map_comp]
  · intro h
    exact back x y f a b h

lemma comparison_inj (F : M ⥤ D) (q : D ⥤ B) [F.Faithful] (x : M) :
    Function.Injective (comparison F q x) := by
  intro a b h
  have : F.map a.val.hom = F.map b.val.hom := congrArg (fun z => z.val.hom) h
  exact Subtype.ext (Iso.ext (F.map_injective this))

lemma part2 (F : M ⥤ D) (q : D ⥤ B) [F.Faithful] :
    Identifies F q ↔ ∀ x, Function.Surjective (comparison F q x) := by
  constructor
  · rintro ⟨e, he, -⟩ x c
    obtain ⟨a, rfl⟩ := (e x).surjective c
    exact ⟨a, (he x a).symm⟩
  · intro hs
    refine identifies_of_bij F q (fun x => ⟨comparison_inj F q x, hs x⟩) ?_
    intro x y f a b h
    apply F.map_injective
    rw [F.map_comp, F.map_comp, h]

lemma part4 (T : D) (x : Under T) (q : D ⥤ B) (a : vertical q x.right) :
    a ∈ Set.range (comparison (Under.forget T) q x) ↔ x.hom ≫ a.val.hom = x.hom := by
  constructor
  · rintro ⟨a', rfl⟩
    exact Under.w a'.val.hom
  · intro h
    let a' : x ≅ x := Under.isoMk a.val h
    have mem : a' ∈ vertical (Under.forget T ⋙ q) x := by
      have ha := a.property
      simp only [vertical, MonoidHom.mem_ker] at ha ⊢
      apply Iso.ext
      have := congrArg Iso.hom ha
      exact this
    exact ⟨⟨a', mem⟩, Subtype.ext (Iso.ext rfl)⟩

end OMA.S_mo_208926.Aux

open CategoryTheory OMA.S_mo_208926 OMA.S_mo_208926.Aux in
/-- Transport plus injectivity on F-images recovers squares from their images; faithful F makes
comparison injective; full F gives preimages; Under-isos are exactly the automorphisms fixing x.hom. -/
theorem OMA.solution : type_of% @OMA.S_mo_208926.main := by
  refine ⟨?_, fun F q _ => part2 F q, ?_, fun T x q a => part4 T x q a, ?_⟩
  · intro F q htr hfa
    constructor
    · rintro ⟨e, he, -⟩ x
      have : (comparison F q x : _ → _) = e x := funext fun a => (he x a).symm
      rw [this]
      exact (e x).bijective
    · intro bij
      refine identifies_of_bij F q bij ?_
      intro x y f a b h
      obtain ⟨a', ha'⟩ := htr x y f b
      have hc : comparison F q x a' = comparison F q x a := by
        apply hfa x y f
        rw [comparison_hom, comparison_hom, ← F.map_comp, ha', F.map_comp, h]
      rw [← (bij x).1 hc]
      exact ha'
  · intro F q _ _
    rw [part2]
    intro x c
    let a : x ≅ x := F.preimageIso c.val
    have mem : a ∈ vertical (F ⋙ q) x := by
      have hc := c.property
      simp only [vertical, MonoidHom.mem_ker] at hc ⊢
      apply Iso.ext
      have := congrArg Iso.hom hc
      change q.map (F.map (F.preimage c.val.hom)) = _
      rw [F.map_preimage]
      exact this
    exact ⟨⟨a, mem⟩, Subtype.ext (Iso.ext (F.map_preimage _))⟩
  · refine ⟨Under.mk (TypeCat.ofHom (fun _ : PUnit => true)), rfl, ?_⟩
    intro hs
    let s : (Under.mk (TypeCat.ofHom (fun _ : PUnit => true))).right ≅
        (Under.mk (TypeCat.ofHom (fun _ : PUnit => true))).right :=
      (Equiv.swap false true).toIso
    have mem : s ∈ vertical ((Functor.const (Type 0)).obj (PUnit : Type)) _ := by
      simp only [vertical, MonoidHom.mem_ker]
      apply Iso.ext
      rfl
    have h := (part4 _ _ _ ⟨s, mem⟩).1 (hs ⟨s, mem⟩)
    have := types_congr_hom h PUnit.unit
    simp [s] at this
