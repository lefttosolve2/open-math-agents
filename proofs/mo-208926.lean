import OMAStatements.S_mo_208926

open CategoryTheory OMA.S_mo_208926

namespace OMA.P_mo_208926

universe u v w i j k
variable {M : Type u} {D : Type v} {B : Type w}
  [Category.{i} M] [Category.{j} D] [Category.{k} B]
  (F : M ⥤ D) (q : D ⥤ B)

theorem bijective_of_identifies (h : Identifies F q) (x : M) :
    Function.Bijective (comparison F q x) := by
  obtain ⟨e, he, _⟩ := h
  have hf : (e x : vertical (F ⋙ q) x → vertical q (F.obj x)) = comparison F q x :=
    funext (he x)
  rw [← hf]
  exact (e x).bijective

theorem identifies_of_bijective
    (h : ∀ x, Function.Bijective (comparison F q x))
    (reflects : ∀ (x y : M) (f : x ⟶ y)
      (a : vertical (F ⋙ q) x) (b : vertical (F ⋙ q) y),
      F.map a.val.hom ≫ F.map f = F.map f ≫ F.map b.val.hom →
      a.val.hom ≫ f = f ≫ b.val.hom) :
    Identifies F q := by
  refine ⟨fun x => MulEquiv.ofBijective (comparison F q x) (h x),
    fun _ _ => rfl, ?_⟩
  intro x y f a b
  change a.val.hom ≫ f = f ≫ b.val.hom ↔
    F.map a.val.hom ≫ F.map f = F.map f ≫ F.map b.val.hom
  refine ⟨fun h' => ?_, reflects x y f a b⟩
  simpa only [Functor.map_comp] using congrArg (fun g => F.map g) h'

theorem faithful_iff [F.Faithful] :
    Identifies F q ↔ ∀ x, Function.Surjective (comparison F q x) := by
  refine ⟨fun h x => (bijective_of_identifies F q h x).2, ?_⟩
  intro h
  apply identifies_of_bijective F q
  · intro x
    refine ⟨?_, h x⟩
    intro a b hab
    apply Subtype.ext
    apply Iso.ext
    apply F.map_injective
    exact congrArg (fun c : vertical q (F.obj x) => c.val.hom) hab
  · intro x y f a b hab
    apply F.map_injective
    simpa only [Functor.map_comp] using hab

theorem under_range (T : D) (x : Under T) (a : vertical q x.right) :
    a ∈ Set.range (comparison (Under.forget T) q x) ↔
    x.hom ≫ a.val.hom = x.hom := by
  constructor
  · rintro ⟨b, rfl⟩
    exact Under.w b.val.hom
  · intro ha
    let e : Aut x := Under.isoMk a.val ha
    have he : ((Under.forget T).mapIso e) = a.val := by
      apply Iso.ext
      rfl
    have hv : e ∈ vertical (Under.forget T ⋙ q) x := by
      change onAut (Under.forget T ⋙ q) x e = 1
      change onAut q x.right ((Under.forget T).mapIso e) = 1
      rw [he]
      exact a.property
    refine ⟨⟨e, hv⟩, Subtype.ext ?_⟩
    exact he

end OMA.P_mo_208926

open OMA.P_mo_208926

theorem OMA.solution : type_of% @OMA.S_mo_208926.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F q transport cancel
    refine ⟨bijective_of_identifies F q, fun h => identifies_of_bijective F q h ?_⟩
    intro x y f a b hab
    obtain ⟨c, hc⟩ := transport x y f b
    have hmap : F.map c.val.hom ≫ F.map f = F.map f ≫ F.map b.val.hom := by
      simpa only [Functor.map_comp] using congrArg (fun g => F.map g) hc
    have hac : a = c := (h x).1
      (cancel x y f (comparison F q x a) (comparison F q x c) (hab.trans hmap.symm))
    simpa only [hac] using hc
  · intro F q hF
    exact faithful_iff F q
  · intro F q hFull hFaithful
    apply (faithful_iff F q).2
    intro x a
    let e := F.preimageIso a.val
    have he : F.mapIso e = a.val := by
      apply Iso.ext
      exact F.map_preimage a.val.hom
    have hv : e ∈ vertical (F ⋙ q) x := by
      change onAut (F ⋙ q) x e = 1
      change onAut q (F.obj x) (F.mapIso e) = 1
      rw [he]
      exact a.property
    exact ⟨⟨e, hv⟩, Subtype.ext he⟩
  · intro T x q a
    exact under_range q T x a
  · let x : Under (PUnit : Type) := Under.mk (Y := Bool) (TypeCat.ofHom fun _ => false)
    let q := (Functor.const (Type 0)).obj (PUnit : Type)
    let a : vertical q x.right := ⟨Equiv.boolNot.toIso, by
      change onAut q x.right Equiv.boolNot.toIso = 1
      apply Iso.ext
      rfl⟩
    refine ⟨x, rfl, fun hs => ?_⟩
    have h := (under_range q (PUnit : Type) x a).1 (hs a)
    have hn := congrArg (fun f : (PUnit : Type) ⟶ Bool => f PUnit.unit) h
    change true = false at hn
    cases hn
