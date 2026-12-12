import OMAStatements.S_mo_208926

/- Crux. For all categories M, D, and B, all functors F : M ⥤ D and q : D ⥤ B,
assume HasTransport (F ⋙ q), assume that for every x y : M, f : x ⟶ y, and
a b : vertical q (F.obj x), the equality a.val.hom ≫ F.map f = b.val.hom ≫ F.map f
implies a = b, and assume that for every x : M, comparison F q x is injective.
Then for every x y : M, f : x ⟶ y, a : vertical (F ⋙ q) x, and
b : vertical (F ⋙ q) y, the equality F.map (a.val.hom ≫ f) = F.map (f ≫ b.val.hom)
implies a.val.hom ≫ f = f ≫ b.val.hom.
-/

open CategoryTheory OMA.S_mo_208926

universe u v w i j k
variable {M : Type u} {D : Type v} {B : Type w}
  [Category.{i} M] [Category.{j} D] [Category.{k} B]

private theorem reflects_with_transport
    (F : M ⥤ D) (q : D ⥤ B)
    (transport : HasTransport (F ⋙ q))
    (cancel : ∀ (x y : M) (f : x ⟶ y) (a b : vertical q (F.obj x)),
      a.val.hom ≫ F.map f = b.val.hom ≫ F.map f → a = b)
    (injective : ∀ x : M, Function.Injective (comparison F q x))
    (x y : M) (f : x ⟶ y) (a : vertical (F ⋙ q) x) (b : vertical (F ⋙ q) y)
    (h : F.map (a.val.hom ≫ f) = F.map (f ≫ b.val.hom)) :
    a.val.hom ≫ f = f ≫ b.val.hom := by
  obtain ⟨c, hc⟩ := transport x y f b
  have mapped := congrArg (fun g => F.map g) hc
  have same : comparison F q x a = comparison F q x c := by
    apply cancel x y f
    change F.map a.val.hom ≫ F.map f = F.map c.val.hom ≫ F.map f
    simpa only [F.map_comp] using h.trans mapped.symm
  rw [injective x same]
  exact hc

private theorem comparison_bijective_of_identifies (F : M ⥤ D) (q : D ⥤ B)
    (h : Identifies F q) (x : M) : Function.Bijective (comparison F q x) := by
  obtain ⟨e, he, _⟩ := h
  have eq : (e x : _ → _) = comparison F q x := funext (he x)
  rw [← eq]
  exact (e x).bijective

private theorem identifies_of_bijective (F : M ⥤ D) (q : D ⥤ B)
    (bijective : ∀ x : M, Function.Bijective (comparison F q x))
    (reflects : ∀ (x y : M) (f : x ⟶ y) (a : vertical (F ⋙ q) x)
      (b : vertical (F ⋙ q) y),
      F.map (a.val.hom ≫ f) = F.map (f ≫ b.val.hom) → a.val.hom ≫ f = f ≫ b.val.hom) :
    Identifies F q := by
  refine ⟨fun x => MulEquiv.ofBijective (comparison F q x) (bijective x), ?_, ?_⟩
  · intro x a
    rfl
  · intro x y f a b
    change _ ↔ F.map a.val.hom ≫ F.map f = F.map f ≫ F.map b.val.hom
    rw [← F.map_comp, ← F.map_comp]
    exact ⟨congrArg (fun g => F.map g), reflects x y f a b⟩

private theorem identifies_of_surjective (F : M ⥤ D) (q : D ⥤ B) [F.Faithful]
    (surjective : ∀ x : M, Function.Surjective (comparison F q x)) : Identifies F q := by
  refine identifies_of_bijective F q ?_ (fun _ _ _ _ _ h => F.map_injective h)
  intro x
  refine ⟨?_, surjective x⟩
  intro a b h
  apply Subtype.ext
  apply Iso.ext
  apply F.map_injective
  exact congrArg (fun z : vertical q (F.obj x) => z.val.hom) h

private theorem mem_vertical_iff (q : D ⥤ B) (x : D) (a : Aut x) :
    a ∈ vertical q x ↔ q.map a.hom = 𝟙 (q.obj x) := by
  change onAut q x a = 1 ↔ _
  exact ⟨fun h => congrArg Iso.hom h, fun h => Iso.ext h⟩

private theorem comparison_surjective_of_full (F : M ⥤ D) (q : D ⥤ B)
    [F.Full] [F.Faithful] (x : M) : Function.Surjective (comparison F q x) := by
  intro a
  let i : Aut x := F.preimageIso a.val
  have mapped : F.map i.hom = a.val.hom := F.map_preimage _
  refine ⟨⟨i, ?_⟩, ?_⟩
  · apply (mem_vertical_iff (F ⋙ q) x i).2
    change q.map (F.map i.hom) = _
    rw [mapped]
    exact (mem_vertical_iff q (F.obj x) a.val).1 a.property
  · apply Subtype.ext
    exact Iso.ext mapped

private theorem under_range (T : D) (x : Under T) (q : D ⥤ B) (a : vertical q x.right) :
    a ∈ Set.range (comparison (Under.forget T) q x) ↔ x.hom ≫ a.val.hom = x.hom := by
  constructor
  · rintro ⟨b, rfl⟩
    exact Under.w b.val.hom
  · intro fixes
    let i : Aut x := Under.isoMk a.val fixes
    have mapped : (Under.forget T).map i.hom = a.val.hom := rfl
    refine ⟨⟨i, ?_⟩, ?_⟩
    · apply (mem_vertical_iff (Under.forget T ⋙ q) x i).2
      change q.map ((Under.forget T).map i.hom) = _
      rw [mapped]
      exact (mem_vertical_iff q x.right a.val).1 a.property
    · apply Subtype.ext
      exact Iso.ext mapped

theorem OMA.solution : type_of% @OMA.S_mo_208926.main := by
  refine ⟨?_, ?_, ?_, under_range, ?_⟩
  · intro F q transport cancel
    refine ⟨comparison_bijective_of_identifies F q, ?_⟩
    intro bijective
    exact identifies_of_bijective F q bijective
      (reflects_with_transport F q transport cancel (fun x => (bijective x).1))
  · intro F q _
    exact ⟨fun h x => (comparison_bijective_of_identifies F q h x).2,
      identifies_of_surjective F q⟩
  · intro F q _ _
    exact identifies_of_surjective F q (comparison_surjective_of_full F q)
  · let x : Under (PUnit : Type) := Under.mk (TypeCat.ofHom (fun _ : PUnit => false))
    let q : Type ⥤ Type := (Functor.const (Type 0)).obj (PUnit : Type)
    let flip : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
    let a : vertical q x.right := ⟨flip.toIso, (mem_vertical_iff q x.right flip.toIso).2 rfl⟩
    refine ⟨x, rfl, ?_⟩
    intro surjective
    have fixes := (under_range (PUnit : Type) x q a).1 (surjective a)
    have impossible : true = false :=
      congrArg (fun f : (PUnit : Type) ⟶ Bool => f PUnit.unit) fixes
    cases impossible
