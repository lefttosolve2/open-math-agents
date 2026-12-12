import OMAStatements.S_mo_208926

open CategoryTheory OMA.S_mo_208926

namespace OMA.InertiaComparison

variable {M D B : Type*} [Category* M] [Category* D] [Category* B]

private theorem criterion (F : M ⥤ D) (q : D ⥤ B) [F.Faithful] :
    Identifies F q ↔ ∀ x, Function.Surjective (comparison F q x) := by
  constructor
  · rintro ⟨e, he, _⟩ x b
    exact ⟨(e x).symm b, by rw [← he, MulEquiv.apply_symm_apply]⟩
  intro h
  have inj (x : M) : Function.Injective (comparison F q x) := by
    intro a b hab
    apply Subtype.ext
    apply Iso.ext
    apply F.map_injective
    exact congrArg (fun z : vertical q (F.obj x) => z.val.hom) hab
  refine ⟨fun x => MulEquiv.ofBijective _ ⟨inj x, h x⟩, fun _ _ => rfl, ?_⟩
  intro x y f a b
  change _ ↔ F.map a.val.hom ≫ F.map f = F.map f ≫ F.map b.val.hom
  rw [← F.map_comp, ← F.map_comp]
  exact ⟨congrArg F.map, fun e => F.map_injective e⟩

private theorem stabilizer (T : D) (x : Under T) (q : D ⥤ B) (a : vertical q x.right) :
    a ∈ Set.range (comparison (Under.forget T) q x) ↔ x.hom ≫ a.val.hom = x.hom := by
  constructor
  · rintro ⟨b, rfl⟩
    exact Under.w b.val.hom
  intro h
  exact ⟨⟨Under.isoMk a.val h, a.property⟩, Subtype.ext (Iso.ext rfl)⟩

end OMA.InertiaComparison

open OMA.InertiaComparison in
theorem OMA.solution : type_of% @OMA.S_mo_208926.main := by
  refine ⟨?_, fun F q _ => criterion F q, ?_, stabilizer, ?_⟩
  · intro F q transport cancel
    constructor
    · rintro ⟨e, he, _⟩ x
      rw [← funext (he x)]
      exact (e x).bijective
    intro bij
    refine ⟨fun x => MulEquiv.ofBijective _ (bij x), fun _ _ => rfl, ?_⟩
    intro x y f a b
    change _ ↔ F.map a.val.hom ≫ F.map f = F.map f ≫ F.map b.val.hom
    rw [← F.map_comp, ← F.map_comp]
    refine ⟨congrArg F.map, fun h => ?_⟩
    obtain ⟨c, hc⟩ := transport x y f b
    rw [← hc] at h
    have eq : a = c := by
      apply (bij x).injective
      apply cancel x y f
      rw [F.map_comp, F.map_comp] at h
      exact h
    exact eq.symm ▸ hc
  · intro F q _ _
    apply (criterion F q).mpr
    intro x b
    have he : F.mapIso (F.preimageIso b.val) = b.val := by
      apply Iso.ext
      exact F.map_preimage b.val.hom
    refine ⟨⟨F.preimageIso b.val, ?_⟩, Subtype.ext he⟩
    change q.mapIso (F.mapIso (F.preimageIso b.val)) = Iso.refl _
    rw [he]
    exact b.property
  · let x : Under (PUnit : Type) := Under.mk (↾fun _ : PUnit => false)
    let q := (Functor.const (Type 0)).obj (PUnit : Type)
    let a : vertical q x.right :=
      ⟨(Equiv.swap false true).toIso, Iso.ext rfl⟩
    refine ⟨x, rfl, fun h => ?_⟩
    have he := (stabilizer _ x q a).mp (h a)
    have bad := ConcreteCategory.congr_hom he PUnit.unit
    change Equiv.swap false true false = false at bad
    simp at bad
