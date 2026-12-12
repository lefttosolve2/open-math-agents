import OMAStatements.S_mo_208926
import Mathlib

-- Problem: mo-208926
-- Upstream: https://mathoverflow.net/questions/208926
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_208926

open CategoryTheory OMA.S_mo_208926

universe u v w i j k
variable {M : Type u} {D : Type v} {B : Type w}
  [Category.{i} M] [Category.{j} D] [Category.{k} B]

variable (F : M ⥤ D) (q : D ⥤ B)

theorem map_square {x y : M} {f : x ⟶ y}
    {a : vertical (F ⋙ q) x} {b : vertical (F ⋙ q) y}
    (h : a.val.hom ≫ f = f ≫ b.val.hom) :
    (comparison F q x a).val.hom ≫ F.map f =
      F.map f ≫ (comparison F q y b).val.hom := by
  change F.map a.val.hom ≫ F.map f = F.map f ≫ F.map b.val.hom
  simpa only [Functor.map_comp] using congrArg (fun g => F.map g) h

theorem identifies_of_bijective
    (hb : ∀ x, Function.Bijective (comparison F q x))
    (reflect : ∀ (x y : M) (f : x ⟶ y) (a : vertical (F ⋙ q) x)
      (b : vertical (F ⋙ q) y),
      (comparison F q x a).val.hom ≫ F.map f =
        F.map f ≫ (comparison F q y b).val.hom →
      a.val.hom ≫ f = f ≫ b.val.hom) :
    Identifies F q := by
  refine ⟨fun x => MulEquiv.ofBijective (comparison F q x) (hb x), fun _ _ => rfl, ?_⟩
  intro x y f a b
  exact ⟨map_square F q, reflect x y f a b⟩

theorem bijective_of_identifies (h : Identifies F q) (x : M) :
    Function.Bijective (comparison F q x) := by
  obtain ⟨e, he, _⟩ := h
  have hx : (e x : _ → _) = (comparison F q x : _ → _) := funext (he x)
  rw [← hx]
  exact (e x).bijective

theorem faithful_injective [F.Faithful] (x : M) :
    Function.Injective (comparison F q x) := by
  intro a b h
  apply Subtype.ext
  apply Iso.ext
  apply F.map_injective
  exact congrArg (fun c : vertical q (F.obj x) => c.val.hom) h

theorem faithful_iff [F.Faithful] :
    Identifies F q ↔ ∀ x, Function.Surjective (comparison F q x) := by
  refine ⟨fun h x => (bijective_of_identifies F q h x).surjective, ?_⟩
  intro hs
  apply identifies_of_bijective F q (fun x => ⟨faithful_injective F q x, hs x⟩)
  intro x y f a b h
  change F.map a.val.hom ≫ F.map f = F.map f ≫ F.map b.val.hom at h
  apply F.map_injective
  simpa only [Functor.map_comp] using h

theorem transport_iff (ht : HasTransport (F ⋙ q))
    (hc : ∀ (x y : M) (f : x ⟶ y) (a b : vertical q (F.obj x)),
      a.val.hom ≫ F.map f = b.val.hom ≫ F.map f → a = b) :
    Identifies F q ↔ ∀ x, Function.Bijective (comparison F q x) := by
  refine ⟨bijective_of_identifies F q, ?_⟩
  intro hb
  apply identifies_of_bijective F q hb
  intro x y f a b h
  obtain ⟨c, hcf⟩ := ht x y f b
  have hac := hc x y f _ _ (h.trans (map_square F q hcf).symm)
  exact ((hb x).injective hac).symm ▸ hcf

theorem full_identifies [F.Full] [F.Faithful] : Identifies F q := by
  apply (faithful_iff F q).2
  intro x b
  let a := F.preimageIso b.val
  have ha : F.mapIso a = b.val := by
    apply Iso.ext
    change F.map (F.preimage b.val.hom) = b.val.hom
    simp
  have hv : a ∈ vertical (F ⋙ q) x := by
    change q.mapIso (F.mapIso a) = (1 : Aut _)
    rw [ha]
    exact b.property
  exact ⟨⟨a, hv⟩, Subtype.ext ha⟩

theorem under_range (T : D) (x : Under T) (a : vertical q x.right) :
    a ∈ Set.range (comparison (Under.forget T) q x) ↔ x.hom ≫ a.val.hom = x.hom := by
  constructor
  · rintro ⟨b, rfl⟩
    exact Under.w b.val.hom
  · intro h
    let b : Aut x := Under.isoMk a.val h
    have hb : b ∈ vertical (Under.forget T ⋙ q) x := by
      change q.mapIso a.val = (1 : Aut _)
      exact a.property
    exact ⟨⟨b, hb⟩, Subtype.ext (Iso.ext (by rfl))⟩

theorem bool_example :
    ∃ x : Under (PUnit : Type), x.right = Bool ∧
      ¬ Function.Surjective (comparison (Under.forget (PUnit : Type))
        ((Functor.const (Type 0)).obj (PUnit : Type)) x) := by
  let x : Under (PUnit : Type) := Under.mk (↾fun _ : PUnit => false)
  let q := (Functor.const (Type 0)).obj (PUnit : Type)
  let a : vertical q x.right := ⟨Equiv.boolNot.toIso, by
    apply Iso.ext
    rfl⟩
  refine ⟨x, rfl, fun hs => ?_⟩
  have h := (under_range q (PUnit : Type) x a).1 (hs a)
  have he := congrArg (fun g : (PUnit : Type) ⟶ x.right => g PUnit.unit) h
  change true = false at he
  cases he

end OMA.Aux_mo_208926

theorem OMA.solution : type_of% @OMA.S_mo_208926.main := by
  exact ⟨OMA.Aux_mo_208926.transport_iff, OMA.Aux_mo_208926.faithful_iff,
    OMA.Aux_mo_208926.full_identifies, fun T x q a => OMA.Aux_mo_208926.under_range q T x a,
    OMA.Aux_mo_208926.bool_example⟩
