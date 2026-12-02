import OMAStatements.S_mo_159209

open OMA.S_mo_159209 CategoryTheory
open scoped ModuleCat.Algebra

namespace OMA.X_mo_159209

universe u

lemma projection_example {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (i : S →+ R) (hi : ∀ r x, i (f r*x) = r*i x)
    (hs : ∀ x, f (i x) = x) (hn : ∃ r : R, r ≠ 0 ∧ f r = 0) :
    IsExample f := by
  letI : Algebra R S := f.toAlgebra
  change Module.Finite R S ∧ Module.Projective R S ∧
    ¬ IsMoritaEquivalent R R (Module.End R S)
  let pr : R →ₗ[R] S := Algebra.linearMap R S
  let inc : S →ₗ[R] R :=
    { i with map_smul' := fun r x => hi r x }
  refine ⟨Module.Finite.of_surjective pr (fun x => ⟨i x,hs x⟩),
    Module.Projective.of_split inc pr (LinearMap.ext hs),?_⟩
  obtain ⟨r,hr,hr0⟩ := hn
  have hzero : algebraMap R (Module.End R S) r = 0 := by
    ext x
    change f r*x = 0
    rw [hr0,zero_mul]
  intro ⟨⟨M⟩⟩
  let X : ModuleCat R := ModuleCat.of R R
  let Y := M.eqv.functor.obj X
  have hY : r • (𝟙 Y : Y ⟶ Y) = 0 := by
    ext y
    change (algebraMap R (Module.End R S) r) • y = 0
    rw [hzero,zero_smul]
  have hmap : M.eqv.functor.map (r • (𝟙 X : X ⟶ X)) = M.eqv.functor.map (0 : X ⟶ X) := by
    rw [CategoryTheory.Functor.map_smul,CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_zero]
    exact hY
  have he := congrArg (fun m : X ⟶ X => m.hom (1:R)) (M.eqv.functor.map_injective hmap)
  change r*1=0 at he
  exact hr (by simpa using he)

end OMA.X_mo_159209

open OMA.X_mo_159209

theorem OMA.solution : type_of% @OMA.S_mo_159209.main := by
  intro S T _ _ _ _
  constructor
  · let i : S →+ S × T := ⟨⟨fun x => (x,0),rfl⟩,fun x y => by simp⟩
    apply projection_example (RingHom.fst S T) i (fun r x => Prod.ext rfl (mul_zero r.2).symm) (fun _ => rfl)
    exact ⟨(0,1),by simp, rfl⟩
  · let i : T →+ S × T := ⟨⟨fun x => (0,x),rfl⟩,fun x y => by simp⟩
    apply projection_example (RingHom.snd S T) i (fun r x => Prod.ext (mul_zero r.1).symm rfl) (fun _ => rfl)
    exact ⟨(1,0),by simp, rfl⟩
