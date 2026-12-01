import OMAStatements.S_mo_459760
import Mathlib

/-!
The diagram sending an n-simplex to the free abelian group on its n+1 vertices, with maps pushing
forward along the simplicial operator, is a module over the category of simplices. Its value on the
degeneracy from a degenerate 1-simplex to its 0-simplex is the sum map from Z^2 to Z, which is not
injective, while every diagram pulled back along the last-vertex functor sends all arrows to
isomorphisms (the target SingleObj G is a groupoid).
-/

open CategoryTheory Opposite

namespace OMA.Cool8_459760

noncomputable def M (G : Type) [Group G] : OMA.S_mo_459760.Simplices G ⥤ ModuleCat.{0} ℤ where
  obj X := ModuleCat.of ℤ (Fin (X.unop.fst.unop.len + 1) →₀ ℤ)
  map {X Y} f := ModuleCat.ofHom (Finsupp.lmapDomain ℤ ℤ (f.unop.val.unop.toOrderHom))
  map_id X := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro a b
    simp
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro a b
    simp

end OMA.Cool8_459760

open OMA.Cool8_459760 in
theorem OMA.solution : type_of% @OMA.S_mo_459760.main := by
  intro G _
  refine ⟨M G, fun A ⟨e⟩ => ?_⟩
  let τ : (nerve (SingleObj G)).obj (op (SimplexCategory.mk 0)) :=
    ComposableArrows.mk₀ (SingleObj.star G)
  let θ : SimplexCategory.mk 1 ⟶ SimplexCategory.mk 0 := SimplexCategory.σ 0
  let Y : OMA.S_mo_459760.Simplices G := op ⟨op (SimplexCategory.mk 0), τ⟩
  let X : OMA.S_mo_459760.Simplices G :=
    op ⟨op (SimplexCategory.mk 1), (nerve (SingleObj G)).map θ.op τ⟩
  let f : X ⟶ Y := Quiver.Hom.op ⟨θ.op, rfl⟩
  have hiso : IsIso ((M G).map f) := (NatIso.isIso_map_iff e f).mpr (by
    show IsIso (A.map ((OMA.S_mo_459760.lastVertex G).map f))
    infer_instance)
  have hinj : Function.Injective ((M G).map f).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have h0 : ((M G).map f).hom (Finsupp.single 0 1) = ((M G).map f).hom (Finsupp.single 1 1) := by
    change Finsupp.mapDomain _ _ = Finsupp.mapDomain _ _
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    congr 1
  have h1 := hinj h0
  have h2 := (Finsupp.single_left_inj (one_ne_zero (α := ℤ))).mp h1
  exact absurd (congrArg Fin.val h2) (by simp)
