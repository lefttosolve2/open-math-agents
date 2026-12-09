import OMAStatements.S_mo_469066

open CategoryTheory Opposite Simplicial Limits
open OMA.S_mo_469066

namespace Aux469066

/-- the natural transformation O(X) -> Delta_0 given by evaluating at a vertex -/
def tv (X : SSet.{0}) (x : X.obj (op ⦋0⦌)) :
    (SSet.stdSimplex ⋙ coyoneda.obj (op X)) ⟶ coyoneda.obj (op ⦋0⦌) where
  app m := TypeCat.ofHom (fun (g : X ⟶ SSet.stdSimplex.obj m) =>
    SSet.stdSimplex.objEquiv (g.app (op ⦋0⦌) x))
  naturality m m' θ := by
    apply ConcreteCategory.hom_ext
    intro g
    rfl

end Aux469066

theorem OMA.solution : type_of% @OMA.S_mo_469066.main := by
  let X : SSet.{0} := Δ[0] ⨿ Δ[0]
  let p : (Δ[0] : SSet.{0}).obj (op ⦋0⦌) := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  let x₁ : X.obj (op ⦋0⦌) := (coprod.inl : (Δ[0] : SSet.{0}) ⟶ X).app _ p
  let x₂ : X.obj (op ⦋0⦌) := (coprod.inr : (Δ[0] : SSet.{0}) ⟶ X).app _ p
  refine ⟨X, ⟨x₁⟩, Aux469066.tv X x₁, Aux469066.tv X x₂, ?_⟩
  intro h
  let c : Fin 2 → ((Δ[0] : SSet.{0}) ⟶ Δ[1]) := fun i =>
    SSet.yonedaEquiv.symm (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))
  let g : X ⟶ Δ[1] := coprod.desc (c 0) (c 1)
  have h2 : (Aux469066.tv X x₁).app ⦋1⦌ g = (Aux469066.tv X x₂).app ⦋1⦌ g := by rw [h]
  change SSet.stdSimplex.objEquiv _ = SSet.stdSimplex.objEquiv _ at h2
  have e1 : (g.app (op ⦋0⦌)).hom x₁ = ((c 0).app (op ⦋0⦌)).hom p := by
    have := congrArg (fun φ => (φ.app (op ⦋0⦌)).hom p) (coprod.inl_desc (c 0) (c 1))
    exact this
  have e2 : (g.app (op ⦋0⦌)).hom x₂ = ((c 1).app (op ⦋0⦌)).hom p := by
    have := congrArg (fun φ => (φ.app (op ⦋0⦌)).hom p) (coprod.inr_desc (c 0) (c 1))
    exact this
  rw [e1, e2] at h2
  have h3 : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := h2
  have h4 := congrArg (fun φ => φ.toOrderHom 0) h3
  simp at h4
