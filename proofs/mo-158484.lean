import OMAStatements.S_mo_158484

open CategoryTheory Opposite
open OMA.S_mo_158484

theorem OMA.solution : type_of% @OMA.S_mo_158484.main := by
  let F := (constantSheaf pointTopology (Type)).obj ℕ
  refine ⟨F, Sheaf.isConstant_of_iso pointTopology (Iso.refl F), ?_⟩
  let P := (Functor.const PointSiteᵒᵖ).obj (ℕ : Type)
  let point := GrothendieckTopology.pointBot.{0} pointObject
  -- Sheafification preserves the stalk, which is evaluation at the unique object.
  have stalkIso : pointFiber.obj F ≅ (ℕ : Type) :=
    (point.presheafToSheafCompSheafFiberIso (Type)).app P ≪≫
      (GrothendieckTopology.pointBotPresheafFiberIso pointObject (Type)).app P
  intro h
  exact (stalkIso.toEquiv.finite_iff.mp h).false
