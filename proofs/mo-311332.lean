import OMAStatements.S_mo_311332
import Mathlib

-- Problem: Is there a citeable source for generators and relations of simplicial sets?
-- Upstream: formal-conjectures statements/mo-311332.lean:0
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)

namespace OMA_mo_311332_Proof

open CategoryTheory Opposite OMA.S_mo_311332

universe u

private abbrev Raw (P : Presentation.{u}) (d : SimplexCategory) : Type u :=
  Σ g : P.G, d ⟶ P.dim g

private inductive Rel (P : Presentation.{u}) (d : SimplexCategory) :
    Raw P d → Raw P d → Prop
  | mk (r : P.R) (θ : d ⟶ P.arity r) :
      Rel P d ⟨P.left r, θ ≫ P.lmap r⟩ ⟨P.right r, θ ≫ P.rmap r⟩

private def presentedObj (P : Presentation.{u}) (Δ : SimplexCategoryᵒᵖ) : Type u :=
  Quot (Rel P Δ.unop)

private def presentedMap (P : Presentation.{u}) {Δ₁ Δ₂ : SimplexCategoryᵒᵖ}
    (u : Δ₁ ⟶ Δ₂) : presentedObj P Δ₁ → presentedObj P Δ₂ :=
  Quot.lift (fun x => Quot.mk (Rel P Δ₂.unop) ⟨x.1, u.unop ≫ x.2⟩) <| by
    intro x y h
    cases h with
    | mk r θ =>
      simp only [← Category.assoc]
      exact Quot.sound (Rel.mk r (u.unop ≫ θ))

private def presentedSSet (P : Presentation.{u}) : SSet.{u} where
  obj Δ := presentedObj P Δ
  map u := TypeCat.ofHom (presentedMap P u)
  map_id Δ := by
    ext x
    refine Quot.inductionOn x ?_
    intro ⟨g, α⟩
    change Quot.mk (Rel P Δ.unop) ⟨g, 𝟙 Δ.unop ≫ α⟩ = Quot.mk (Rel P Δ.unop) ⟨g, α⟩
    simp
  map_comp u v := by
    ext x
    refine Quot.inductionOn x ?_
    intro ⟨g, α⟩
    change Quot.mk (Rel P _) ⟨g, (v.unop ≫ u.unop) ≫ α⟩ =
      Quot.mk (Rel P _) ⟨g, v.unop ≫ (u.unop ≫ α)⟩
    simp [Category.assoc]

private def canonAssign (P : Presentation.{u}) : Assignment P (presentedSSet P) :=
  fun g => Quot.mk (Rel P (P.dim g)) ⟨g, 𝟙 (P.dim g)⟩

private lemma canonAssign_respects (P : Presentation.{u}) :
    Respects P (presentedSSet P) (canonAssign P) := by
  intro r
  change Quot.mk (Rel P (P.arity r)) ⟨P.left r, P.lmap r ≫ 𝟙 (P.dim (P.left r))⟩ =
    Quot.mk (Rel P (P.arity r)) ⟨P.right r, P.rmap r ≫ 𝟙 (P.dim (P.right r))⟩
  have hL : P.lmap r ≫ 𝟙 (P.dim (P.left r)) = 𝟙 (P.arity r) ≫ P.lmap r := by simp
  have hR : P.rmap r ≫ 𝟙 (P.dim (P.right r)) = 𝟙 (P.arity r) ≫ P.rmap r := by simp
  rw [hL, hR]
  exact Quot.sound (Rel.mk r (𝟙 (P.arity r)))

private def liftHom (P : Presentation.{u}) (Y : SSet.{u}) (b : Assignment P Y)
    (hb : Respects P Y b) : presentedSSet P ⟶ Y where
  app Δ := TypeCat.ofHom <|
    Quot.lift (fun x : Raw P Δ.unop => Y.map x.2.op (b x.1)) <| by
      intro x y h
      cases h with
      | mk r θ =>
        dsimp only
        rw [op_comp, op_comp, Y.map_comp, Y.map_comp]
        change Y.map θ.op (Y.map (P.lmap r).op (b (P.left r))) =
          Y.map θ.op (Y.map (P.rmap r).op (b (P.right r)))
        rw [hb r]
  naturality Δ₁ Δ₂ u := by
    ext x
    refine Quot.inductionOn x ?_
    intro ⟨g, α⟩
    change Y.map (u.unop ≫ α).op (b g) = Y.map u (Y.map α.op (b g))
    rw [op_comp, Y.map_comp]
    rfl

private theorem main_proof (P : Presentation.{u}) :
    ∃ X : SSet.{u}, ∃ a : Assignment P X, Respects P X a ∧
      ∀ (Y : SSet.{u}) (b : Assignment P Y), Respects P Y b →
        ∃! f : X ⟶ Y, ∀ g, f.app _ (a g) = b g := by
  refine ⟨presentedSSet P, canonAssign P, canonAssign_respects P, ?_⟩
  intro Y b hb
  refine ⟨liftHom P Y b hb, ?_, ?_⟩
  · intro g
    change Y.map (𝟙 (P.dim g)).op (b g) = b g
    rw [op_id, Y.map_id]
    rfl
  · intro f hf
    ext Δ x
    refine Quot.inductionOn x ?_
    intro ⟨g, α⟩
    have hx : Quot.mk (Rel P Δ.unop) ⟨g, α⟩ =
        (presentedSSet P).map α.op (canonAssign P g) := by
      change Quot.mk (Rel P Δ.unop) ⟨g, α⟩ = Quot.mk (Rel P Δ.unop) ⟨g, α ≫ 𝟙 (P.dim g)⟩
      simp
    change f.app Δ (Quot.mk (Rel P Δ.unop) ⟨g, α⟩) = Y.map α.op (b g)
    rw [hx]
    have hnat := congrArg (fun k => k (canonAssign P g)) (f.naturality α.op)
    change f.app Δ ((presentedSSet P).map α.op (canonAssign P g)) =
      Y.map α.op (f.app (op (P.dim g)) (canonAssign P g)) at hnat
    rw [hnat, hf g]

end OMA_mo_311332_Proof

theorem OMA.solution : type_of% @OMA.S_mo_311332.main :=
  OMA_mo_311332_Proof.main_proof
