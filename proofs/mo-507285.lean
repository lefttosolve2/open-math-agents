import OMAStatements.S_mo_507285
import Mathlib

-- Credit: @Oceanswave

/-!
# Additive Yoneda embedding and projectivity of representables (MO 507285)

For a small preadditive category `C`, the additive Yoneda embedding
`E : C ⥤ Cᵒᵖ ⥤ AddCommGrpCat.{0}` sends `X` to `Y ↦ (Y.unop ⟶ X)`.
It is full, faithful, lands in additive presheaves, and every `E.obj X`
lifts against pointwise surjections between additive presheaves.
-/

open CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_507285.main := by
  intro C _ _
  let E : C ⥤ Cᵒᵖ ⥤ AddCommGrpCat.{0} :=
    { obj := fun X =>
        { obj := fun Y => AddCommGrpCat.of (Y.unop ⟶ X)
          map := fun u => AddCommGrpCat.ofHom
            (AddMonoidHom.mk' (fun f => u.unop ≫ f) fun _ _ => Preadditive.comp_add _ _ _ _ _ _)
          map_id := fun _ => AddCommGrpCat.ext fun _ => Category.id_comp _
          map_comp := fun _ _ => AddCommGrpCat.ext fun _ => Category.assoc _ _ _ }
      map := fun f =>
        { app := fun _ => AddCommGrpCat.ofHom
            (AddMonoidHom.mk' (fun g => g ≫ f) fun _ _ => Preadditive.add_comp _ _ _ _ _ _)
          naturality := fun _ _ _ => AddCommGrpCat.ext fun _ => Category.assoc _ _ _ }
      map_id := fun _ =>
        NatTrans.ext (funext fun _ => AddCommGrpCat.ext fun _ => Category.comp_id _)
      map_comp := fun _ _ =>
        NatTrans.ext (funext fun _ => AddCommGrpCat.ext fun _ => (Category.assoc _ _ _).symm) }
  refine ⟨E, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun {X Y} t => ⟨t.app (op X) (𝟙 X), ?_⟩⟩
    refine NatTrans.ext (funext fun Z => AddCommGrpCat.ext fun (u : Z.unop ⟶ X) => ?_)
    have hnat := congrArg (fun φ : (E.obj X).obj (op X) ⟶ (E.obj Y).obj Z => φ (𝟙 X))
      (t.naturality u.op)
    change t.app Z (u ≫ 𝟙 X) = u ≫ t.app (op X) (𝟙 X) at hnat
    rw [Category.comp_id] at hnat
    exact hnat.symm
  · refine ⟨fun {X Y} {f g} hfg => ?_⟩
    have h1 := congrArg (fun (t : E.obj X ⟶ E.obj Y) => t.app (op X) (𝟙 X)) hfg
    change 𝟙 X ≫ f = 𝟙 X ≫ g at h1
    simpa only [Category.id_comp] using h1
  · intro X
    refine ⟨fun {Y Z} {u v} => AddCommGrpCat.ext fun (f : Y.unop ⟶ X) => ?_⟩
    exact Preadditive.add_comp Z.unop Y.unop X u.unop v.unop f
  · intro X F G _ _ e he h
    obtain ⟨x, hx⟩ := he (op X) (h.app (op X) (𝟙 X))
    refine ⟨{
      app := fun Y => AddCommGrpCat.ofHom
        (AddMonoidHom.mk' (fun f : Y.unop ⟶ X => F.map f.op x) fun f₁ f₂ => by
          change F.map (f₁.op + f₂.op) x = F.map f₁.op x + F.map f₂.op x
          rw [F.map_add]
          rfl)
      naturality := fun Y Z u => AddCommGrpCat.ext fun (f : Y.unop ⟶ X) => by
        change F.map (f.op ≫ u) x = F.map u (F.map f.op x)
        rw [F.map_comp]
        rfl }, ?_⟩
    refine NatTrans.ext (funext fun Y => AddCommGrpCat.ext fun (f : Y.unop ⟶ X) => ?_)
    have he_nat := congrArg (fun φ : F.obj (op X) ⟶ G.obj Y => φ x) (e.naturality f.op)
    change e.app Y (F.map f.op x) = G.map f.op (e.app (op X) x) at he_nat
    have hh_nat := congrArg (fun φ : (E.obj X).obj (op X) ⟶ G.obj Y => φ (𝟙 X))
      (h.naturality f.op)
    change h.app Y (f ≫ 𝟙 X) = G.map f.op (h.app (op X) (𝟙 X)) at hh_nat
    rw [Category.comp_id] at hh_nat
    change e.app Y (F.map f.op x) = h.app Y f
    rw [he_nat, hx, ← hh_nat]
