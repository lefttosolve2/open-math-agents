import OMAStatements.S_mo_466495
import Mathlib
open CategoryTheory Opposite OMA.S_mo_466495

theorem OMA.solution : type_of% @OMA.S_mo_466495.main := by
  intro C D _ _ W F L π
  let t := universalMap W F L π
  have ht (X : D) (α : W ⟶ homDiagram F X) (f : X ⟶ L) : t.app (op X) f = α ↔ ∀ c w, f ≫ π.app c w = α.app c w :=
    ⟨fun h c w => congrArg (fun β => β.app c w) h, fun h => by change (show W ⟶ homDiagram F X from t.app (op X) f) = α; ext c w; exact h c w⟩
  have : (∀ X (α : W ⟶ homDiagram F X), ∃! f : X ⟶ L, ∀ c w, f ≫ π.app c w = α.app c w) ↔ IsIso t := by
    rw [NatTrans.isIso_iff_isIso_app]
    simp only [isIso_iff_bijective, Function.bijective_iff_existsUnique, ← ht]
    exact ⟨fun h X => h X.unop, fun h X => h (op X)⟩
  rw [this]
  exact ⟨fun _ => ⟨asIso t, rfl⟩, fun ⟨e, he⟩ => by rw [show t = e.hom from he.symm]; infer_instance⟩
