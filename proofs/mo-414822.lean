import OMAStatements.S_mo_414822
import Mathlib
-- Credit: @pankajarm

open CategoryTheory CategoryTheory.Limits Opposite in
theorem OMA.S_mo_414822.solAux.{u, v, w, z} {C : Type u} [Category.{v} C] {I : Type w}
    (K : I → C) [HasProduct K] (H : Cᵒᵖ ⥤ Type z) :
    ∃ e : OMA.S_mo_414822.Operation K H ≃ H.obj (op (∏ᶜ K)),
      (∀ t, e t = t.val _ (Pi.π K)) ∧
      ∀ c X (a : (i : I) → X ⟶ K i), (e.symm c).val X a = H.map (Pi.lift a).op c := by
  refine ⟨{ toFun := fun t => t.val _ (Pi.π K)
            invFun := fun c => ⟨fun X a => H.map (Pi.lift a).op c, ?_⟩
            left_inv := ?_
            right_inv := ?_ }, fun _ => rfl, fun _ _ _ => rfl⟩
  · intro X Y f a
    have hl : Pi.lift (fun i => f ≫ a i) = f ≫ Pi.lift a := by ext; simp
    show H.map (Pi.lift fun i => f ≫ a i).op c = H.map f.op (H.map (Pi.lift a).op c)
    rw [hl, op_comp, Functor.map_comp]
    rfl
  · intro t
    apply Subtype.ext
    funext X a
    have h := t.2 X _ (Pi.lift a) (Pi.π K)
    simp only [limit.lift_π, Fan.mk_π_app] at h
    exact h.symm
  · intro c
    simp only
    have : Pi.lift (Pi.π K) = 𝟙 (∏ᶜ K) := by ext; simp
    rw [this]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_414822.main := by
  intro C _ I K _ H
  exact OMA.S_mo_414822.solAux K H
