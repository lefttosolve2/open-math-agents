import OMAStatements.S_mo_392724
import Mathlib
open OMA.S_mo_392724

theorem OMA.solution : type_of% @OMA.S_mo_392724.main := by
  intro V E _ _ s t
  refine ⟨fun a b => ?_, ?_⟩
  · rw [eq_comm, Submodule.Quotient.eq]
    exact exists_congr fun g => by simp [shear, funext_iff, cob]; exact forall_congr' fun e => by constructor <;> intro <;> linarith
  let e : LinearMap.ker (cob s t) ≃ₗ[ℚ] (Components s t → ℚ) :=
    { toFun f := Quot.lift f.1 fun x y ⟨e, hx, hy⟩ => hx ▸ hy ▸ (sub_eq_zero.1 (congrFun f.2 e)).symm
      invFun f := ⟨fun v => f (Quot.mk _ v), funext fun e => sub_eq_zero.2 (congrArg f (Quot.sound ⟨e, rfl, rfl⟩)).symm⟩
      left_inv _ := rfl
      right_inv f := funext fun q => by induction q using Quot.ind; rfl
      map_add' f g := funext fun q => by induction q using Quot.ind; rfl
      map_smul' r f := funext fun q => by induction q using Quot.ind; rfl }
  have := Fintype.ofFinite (Components s t)
  have h := e.finrank_eq
  have a := LinearMap.finrank_range_add_finrank_ker (cob s t)
  have b := Submodule.finrank_quotient_add_finrank (LinearMap.range (cob s t))
  rw [Nat.card_eq_fintype_card]
  simp only [Module.finrank_pi] at h a b
  unfold HOne
  omega
