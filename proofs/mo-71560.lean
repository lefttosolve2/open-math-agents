import OMAStatements.S_mo_71560
open OMA.S_mo_71560
namespace OMAAux_S_mo_71560

theorem main_aux : ¬ (∀ (G H P : Type) [Group G] [Group H] [Finite G] [Finite H] [Finite P]
    (s : EquivariantPointStructure G H P),
    ∃ ρ : G →* Subgroup.center H, ∀ g p,
      s.left g p = s.right (MulOpposite.op (ρ g : H)) p) := by
  intro h
  let H := Equiv.Perm (Fin 3)
  let left : H →* Equiv.Perm H := MulAction.toPermHom H H
  let right : Hᵐᵒᵖ →* Equiv.Perm H := MulAction.toPermHom Hᵐᵒᵖ H
  have hr : ∀ a p : H, right (MulOpposite.op a) p = p * a := fun a p => rfl
  have hq : ∀ x y : H × PointTangent,
      (Quot.mk _ x : associatedTangent right) = Quot.mk _ y := by
    intro x y
    apply Quot.sound
    refine ⟨x.1⁻¹ * y.1, ?_, Subsingleton.elim _ _⟩
    rw [hr, mul_inv_cancel_left]
  let e : associatedTangent right ≃ PointTangent :=
    { toFun := fun _ => 0
      invFun := fun _ => Quot.mk _ (1, 0)
      left_inv := by
        intro z
        induction z using Quot.ind with
        | mk x => exact hq _ x
      right_inv := fun v => Subsingleton.elim _ _ }
  let s : EquivariantPointStructure H H H :=
    { left := left
      right := right
      torsor := ⟨⟨1⟩, fun p q => ⟨p⁻¹ * q, by
        show right (MulOpposite.op (p⁻¹ * q)) p = q
        rw [hr, mul_inv_cancel_left], fun a ha => by
        change right (MulOpposite.op a) p = q at ha
        rw [hr] at ha
        rw [← ha, inv_mul_cancel_left]⟩⟩
      commutes := fun g a p => by
        show g * (p * a) = (g * p) * a
        rw [mul_assoc]
      tangentIso := e
      tangentEquivariant := fun _ _ _ => rfl }
  obtain ⟨ρ, hρ⟩ := h H H H s
  have key : ∀ g : H, g ∈ Subgroup.center H := by
    intro g
    have h1 := hρ g 1
    have h2 : g * 1 = 1 * (ρ g : H) := h1
    rw [mul_one, one_mul] at h2
    rw [h2]
    exact (ρ g).2
  have := Subgroup.mem_center_iff.mp (key (Equiv.swap 0 1)) (Equiv.swap 1 2)
  exact absurd this (by decide)
end OMAAux_S_mo_71560

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_71560.main) := by exact @OMAAux_S_mo_71560.main_aux
