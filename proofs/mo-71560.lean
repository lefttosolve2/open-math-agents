import OMAStatements.S_mo_71560
import Mathlib

namespace OMA.D_mo_71560

open OMA.S_mo_71560

/-- The symmetric group on three letters. -/
abbrev S := Equiv.Perm (Fin 3)

/-- Left multiplication action of S on itself. -/
def leftHom : S →* Equiv.Perm S where
  toFun g := Equiv.mulLeft g
  map_one' := Equiv.ext fun p => by simp
  map_mul' := fun x y => Equiv.ext fun p => by simp

/-- Right multiplication action of S on itself. -/
def rightHom : Sᵐᵒᵖ →* Equiv.Perm S where
  toFun x := Equiv.mulRight x.unop
  map_one' := Equiv.ext fun p => by simp
  map_mul' := fun x y => Equiv.ext fun p => by simp [mul_assoc]

theorem leftHom_apply (g p : S) : leftHom g p = g * p := rfl

theorem rightHom_apply (h p : S) : rightHom (MulOpposite.op h) p = p * h := rfl

/-- S acting on itself on the left, with S as a right torsor over itself. -/
def struct : EquivariantPointStructure S S S where
  left := leftHom
  right := rightHom
  torsor := by
    refine ⟨⟨1⟩, fun p q => ⟨p⁻¹ * q, ?_, ?_⟩⟩
    · change p * (p⁻¹ * q) = q
      exact mul_inv_cancel_left p q
    · intro h hh
      have hh' : p * h = q := hh
      exact eq_inv_mul_of_mul_eq hh'
  commutes := by
    intro g h p
    simp [leftHom_apply, rightHom_apply, mul_assoc]
  tangentIso :=
    { toFun := fun _ => default
      invFun := fun _ => Quot.mk _ (1, default)
      left_inv := by
        intro x
        induction x using Quot.ind with
        | _ a =>
          obtain ⟨p, v⟩ := a
          apply Quot.sound
          exact ⟨p, by simp [rightHom_apply], Subsingleton.elim _ _⟩
      right_inv := fun _ => Subsingleton.elim _ _ }
  tangentEquivariant := fun _ _ _ => Subsingleton.elim _ _

theorem swaps_ne :
    Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 ≠
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 := by
  decide

end OMA.D_mo_71560

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_71560.main) := by
  intro hmain
  obtain ⟨ρ, hρ⟩ := hmain OMA.D_mo_71560.S OMA.D_mo_71560.S OMA.D_mo_71560.S
    OMA.D_mo_71560.struct
  have h2 : (Equiv.swap (0 : Fin 3) 1 : OMA.D_mo_71560.S) =
      (ρ (Equiv.swap (0 : Fin 3) 1) : OMA.D_mo_71560.S) := by
    have h1 := hρ (Equiv.swap (0 : Fin 3) 1) 1
    change Equiv.swap (0 : Fin 3) 1 * 1 = 1 * _ at h1
    simpa using h1
  have h3 : Equiv.swap (0 : Fin 3) 1 ∈ Subgroup.center OMA.D_mo_71560.S := by
    rw [h2]
    exact (ρ _).2
  rw [Subgroup.mem_center_iff] at h3
  exact OMA.D_mo_71560.swaps_ne (h3 (Equiv.swap (1 : Fin 3) 2))
