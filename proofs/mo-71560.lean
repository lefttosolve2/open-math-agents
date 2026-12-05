import OMAStatements.S_mo_71560

open MulOpposite

namespace OMA.S_mo_71560

/-- The regular right action, viewed as a hom out of the opposite group. -/
def rightHom (H : Type) [Group H] : Hᵐᵒᵖ →* Equiv.Perm H :=
  MulAction.toPermHom Hᵐᵒᵖ H

instance pointTangentUnique : Unique PointTangent where
  default := fun x => Fin.elim0 x
  uniq f := by
    funext x
    exact Fin.elim0 x

instance associatedTangentUnique (H : Type) [Group H] :
    Unique (associatedTangent (rightHom H)) where
  default := Quot.mk _ (1, default)
  uniq x := by
    refine Quot.inductionOn x ?_
    intro a
    apply Quot.sound
    refine ⟨a.1⁻¹, ?_, Subsingleton.elim _ _⟩
    simp [rightHom, MulAction.toPermHom, MulAction.toPerm]

abbrev S3 := Equiv.Perm (Fin 3)

def regularStructure : EquivariantPointStructure S3 S3 S3 where
  left := MulAction.toPermHom S3 S3
  right := rightHom S3
  torsor := by
    constructor
    · exact ⟨1⟩
    · intro p q
      refine ⟨p⁻¹ * q, ?_, ?_⟩
      · simp [rightHom, MulAction.toPermHom, MulAction.toPerm]
      · intro h hh
        have hh' : p * h = q := by
          simpa [rightHom, MulAction.toPermHom, MulAction.toPerm] using hh
        calc
          h = p⁻¹ * (p * h) := by simp
          _ = p⁻¹ * q := by rw [hh']
  commutes := by
    intro g h p
    simp [rightHom, MulAction.toPermHom, MulAction.toPerm, mul_assoc]
  tangentIso := Equiv.ofUnique _ _
  tangentEquivariant := by
    intro g p v
    exact Subsingleton.elim _ _

def trans12 : S3 := Equiv.swap (0 : Fin 3) 1
def trans23 : S3 := Equiv.swap (1 : Fin 3) 2

theorem transpositions_do_not_commute : trans12 * trans23 ≠ trans23 * trans12 := by
  decide

end OMA.S_mo_71560

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_71560.main) := by
  intro h
  obtain ⟨ρ, hρ⟩ := h OMA.S_mo_71560.S3 OMA.S_mo_71560.S3 OMA.S_mo_71560.S3
    OMA.S_mo_71560.regularStructure
  have h12 : OMA.S_mo_71560.trans12 = (ρ OMA.S_mo_71560.trans12 : OMA.S_mo_71560.S3) := by
    simpa [OMA.S_mo_71560.regularStructure, OMA.S_mo_71560.rightHom,
      MulAction.toPermHom, MulAction.toPerm] using
      hρ OMA.S_mo_71560.trans12 1
  have hcomm : OMA.S_mo_71560.trans12 * OMA.S_mo_71560.trans23 =
      OMA.S_mo_71560.trans23 * OMA.S_mo_71560.trans12 := by
    rw [h12]
    exact (Subgroup.mem_center_iff.mp (ρ OMA.S_mo_71560.trans12).property
      OMA.S_mo_71560.trans23).symm
  exact OMA.S_mo_71560.transpositions_do_not_commute hcomm
