import OMAStatements.S_mo_71560
import Mathlib


abbrev S3 := Equiv.Perm (Fin 3)

noncomputable def leftS : S3 →* Equiv.Perm S3 := MulAction.toPermHom S3 S3
noncomputable def rightS : S3ᵐᵒᵖ →* Equiv.Perm S3 := MulAction.toPermHom S3ᵐᵒᵖ S3

theorem leftS_apply (g p : S3) : leftS g p = g * p := rfl
theorem rightS_apply (h p : S3) : rightS (MulOpposite.op h) p = p * h := rfl

instance uniqAT : Unique (OMA.S_mo_71560.associatedTangent rightS) where
  default := Quot.mk _ (1, fun i => Fin.elim0 i)
  uniq := by
    intro a
    induction a using Quot.ind with
    | mk a =>
      apply Quot.sound
      refine ⟨a.1⁻¹, ?_, ?_⟩
      · rw [rightS_apply]; simp
      · funext i; exact Fin.elim0 i

noncomputable def structS : OMA.S_mo_71560.EquivariantPointStructure S3 S3 S3 where
  left := leftS
  right := rightS
  torsor := ⟨⟨1⟩, fun p q => ⟨p⁻¹ * q, by show rightS (MulOpposite.op (p⁻¹ * q)) p = q; rw [rightS_apply]; group, by
    intro h hh
    rw [rightS_apply] at hh
    rw [← hh]; group⟩⟩
  commutes := by
    intro g h p
    rw [leftS_apply, rightS_apply, rightS_apply, leftS_apply, mul_assoc]
  tangentIso := Equiv.ofUnique _ _
  tangentEquivariant := by
    intro g p v
    exact Subsingleton.elim _ _

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_71560.main) := by
  intro H
  obtain ⟨ρ, hρ⟩ := H S3 S3 S3 structS
  have hc : ∀ g p : S3, g * p = p * g := by
    intro g p
    have h1 := hρ g 1
    have h2 := hρ g p
    change leftS g 1 = rightS (MulOpposite.op (ρ g : S3)) 1 at h1
    change leftS g p = rightS (MulOpposite.op (ρ g : S3)) p at h2
    rw [leftS_apply, rightS_apply, mul_one, one_mul] at h1
    rw [leftS_apply, rightS_apply, ← h1] at h2
    exact h2
  have := hc (Equiv.swap 0 1) (Equiv.swap 1 2)
  revert this
  decide
