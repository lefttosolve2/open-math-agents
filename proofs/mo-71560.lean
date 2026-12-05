import OMAStatements.S_mo_71560
import Mathlib

/-!
The statement is false. Take G = H = P = Perm (Fin 3), with G acting by left multiplication and
H acting by right multiplication. This is a torsor, the two actions commute, and the tangent data
is vacuous: PointTangent = (Fin 0 → ℝ) has one element and the associated quotient is a single
point. If ρ existed, evaluating at p = 1 would give (ρ g : H) = g, so every g would be central,
which fails for two non-commuting transpositions.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_71560.main) := by
  intro hmain
  let left : Equiv.Perm (Fin 3) →* Equiv.Perm (Equiv.Perm (Fin 3)) :=
    MulAction.toPermHom (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))
  let right : (Equiv.Perm (Fin 3))ᵐᵒᵖ →* Equiv.Perm (Equiv.Perm (Fin 3)) :=
    MulAction.toPermHom (Equiv.Perm (Fin 3))ᵐᵒᵖ (Equiv.Perm (Fin 3))
  have hleft : ∀ g p : Equiv.Perm (Fin 3), left g p = g * p := fun _ _ => rfl
  have hright : ∀ h p : Equiv.Perm (Fin 3), right (MulOpposite.op h) p = p * h :=
    fun _ _ => rfl
  have htors : Nonempty (Equiv.Perm (Fin 3)) ∧ ∀ p q : Equiv.Perm (Fin 3),
      ∃! h : Equiv.Perm (Fin 3), right (MulOpposite.op h) p = q := by
    refine ⟨⟨1⟩, fun p q => ⟨p⁻¹ * q, ?_, ?_⟩⟩
    · exact (mul_inv_cancel_left p q : p * (p⁻¹ * q) = q)
    · intro y hy
      rw [hright] at hy
      rw [← hy, inv_mul_cancel_left]
  have hcomm : ∀ (g h p : Equiv.Perm (Fin 3)), left g (right (MulOpposite.op h) p) =
      right (MulOpposite.op h) (left g p) := by
    intro g h p
    simp only [hleft, hright, mul_assoc]
  let v0 : OMA.S_mo_71560.PointTangent := fun i => i.elim0
  have hall : ∀ x : OMA.S_mo_71560.associatedTangent right,
      x = Quot.mk _ ((1 : Equiv.Perm (Fin 3)), v0) := by
    intro x
    refine Quot.inductionOn x (fun a => ?_)
    apply Quot.sound
    refine ⟨a.1⁻¹, ?_, funext fun i => i.elim0⟩
    show a.1 * a.1⁻¹ = 1
    exact mul_inv_cancel a.1
  let e : OMA.S_mo_71560.associatedTangent right ≃ OMA.S_mo_71560.PointTangent :=
    { toFun := fun _ => v0
      invFun := fun _ => Quot.mk _ ((1 : Equiv.Perm (Fin 3)), v0)
      left_inv := fun x => (hall x).symm
      right_inv := fun _ => funext fun i => i.elim0 }
  let s : OMA.S_mo_71560.EquivariantPointStructure (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))
      (Equiv.Perm (Fin 3)) :=
    { left := left
      right := right
      torsor := htors
      commutes := hcomm
      tangentIso := e
      tangentEquivariant := fun _ _ _ => rfl }
  obtain ⟨ρ, hρ⟩ := hmain _ _ _ s
  have key : ∀ g : Equiv.Perm (Fin 3), g ∈ Subgroup.center (Equiv.Perm (Fin 3)) := by
    intro g
    have h1 := hρ g 1
    have hg : ((ρ g : Subgroup.center (Equiv.Perm (Fin 3))) : Equiv.Perm (Fin 3)) = g := by
      change g * 1 = 1 * ((ρ g : Subgroup.center (Equiv.Perm (Fin 3))) : Equiv.Perm (Fin 3))
        at h1
      rw [mul_one, one_mul] at h1
      exact h1.symm
    rw [← hg]
    exact (ρ g).2
  have hc := Subgroup.mem_center_iff.mp (key (Equiv.swap 0 1)) (Equiv.swap 1 2)
  have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) hc
  exact absurd h0 (by decide)
