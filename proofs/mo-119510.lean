import OMAStatements.S_mo_119510
import Mathlib

-- Problem: mo-119510
-- Upstream: https://mathoverflow.net/questions/119510
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_119510

theorem independence {A B : Type} [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B]
    (i d : A →ₗ[ℤ] B) (a₁ a₂ : A ≃ₗ[ℤ] ℤ) (b₁ b₂ : B ≃ₗ[ℤ] ℤ)
    (h₁ : ∀ c, b₁ (i c) = a₁ c) (h₂ : ∀ c, b₂ (i c) = a₂ c) :
    b₁ (d (a₁.symm 1)) = b₂ (d (a₂.symm 1)) := by
  let k := a₂ (a₁.symm 1)
  have hk : k ≠ 0 := by
    intro h
    have h' : a₁.symm 1 = 0 := a₂.injective (h.trans a₂.map_zero.symm)
    have := congrArg a₁ h'
    simp at this
  have ha : a₁.symm 1 = k • a₂.symm 1 := by
    apply a₂.injective
    simp [k]
  have hb : b₂ (b₁.symm 1) = k := by
    have hx : i (a₁.symm 1) = b₁.symm 1 := by
      apply b₁.injective
      simp [h₁]
    rw [← hx, h₂]
  let v := b₁ (d (a₁.symm 1))
  have hv : d (a₁.symm 1) = v • b₁.symm 1 := by
    apply b₁.injective
    simp [v]
  have hmul : k * b₂ (d (a₂.symm 1)) = v * k := by
    calc
      k * b₂ (d (a₂.symm 1)) = b₂ (d (k • a₂.symm 1)) := by simp
      _ = b₂ (d (a₁.symm 1)) := by rw [← ha]
      _ = b₂ (v • b₁.symm 1) := by rw [hv]
      _ = v * k := by simp [hb]
  change v = _
  rw [mul_comm v k] at hmul
  exact (mul_left_cancel₀ hk hmul).symm

end OMA.Aux_mo_119510

theorem OMA.solution : type_of% @OMA.S_mo_119510.main := by
  intro n U origin_mem f smooth fixedPoints first second
  unfold OMA.S_mo_119510.localIntersectionNumber
  apply OMA.Aux_mo_119510.independence (OMA.S_mo_119510.inclusionOnLocalHomology U origin_mem).hom
  · exact first.compatible
  · exact second.compatible
