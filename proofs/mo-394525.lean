import OMAStatements.S_mo_394525
import Mathlib

namespace OMA.S_mo_394525

private theorem p_main :
    ∀ (X G K : Type) [Group G] [Group K] [MulAction G X]
      [MulAction K (Quotient (MulAction.orbitRel G X))],
      ∃ H : Subgroup (Equiv.Perm X), ∀ x y : X,
        (∃ h : H, (h : Equiv.Perm X) • x = y) ↔
        Quotient.mk (MulAction.orbitRel K (Quotient (MulAction.orbitRel G X)))
            (Quotient.mk (MulAction.orbitRel G X) x) =
          Quotient.mk (MulAction.orbitRel K (Quotient (MulAction.orbitRel G X)))
            (Quotient.mk (MulAction.orbitRel G X) y) := by
  intro X G K _ _ _ _
  classical
  let f : X → Quotient (MulAction.orbitRel K (Quotient (MulAction.orbitRel G X))) :=
    fun x => Quotient.mk (MulAction.orbitRel K (Quotient (MulAction.orbitRel G X)))
      (Quotient.mk (MulAction.orbitRel G X) x)
  let H : Subgroup (Equiv.Perm X) :=
    { carrier := {σ : Equiv.Perm X | ∀ z : X, f (σ z) = f z}
      mul_mem' := fun {σ τ} hσ hτ z => by
        change f (σ (τ z)) = f z
        rw [hσ (τ z), hτ z]
      one_mem' := fun z => rfl
      inv_mem' := fun {σ} hσ z => by
        have h := hσ (σ⁻¹ z)
        simpa using h.symm }
  refine ⟨H, fun x y => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨σ, hσ⟩, hxy⟩
    have hx : f (σ x) = f x := hσ x
    have hval : σ x = y := hxy
    rw [hval] at hx
    exact hx.symm
  · intro hxy
    refine ⟨⟨Equiv.swap x y, fun z => ?_⟩, Equiv.swap_apply_left x y⟩
    by_cases hzx : z = x
    · subst hzx
      rw [Equiv.swap_apply_left]
      exact hxy.symm
    · by_cases hzy : z = y
      · subst hzy
        rw [Equiv.swap_apply_right]
        exact hxy
      · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]

end OMA.S_mo_394525

theorem OMA.solution : type_of% @OMA.S_mo_394525.main := OMA.S_mo_394525.p_main
