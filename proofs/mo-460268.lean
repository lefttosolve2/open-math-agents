import OMAStatements.S_mo_460268

open SemidirectProduct OMA.S_mo_460268
open scoped commutatorElement

theorem OMA.solution : type_of% @OMA.S_mo_460268.main := by
  intro k G V _ _ _ _ ρ g
  let D : V →ₗ[k] V := (ρ g).toLinearMap - LinearMap.id
  refine ⟨?_, ?_, ?_⟩
  · intro v
    rw [commutatorElement_def, ← map_inv inr, ← inl_aut, ← map_inv inl, ← map_mul]
    have hv : ((action ρ) g) (Multiplicative.ofAdd v) * (Multiplicative.ofAdd v)⁻¹ =
        Multiplicative.ofAdd (ρ g v - v) := by
      change (ρ g v + -v) = ρ g v - v
      rw [sub_eq_add_neg]
    rw [hv]
  · exact Submodule.span_eq (LinearMap.range D)
  · intro v
    apply (Submodule.Quotient.eq D.range).mpr
    exact ⟨v, rfl⟩
