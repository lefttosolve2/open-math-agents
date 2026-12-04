import OMAStatements.S_mo_460268

open SemidirectProduct OMA.S_mo_460268 in
theorem OMA.solution : type_of% @OMA.S_mo_460268.main := by
  intro k G V _ _ _ _ ρ g φ D
  have hD : ∀ v, D v = ρ g v - v := fun v => rfl
  refine ⟨fun v => ?_, ?_, fun v => ?_⟩
  · rw [commutatorElement_def, ← map_inv, ← inl_aut, ← map_inv, ← map_mul]
    congr 1
    show Multiplicative.ofAdd (ρ g v) * (Multiplicative.ofAdd v)⁻¹ = Multiplicative.ofAdd (ρ g v - v)
    rw [← ofAdd_neg, ← ofAdd_add, sub_eq_add_neg]
  · have : (Set.range fun v : V => ρ g v - v) = (LinearMap.range D : Set V) := by
      rw [LinearMap.coe_range]; rfl
    rw [this, Submodule.span_eq]
  · rw [Submodule.Quotient.eq]
    exact ⟨v, hD v⟩
