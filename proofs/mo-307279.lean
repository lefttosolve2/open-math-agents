import OMAStatements.S_mo_307279

theorem OMA.solution : type_of% @OMA.S_mo_307279.main := by
  intro G V _ _ _ _ _ ρ
  let P : V →ₗ[ℂ] V := (⅟(Fintype.card G : ℂ)) • ∑ g : G, ρ g
  refine ⟨P, ?_, ?_⟩
  · intro v
    rw [Representation.mem_invariants]
    intro h
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
    change ρ h (ρ g v) = ρ (h * g) v
    rw [map_mul, Module.End.mul_apply]
  · intro v hv
    rw [Representation.mem_invariants] at hv
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply]
    have hsum : ∑ g : G, ρ g v = ∑ _g : G, v :=
      Finset.sum_congr rfl fun g _ => hv g
    rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, invOf_mul_self, one_smul]
