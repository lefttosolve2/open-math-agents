import OMAStatements.S_mo_319950

theorem OMA.solution : type_of% @OMA.S_mo_319950.main := by
  intro K L _ _ _ _ _ _ _ _ ψ ν f x
  simp only [OMA.S_mo_319950.j]
  set N : Lˣ →* Kˣ := Units.map (Algebra.norm K) with hN
  have hR : ∀ t : Lˣ, (∑ u : Kˣ, (if N t = N x * u then ψ (Algebra.trace K L (t : L)) * (ν t : ℂ) else 0) * f u) = ψ (Algebra.trace K L (t : L)) * (ν t : ℂ) * f ((N x)⁻¹ * N t) := by
    intro t
    rw [Finset.sum_eq_single ((N x)⁻¹ * N t)]
    · simp
    · intro b _ hb
      rw [if_neg]
      · simp
      intro h; apply hb; rw [h]; group
    · simp
  have hL : (∑ y : Lˣ, ψ (Algebra.trace K L ((x : L) * y)) * (ν y : ℂ) * f (N y)) = (ν x : ℂ)⁻¹ * ∑ t : Lˣ, ψ (Algebra.trace K L (t : L)) * (ν t : ℂ) * f ((N x)⁻¹ * N t) := by
    rw [← Equiv.sum_comp (Equiv.mulLeft x⁻¹), Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Equiv.coe_mulLeft, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    rw [mul_inv_cancel_left₀ (Units.ne_zero x)]
    ring
  rw [hL]
  trans ((Fintype.card K : ℂ)⁻¹ * (ν x : ℂ)⁻¹) * ∑ t : Lˣ, ∑ u : Kˣ, (if N t = N x * u then ψ (Algebra.trace K L (t : L)) * (ν t : ℂ) else 0) * f u
  · simp_rw [hR]; ring
  · rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
