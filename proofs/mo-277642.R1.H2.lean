import OMAReductions.R_mo_277642_R1

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)

private theorem integers_jacobson : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hP
  by_cases h : P = ⊥
  · subst P
    apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    rcases Int.isUnit_iff.mp (Ideal.mem_jacobson_bot.mp hx x) with h | h
    · exact mul_self_eq_zero.mp (by omega)
    · nlinarith [sq_nonneg x]
  · have := hP.isMaximal h
    exact Ideal.jacobson_eq_self_of_isMaximal

private theorem finite_field_of_finite_type (K : Type) [Field K] [Algebra.FiniteType ℤ K] :
    Finite K := by
  have := integers_jacobson
  have := finite_of_finite_type_of_isJacobsonRing ℤ K
  -- Integrality would force ℤ itself to be a field if its map to K were injective.
  have hn : ¬ Function.Injective (algebraMap ℤ K) :=
    fun hi => Int.not_isField (isField_of_isIntegral_of_isField hi (Field.toIsField K))
  simp only [Function.Injective, not_forall] at hn
  obtain ⟨a, b, hab, hne⟩ := hn
  have hz : algebraMap ℤ K (a - b) = 0 := by rw [map_sub, hab, sub_self]
  apply Module.finite_of_fg_torsion
  intro x
  refine ⟨⟨a - b, mem_nonZeroDivisors_iff_ne_zero.mpr (sub_ne_zero.mpr hne)⟩, ?_⟩
  change (a - b) • x = 0
  rw [Algebra.smul_def, hz, zero_mul]

theorem OMA.solution : OMA.R_mo_277642_R1.H2 := by
  intro D _ _ hf
  have := finite_field_of_finite_type (Subring.center D)
  exact Module.finite_of_finite (Subring.center D)
