import OMAStatements.S_mo_262877

theorem OMA.solution : type_of% @OMA.S_mo_262877.main := by
  intro R _ _ _ _ K hK 𝒜 h𝒜 ε T hT
  have hsm : ∀ (c : ℂ) (x : R), x ∈ K → c • x ∈ K := fun c x hx => by
    rw [Algebra.smul_def]; exact K.mul_mem_left _ _ hx
  have hDa : ∀ a ∈ 𝒜, (T - star T) * a ∈ K := fun a ha => (hT a ha).2.2
  have haD : ∀ a ∈ 𝒜, a * (T - star T) ∈ K := by
    intro a ha
    have h1 := hK _ (hDa (star a) (h𝒜 a ha))
    have h2 : star ((T - star T) * star a) = -(a * (T - star T)) := by
      rw [star_mul, star_star, star_sub, star_star, mul_sub, mul_sub, neg_sub]
    rw [h2] at h1
    simpa using K.neg_mem h1
  have hS : (1/2:ℂ) • (T + star T) = T - (1/2:ℂ) • (T - star T) := by module
  have hSs : star ((1/2:ℂ) • (T + star T)) = (1/2:ℂ) • (T + star T) := by
    rw [star_smul, star_add, star_star, add_comm]
    congr 1
    simp
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨h1, h2, h3⟩ := hT a ha
    refine ⟨?_, ?_, ?_⟩
    · rw [hS]
      have e : (T - (1/2:ℂ) • (T - star T)) * a - ε a • (a * (T - (1/2:ℂ) • (T - star T))) =
          (T * a - ε a • (a * T)) - (1/2:ℂ) • ((T - star T) * a) +
            (ε a / 2) • (a * (T - star T)) := by
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub]
        module
      rw [e]
      exact K.add_mem (K.sub_mem h1 (hsm _ _ (hDa a ha))) (hsm _ _ (haD a ha))
    · rw [hS]
      have e : ((T - (1/2:ℂ) • (T - star T)) * (T - (1/2:ℂ) • (T - star T)) - 1) * a =
          (T * T - 1) * a - (1/2:ℂ) • (T * ((T - star T) * a))
            - (1/2:ℂ) • ((T - star T) * (T * a - ε a • (a * T)))
            - (ε a / 2) • (((T - star T) * a) * T)
            + (1/4:ℂ) • ((T - star T) * ((T - star T) * a)) := by
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, mul_assoc]
        module
      rw [e]
      refine K.add_mem (K.sub_mem (K.sub_mem (K.sub_mem h2 ?_) ?_) ?_) ?_
      · exact hsm _ _ (K.mul_mem_left _ _ (hDa a ha))
      · exact hsm _ _ (K.mul_mem_left _ _ h1)
      · exact hsm _ _ (K.mul_mem_right _ _ (hDa a ha))
      · exact hsm _ _ (K.mul_mem_left _ _ (hDa a ha))
    · rw [hSs, sub_self, zero_mul]; exact K.zero_mem
  · intro a ha
    have e : (T - (1/2:ℂ) • (T + star T)) * a = (1/2:ℂ) • ((T - star T) * a) := by
      simp only [sub_mul, smul_mul_assoc, add_mul, smul_sub, smul_add]
      module
    rw [e]; exact hsm _ _ (hDa a ha)
  · intro γ hγ hγs hT'
    have hT'' : γ * star T * γ = -star T := by
      have := congrArg star hT'
      simpa [star_mul, hγs, mul_assoc] using this
    simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hT', hT'']
    module
