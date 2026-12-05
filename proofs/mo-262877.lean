import OMAStatements.S_mo_262877
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_262877.main := by
  intro R _ _ _ _ K hK 𝒜 h𝒜 ε T hT
  -- scalar closure of the ideal
  have hsm : ∀ (c : ℂ) (x : R), x ∈ K → c • x ∈ K := by
    intro c x hx
    rw [Algebra.smul_def]
    exact K.mul_mem_left _ _ hx
  -- D := (1/2) (T - T*), so that S = T - D
  obtain ⟨D, hD⟩ : ∃ D : R, D = (1 / 2 : ℂ) • (T - star T) := ⟨_, rfl⟩
  have hS : (1 / 2 : ℂ) • (T + star T) = T - D := by
    rw [hD]
    module
  have hDa : ∀ a ∈ 𝒜, D * a ∈ K := by
    intro a ha
    rw [hD, smul_mul_assoc]
    exact hsm _ _ (hT a ha).2.2
  have haD : ∀ a ∈ 𝒜, a * D ∈ K := by
    intro a ha
    have h := hK _ (hT (star a) (h𝒜 a ha)).2.2
    rw [star_mul, star_star, star_sub, star_star] at h
    have e : a * D = (-(1 / 2) : ℂ) • (a * (star T - T)) := by
      rw [hD]
      simp only [mul_smul_comm, mul_sub, smul_sub]
      module
    rw [e]
    exact hsm _ _ h
  have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by
    simp
  have hSstar : star ((1 / 2 : ℂ) • (T + star T)) = (1 / 2 : ℂ) • (T + star T) := by
    rw [star_smul, star_add, star_star, hhalf, add_comm]
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨h1, h2, h3⟩ := hT a ha
    have hD1 := hDa a ha
    have hD2 := haD a ha
    refine ⟨?_, ?_, ?_⟩
    · have e : (1 / 2 : ℂ) • (T + star T) * a - ε a • (a * ((1 / 2 : ℂ) • (T + star T)))
          = (T * a - ε a • (a * T)) - D * a + ε a • (a * D) := by
        rw [hS]
        simp only [mul_sub, sub_mul, smul_sub]
        abel
      rw [e]
      exact K.add_mem (K.sub_mem h1 hD1) (hsm _ _ hD2)
    · have e : ((1 / 2 : ℂ) • (T + star T) * ((1 / 2 : ℂ) • (T + star T)) - 1) * a
          = (T * T - 1) * a - T * (D * a)
            - (D * (T * a - ε a • (a * T)) + ε a • ((D * a) * T)) + D * (D * a) := by
        rw [hS]
        simp only [mul_sub, sub_mul, mul_assoc, one_mul, mul_smul_comm]
        abel
      rw [e]
      refine K.add_mem (K.sub_mem (K.sub_mem h2 (K.mul_mem_left _ _ hD1)) (K.add_mem ?_ ?_))
        (K.mul_mem_left _ _ hD1)
      · exact K.mul_mem_left _ _ h1
      · exact hsm _ _ (K.mul_mem_right _ _ hD1)
    · rw [hSstar, sub_self, zero_mul]
      exact K.zero_mem
  · intro a ha
    have e : (T - (1 / 2 : ℂ) • (T + star T)) * a = D * a := by
      rw [hS, sub_sub_cancel]
    rw [e]
    exact hDa a ha
  · intro γ hγ hγs hγT
    have h2 : γ * (star T * γ) = -star T := by
      have h := congrArg star hγT
      rwa [star_mul, star_mul, hγs, star_neg] at h
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hγT, mul_assoc γ (star T) γ, h2,
      ← neg_add, smul_neg]
