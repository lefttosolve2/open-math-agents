import OMAStatements.S_mo_262877
import Mathlib

open OMA.S_mo_262877

theorem OMA.solution : type_of% @OMA.S_mo_262877.main := by
  intro R _ _ _ _ K hK 𝒜 h𝒜 ε T hT
  have hsm : ∀ (c : ℂ) (x : R), x ∈ K → c • x ∈ K := by
    intro c x hx
    rw [Algebra.smul_def]
    exact K.mul_mem_left _ _ hx
  have hD : ∀ a ∈ 𝒜, (T - star T) * a ∈ K := fun a ha => (hT a ha).2.2
  have hD' : ∀ a ∈ 𝒜, a * (T - star T) ∈ K := by
    intro a ha
    have h1 := hK _ (hD _ (h𝒜 a ha))
    have h2 : star ((T - star T) * star a) = -(a * (T - star T)) := by
      simp only [star_mul, star_sub, star_star]
      noncomm_ring
    rw [h2] at h1
    simpa using K.neg_mem h1
  have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by simp
  have hS : (1 / 2 : ℂ) • (T + star T) = T - (1 / 2 : ℂ) • (T - star T) := by
    module
  have hstarS : star ((1 / 2 : ℂ) • (T + star T)) = (1 / 2 : ℂ) • (T + star T) := by
    rw [star_smul, hhalf, star_add, star_star, add_comm]
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨h1, h2, h3⟩ := hT a ha
    refine ⟨?_, ?_, ?_⟩
    · have e : (1 / 2 : ℂ) • (T + star T) * a - ε a • (a * ((1 / 2 : ℂ) • (T + star T)))
          = (T * a - ε a • (a * T)) - (1 / 2 : ℂ) • ((T - star T) * a)
            + (ε a / 2) • (a * (T - star T)) := by
        simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul,
          smul_add, smul_sub, smul_smul]
        module
      rw [e]
      exact K.add_mem (K.sub_mem h1 (hsm _ _ (hD a ha))) (hsm _ _ (hD' a ha))
    · rw [hS]
      have hTa : (T - star T) * (T * a) ∈ K := by
        have : (T - star T) * (T * a) = (T - star T) * (T * a - ε a • (a * T))
            + ε a • (((T - star T) * a) * T) := by
          simp only [mul_sub, mul_smul_comm, smul_mul_assoc, mul_assoc]
          abel
        rw [this]
        exact K.add_mem (K.mul_mem_left _ _ h1) (hsm _ _ (K.mul_mem_right _ _ (hD a ha)))
      have e : ((T - (1 / 2 : ℂ) • (T - star T)) * (T - (1 / 2 : ℂ) • (T - star T)) - 1) * a
          = (T * T - 1) * a - (1 / 2 : ℂ) • (T * ((T - star T) * a))
            - (1 / 2 : ℂ) • ((T - star T) * (T * a))
            + (1 / 4 : ℂ) • ((T - star T) * ((T - star T) * a)) := by
        simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul,
          smul_add, smul_sub, smul_smul, mul_assoc, one_mul]
        module
      rw [e]
      exact K.add_mem (K.sub_mem (K.sub_mem h2 (hsm _ _ (K.mul_mem_left _ _ (hD a ha))))
        (hsm _ _ hTa)) (hsm _ _ (K.mul_mem_left _ _ (hD a ha)))
    · rw [hstarS, sub_self, zero_mul]
      exact K.zero_mem
  · intro a ha
    have e : (T - (1 / 2 : ℂ) • (T + star T)) * a = (1 / 2 : ℂ) • ((T - star T) * a) := by
      simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul,
          smul_add, smul_sub]
      module
    rw [e]
    exact hsm _ _ (hD a ha)
  · intro γ hγ hsγ hodd
    have h2 : γ * star T * γ = -star T := by
      have := congrArg star hodd
      simpa [star_mul, hsγ, mul_assoc] using this
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hodd, h2]
    module
