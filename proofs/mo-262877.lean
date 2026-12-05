import OMAStatements.S_mo_262877
open OMA.S_mo_262877
namespace OMAAux_S_mo_262877

theorem main_aux : ∀ {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]
    (K : TwoSidedIdeal R), (∀ x ∈ K, star x ∈ K) →
    ∀ (𝒜 : Set R), (∀ a ∈ 𝒜, star a ∈ 𝒜) → ∀ (ε : R → ℂ) (T : R),
    IsKasparov K 𝒜 ε T →
    IsKasparov K 𝒜 ε ((1 / 2 : ℂ) • (T + star T)) ∧
      (∀ a ∈ 𝒜, (T - (1 / 2 : ℂ) • (T + star T)) * a ∈ K) ∧
      (∀ γ : R, γ * γ = 1 → star γ = γ → γ * T * γ = -T →
        γ * ((1 / 2 : ℂ) • (T + star T)) * γ = -((1 / 2 : ℂ) • (T + star T)))  := by
  intro R _ _ _ _ K hK 𝒜 hA ε T hT
  have hsm : ∀ (c : ℂ) (x : R), x ∈ K → c • x ∈ K := by
    intro c x hx
    rw [Algebra.smul_def]
    exact K.mul_mem_left _ _ hx
  have hr : ∀ a ∈ 𝒜, a * (T - star T) ∈ K := by
    intro a ha
    have h := hK _ (hT (star a) (hA a ha)).2.2
    rw [star_mul, star_star, star_sub, star_star] at h
    have := K.neg_mem h
    rwa [← mul_neg, neg_sub] at this
  set T' := (1 / 2 : ℂ) • (T + star T) with hT'
  have hdiff : T - T' = (1 / 2 : ℂ) • (T - star T) := by
    rw [hT']
    module
  have hl : ∀ a ∈ 𝒜, (T - T') * a ∈ K := by
    intro a ha
    rw [hdiff, smul_mul_assoc]
    exact hsm _ _ (hT a ha).2.2
  have hr' : ∀ a ∈ 𝒜, a * (T - T') ∈ K := by
    intro a ha
    rw [hdiff, mul_smul_comm]
    exact hsm _ _ (hr a ha)
  have hsa : star T' = T' := by
    rw [hT', star_smul, star_add, star_star, add_comm (star T)]
    congr 1
    simp
  refine ⟨fun a ha => ⟨?_, ?_, ?_⟩, hl, ?_⟩
  · have e : T' * a - ε a • (a * T') =
        (T * a - ε a • (a * T)) - (T - T') * a + ε a • (a * (T - T')) := by
      rw [sub_mul, mul_sub, smul_sub]
      abel
    rw [e]
    exact K.add_mem (K.sub_mem (hT a ha).1 (hl a ha)) (hsm _ _ (hr' a ha))
  · have h1 : (T - T') * (T * a) ∈ K := by
      have e : (T - T') * (T * a) =
          (T - T') * (T * a - ε a • (a * T)) + ε a • ((T - T') * a * T) := by
        rw [mul_sub, mul_smul_comm, mul_assoc]
        abel
      rw [e]
      exact K.add_mem (K.mul_mem_left _ _ (hT a ha).1) (hsm _ _ (K.mul_mem_right _ _ (hl a ha)))
    have e : (T' * T' - 1) * a = (T * T - 1) * a - (T - T') * (T * a) - T' * ((T - T') * a) := by
      noncomm_ring
    rw [e]
    exact K.sub_mem (K.sub_mem (hT a ha).2.1 h1) (K.mul_mem_left _ _ (hl a ha))
  · rw [hsa, sub_self, zero_mul]
    exact K.zero_mem
  · intro γ hγ hγs h
    have h2 : γ * star T * γ = -star T := by
      have := congrArg star h
      rwa [star_mul, star_mul, hγs, star_neg, ← mul_assoc] at this
    rw [hT', mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h, h2, ← neg_add, smul_neg]
end OMAAux_S_mo_262877

theorem OMA.solution : type_of% @OMA.S_mo_262877.main := by exact @OMAAux_S_mo_262877.main_aux
