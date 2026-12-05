import OMAStatements.S_mo_295822
open OMA.S_mo_295822
namespace OMAAux_S_mo_295822

theorem main_aux : ∀ (K : Type*) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] [IsGalois ℚ K],
    Module.finrank ℚ K = 3 →
      ∃ σ : K ≃ₐ[ℚ] K, σ ≠ 1 ∧ ∃ x y : Fin 3 → K,
        (∀ i, x i = σ (y i)) ∧
        2 * x 2 * y 0 - x 1 * y 1 + 2 * x 0 * y 2 = 0 ∧
        ¬ ProportionalToRational x ∧ ¬ ProportionalToRational y  := by
  intro K _ _ _ _ h3
  have card : Nat.card (K ≃ₐ[ℚ] K) = 3 := by rw [IsGalois.card_aut_eq_finrank, h3]
  have : Nontrivial (K ≃ₐ[ℚ] K) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : K ≃ₐ[ℚ] K)
  have s3 : σ ^ 3 = 1 := by rw [← card]; exact pow_card_eq_one'
  have s3' : ∀ z : K, σ (σ (σ z)) = z := by
    intro z
    have := congrArg (fun τ : K ≃ₐ[ℚ] K => τ z) s3
    simpa [pow_succ, AlgEquiv.mul_apply] using this
  have : ∃ α : K, α ∉ Set.range (algebraMap ℚ K) := by
    by_contra h
    have surj : Function.Surjective (Algebra.linearMap ℚ K) := fun z => by
      by_contra hz
      exact h ⟨z, hz⟩
    have := LinearMap.finrank_le_finrank_of_surjective surj
    rw [h3, Module.finrank_self] at this
    omega
  obtain ⟨α, hα⟩ := this
  set w : K := α * σ α / 2 with hw
  set z : K := (w - σ w + σ (σ w)) / 2 with hz
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have two : (2 : K) ≠ 0 := two_ne_zero
  have sz : σ z = (σ w - σ (σ w) + w) / 2 := by
    rw [hz, map_div₀, map_add, map_sub, s3', map_ofNat]
  have sum : z + σ z = w := by
    rw [sz, hz]
    ring
  have prop : ∀ v : Fin 3 → K, v 0 = 1 → v 1 ∉ Set.range (algebraMap ℚ K) → ¬ ProportionalToRational v := by
    rintro v v0 v1 ⟨c, r, h⟩
    have h0 := h 0
    have h1 := h 1
    rw [v0] at h0
    have r0 : algebraMap ℚ K (r 0) ≠ 0 := right_ne_zero_of_mul (h0 ▸ one_ne_zero)
    refine v1 ⟨r 1 / r 0, ?_⟩
    rw [map_div₀, h1, div_eq_iff r0]
    linear_combination (algebraMap ℚ K (r 1)) * h0
  refine ⟨σ, hσ, fun i => σ (![1, α, z] i), ![1, α, z], fun i => rfl, ?_, ?_, ?_⟩
  · show 2 * σ z * 1 - σ α * α + 2 * σ 1 * z = 0
    rw [map_one]
    have e : 2 * w = α * σ α := by
      rw [hw]
      ring
    linear_combination 2 * sum + e
  · refine prop _ ?_ ?_
    · show σ 1 = 1
      exact map_one σ
    · show σ α ∉ Set.range (algebraMap ℚ K)
      rintro ⟨q, hq⟩
      refine hα ⟨q, σ.injective ?_⟩
      rw [σ.commutes, hq]
  · exact prop _ rfl hα
end OMAAux_S_mo_295822

theorem OMA.solution : type_of% @OMA.S_mo_295822.main := by exact @OMAAux_S_mo_295822.main_aux
