import OMAStatements.S_mo_295822
import Mathlib

theorem M295822np {K : Type*} [Field K] [Algebra ℚ K] (v : Fin 3 → K) (h1 : v 1 = 1)
    (h0 : v 0 ∉ Set.range (algebraMap ℚ K)) : ¬ OMA.S_mo_295822.ProportionalToRational v := by
  rintro ⟨c, r, hr⟩
  have e1 := hr 1
  have e0 := hr 0
  rw [h1] at e1
  have hr1 : algebraMap ℚ K (r 1) ≠ 0 := by
    intro h; rw [h, mul_zero] at e1; exact one_ne_zero e1
  apply h0 ⟨r 0 / r 1, ?_⟩
  rw [map_div₀, div_eq_iff hr1, e0]
  linear_combination (algebraMap ℚ K (r 0)) * e1

theorem OMA.solution : type_of% @OMA.S_mo_295822.main := by
  intro K _ _ _ _ h3
  have hcard : Nat.card (K ≃ₐ[ℚ] K) = 3 := by rw [IsGalois.card_aut_eq_finrank, h3]
  haveI : Nontrivial (K ≃ₐ[ℚ] K) := by
    haveI : Finite (K ≃ₐ[ℚ] K) := Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
    exact Finite.one_lt_card_iff_nontrivial.1 (by rw [hcard]; norm_num)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : K ≃ₐ[ℚ] K)
  obtain ⟨θ, hθ⟩ : ∃ θ : K, θ ∉ Set.range (algebraMap ℚ K) := by
    by_contra h
    push Not at h
    have hb : Function.Bijective (Algebra.linearMap ℚ K) :=
      ⟨(algebraMap ℚ K).injective, fun y => by
        obtain ⟨a, ha⟩ := h y
        exact ⟨a, by simpa using ha⟩⟩
    have := (LinearEquiv.ofBijective _ hb).finrank_eq
    rw [Module.finrank_self] at this
    omega
  have hθ0 : θ ≠ 0 := fun h => hθ ⟨0, by rw [h, map_zero]⟩
  let L : K →ₗ[ℚ] K :=
    { toFun := fun w => θ * σ w + σ θ * w
      map_add' := by intro a b; simp only [map_add]; ring
      map_smul' := by
        intro c a
        simp only [RingHom.id_apply, Algebra.smul_def, map_mul, AlgEquiv.commutes]
        ring }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have e : θ * σ w = algebraMap ℚ K (-1) * (σ θ * w) := by
      have : θ * σ w + σ θ * w = 0 := hw
      rw [map_neg, map_one]; linear_combination this
    have hN := congrArg (Algebra.norm ℚ) e
    simp only [map_mul, Algebra.norm_eq_of_algEquiv, Algebra.norm_algebraMap, h3] at hN
    have hNθ : Algebra.norm ℚ θ ≠ 0 := by rwa [Ne, Algebra.norm_eq_zero_iff]
    by_contra hw0
    have hNw : Algebra.norm ℚ w ≠ 0 := by rwa [Ne, Algebra.norm_eq_zero_iff]
    have : Algebra.norm ℚ θ * Algebra.norm ℚ w = 0 := by linear_combination hN / 2
    exact mul_ne_zero hNθ hNw this
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.1 hinj) (1 / 2)
  have hw' : θ * σ w + σ θ * w = 1 / 2 := hw
  refine ⟨σ, hσ, fun i => σ (![θ, 1, w] i), ![θ, 1, w], fun i => rfl, ?_, ?_, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, map_one]
    have h2 : (2 : K) ≠ 0 := by
      have := (algebraMap ℚ K).injective.ne (show (2 : ℚ) ≠ 0 by norm_num)
      simpa using this
    have h22 : 2 * (1 / 2 : K) = 1 := by field_simp
    linear_combination 2 * hw' + h22
  · apply M295822np
    · simp
    · intro ⟨q, hq⟩
      apply hθ ⟨q, ?_⟩
      have : σ.symm (algebraMap ℚ K q) = σ.symm (σ θ) := by rw [hq]; rfl
      rw [AlgEquiv.commutes, AlgEquiv.symm_apply_apply] at this
      exact this
  · exact M295822np _ rfl hθ
