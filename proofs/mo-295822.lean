import OMAStatements.S_mo_295822

open OMA.S_mo_295822

namespace OMA.P_mo_295822

theorem notprop {K : Type*} [Field K] [Algebra ℚ K] (σ : K ≃ₐ[ℚ] K) (x : Fin 3 → K)
    (h0 : x 0 = 1) (h1 : σ (x 1) ≠ x 1) : ¬ ProportionalToRational x := by
  rintro ⟨c, r, h⟩
  apply h1
  have e : σ (x 1) * x 0 = x 1 * σ (x 0) := by
    rw [h 1, h 0]
    simp only [map_mul, AlgEquiv.commutes]
    ring
  rw [h0, map_one, mul_one, mul_one] at e
  exact e

end OMA.P_mo_295822

theorem OMA.solution : type_of% @OMA.S_mo_295822.main := by
  intro K _ _ _ _ hK
  have hcard : Nat.card (K ≃ₐ[ℚ] K) = 3 := by rw [IsGalois.card_aut_eq_finrank, hK]
  haveI : Finite (K ≃ₐ[ℚ] K) := Nat.finite_of_card_ne_zero (by omega)
  haveI : Nontrivial (K ≃ₐ[ℚ] K) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : K ≃ₐ[ℚ] K)
  have h3 : σ ^ 3 = 1 := by rw [← hcard]; exact pow_card_eq_one'
  have h3' : ∀ z : K, σ (σ (σ z)) = z := by
    intro z
    have := congrArg (fun τ : K ≃ₐ[ℚ] K => τ z) h3
    simpa [pow_succ, AlgEquiv.mul_apply] using this
  obtain ⟨θ, hθ⟩ : ∃ θ : K, σ θ ≠ θ := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    exact hσ (AlgEquiv.ext hcon)
  set w : K := θ * σ θ / 2 with hw
  set y2 : K := (w - σ w + σ (σ w)) / 2 with hy2
  refine ⟨σ, hσ, ![1, σ θ, σ y2], ![1, θ, y2], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp
  · have hs : σ y2 = (σ w - σ (σ w) + w) / 2 := by
      rw [hy2]
      simp only [map_div₀, map_add, map_sub, h3', map_ofNat]
    show 2 * σ y2 * 1 - σ θ * θ + 2 * 1 * y2 = 0
    haveI : CharZero K := algebraRat.charZero K
    rw [hs]
    field_simp
    ring
  · exact OMA.P_mo_295822.notprop σ _ rfl
      (fun h => hθ (σ.injective h))
  · exact OMA.P_mo_295822.notprop σ _ rfl hθ
