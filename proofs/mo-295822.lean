import OMAStatements.S_mo_295822
namespace OMA.X_mo_295822

open OMA.S_mo_295822

private theorem fixed_of_proportional {K : Type*} [Field K] [Algebra ℚ K]
    (σ : K ≃ₐ[ℚ] K) {v : Fin 3 → K} (hv : v 0 = 1)
    (h : ProportionalToRational v) : σ (v 1) = v 1 := by
  obtain ⟨c, r, hr⟩ := h
  have h0 : c * algebraMap ℚ K (r 0) = 1 := (hr 0).symm.trans hv
  have h0' : σ c * algebraMap ℚ K (r 0) = 1 := by
    simpa using congrArg σ h0
  have hn : algebraMap ℚ K (r 0) ≠ 0 := by
    intro he
    simp [he] at h0
  have hc : σ c = c := mul_right_cancel₀ hn (h0'.trans h0.symm)
  simp [hr 1, hc]

end OMA.X_mo_295822

open OMA.S_mo_295822 OMA.X_mo_295822

theorem OMA.solution : type_of% @OMA.S_mo_295822.main := by
  intro K _ _ _ _ hdim
  have : CharZero K := algebraRat.charZero K
  have hcard : Nat.card (K ≃ₐ[ℚ] K) = 3 := (IsGalois.card_aut_eq_finrank ℚ K).trans hdim
  have hnt : Nontrivial (K ≃ₐ[ℚ] K) := by
    by_contra h
    have : Subsingleton (K ≃ₐ[ℚ] K) := not_nontrivial_iff_subsingleton.mp h
    have hc := Nat.card_of_subsingleton (1 : K ≃ₐ[ℚ] K)
    omega
  obtain ⟨σ, hσ⟩ := exists_ne (1 : K ≃ₐ[ℚ] K)
  have hpow : σ^3 = 1 := hcard ▸ pow_card_eq_one' (x := σ)
  obtain ⟨t, ht⟩ : ∃ t, σ t ≠ t := by
    by_contra! h
    exact hσ (AlgEquiv.ext h)
  let m := t * σ t
  let z := (m - σ m + σ (σ m)) / 4
  have hcycle : σ (σ (σ m)) = m := by
    simpa [pow_succ, AlgEquiv.mul_apply] using congrArg (fun f : K ≃ₐ[ℚ] K => f m) hpow
  let y : Fin 3 → K := ![1, t, z]
  let x : Fin 3 → K := fun i => σ (y i)
  refine ⟨σ, hσ, x, y, fun _ => rfl, ?_, ?_, ?_⟩
  · change 2 * σ z * 1 - σ t * t + 2 * σ 1 * z = 0
    simp only [z, map_div₀, map_add, map_sub, map_ofNat, map_one, mul_one, hcycle]
    dsimp [m]
    field_simp
    ring
  · intro h
    have he := fixed_of_proportional σ (v := x) (by simp [x, y]) h
    exact ht (σ.injective he)
  · exact fun h => ht (fixed_of_proportional σ (v := y) rfl h)
