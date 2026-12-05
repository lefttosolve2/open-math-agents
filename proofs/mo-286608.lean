import OMAStatements.S_mo_286608

namespace OMA.P_mo_286608

open OMA.S_mo_286608 Matrix

theorem solution : type_of% @OMA.S_mo_286608.main := by
  intro n A hA t ht
  have ht_mem : t ∈ Set.range hA.eigenvalues := by
    rcases ht with h | h
    · exact h.1
    · exact h.1
  obtain ⟨k, hk⟩ := ht_mem
  let v₀ : Fin (n + 1) → ℂ := hA.eigenvectorBasis k
  have hv₀_ne : v₀ ≠ 0 := by
    have h1 := hA.eigenvectorBasis.orthonormal.1 k
    intro h0
    have hnorm : ‖hA.eigenvectorBasis k‖ = 0 := by
      rw [EuclideanSpace.norm_eq]
      have : ∀ i, hA.eigenvectorBasis k i = 0 := fun i => congrFun h0 i
      simp [this]
    linarith
  have hv₀_eig : A *ᵥ v₀ = (t : ℂ) • v₀ := by
    rw [← hk]
    exact hA.mulVec_eigenvectorBasis k
  constructor
  · intro hflat
    have h0_ne : v₀ 0 ≠ 0 := by
      intro h0
      apply hv₀_ne
      funext i
      have hnorm : ‖v₀ i‖ = ‖v₀ 0‖ := hflat v₀ hv₀_ne hv₀_eig i 0
      rw [h0, norm_zero] at hnorm
      exact norm_eq_zero.mp hnorm
    let v : Fin (n + 1) → ℂ := (v₀ 0)⁻¹ • v₀
    have hv_eig : A *ᵥ v = (t : ℂ) • v := by
      dsimp only [v]
      rw [mulVec_smul, hv₀_eig, smul_comm]
    have hv_0 : v 0 = 1 := by
      simp [v, inv_mul_cancel₀ h0_ne]
    have hv_ne : v ≠ 0 := fun h => by
      have := congrFun h 0
      rw [hv_0] at this
      exact one_ne_zero this
    have hv_norm : ∀ i, ‖v i‖ = 1 := fun i => by
      rw [hflat v hv_ne hv_eig i 0, hv_0, norm_one]
    refine ⟨v, hv_eig, hv_0, hv_norm, fun w hw_eig hw_0 => ?_⟩
    by_contra hne
    have hu_ne : w - v ≠ 0 := sub_ne_zero.mpr hne
    have hu_eig : A *ᵥ (w - v) = (t : ℂ) • (w - v) := by
      rw [mulVec_sub, hw_eig, hv_eig, smul_sub]
    have hu_0 : (w - v) 0 = 0 := by simp [hw_0, hv_0]
    apply hu_ne
    funext i
    have hnorm : ‖(w - v) i‖ = ‖(w - v) 0‖ := hflat (w - v) hu_ne hu_eig i 0
    rw [hu_0, norm_zero] at hnorm
    exact norm_eq_zero.mp hnorm
  · rintro ⟨v, hv_eig, hv_0, hv_norm, hv_uniq⟩
    intro w hw_ne hw_eig
    have hw_0_ne : w 0 ≠ 0 := by
      intro h0
      have hvw_eig : A *ᵥ (v + w) = (t : ℂ) • (v + w) := by
        rw [mulVec_add, hv_eig, hw_eig, smul_add]
      have hvw_0 : (v + w) 0 = 1 := by simp [hv_0, h0]
      have hvw_eq : v + w = v := hv_uniq (v + w) hvw_eig hvw_0
      have hw0 : w = 0 := by
        have := congrArg (fun x => x - v) hvw_eq
        simpa using this
      exact hw_ne hw0
    have hscale_eig : A *ᵥ ((w 0)⁻¹ • w) = (t : ℂ) • ((w 0)⁻¹ • w) := by
      rw [mulVec_smul, hw_eig, smul_comm]
    have hscale_0 : ((w 0)⁻¹ • w) 0 = 1 := by
      simp [inv_mul_cancel₀ hw_0_ne]
    have hscale_eq : (w 0)⁻¹ • w = v := hv_uniq _ hscale_eig hscale_0
    have hw_eq : w = (w 0) • v := by
      rw [← hscale_eq, smul_smul, mul_inv_cancel₀ hw_0_ne, one_smul]
    intro i j
    rw [hw_eq]
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, hv_norm i, hv_norm j, mul_one]

end OMA.P_mo_286608

theorem OMA.solution : type_of% @OMA.S_mo_286608.main :=
  OMA.P_mo_286608.solution
