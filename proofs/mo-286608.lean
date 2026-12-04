import OMAStatements.S_mo_286608
import Mathlib

open Matrix OMA.S_mo_286608 in
theorem OMA.solution : type_of% @OMA.S_mo_286608.main := by
  intro n A hA t ht
  have hmem : t ∈ Set.range hA.eigenvalues := by
    rcases ht with h | h
    · exact h.1
    · exact h.1
  obtain ⟨j, hj⟩ := hmem
  set u : Fin (n + 1) → ℂ := ⇑(hA.eigenvectorBasis j) with hu
  have hune : u ≠ 0 := by
    intro h
    apply (hA.eigenvectorBasis).orthonormal.ne_zero j
    ext i
    have := congrFun h i
    simpa [hu] using this
  have hAu : A *ᵥ u = (t : ℂ) • u := by
    rw [hu, hA.mulVec_eigenvectorBasis j, hj]
    ext i
    simp
  have flat0 : ∀ v : Fin (n + 1) → ℂ, v ≠ 0 → OMA.S_mo_286608.Flat v → v 0 ≠ 0 := by
    intro v hv hf h0
    apply hv
    funext i
    have := hf i 0
    rw [h0, norm_zero] at this
    exact norm_eq_zero.1 this
  constructor
  · intro hall
    have hfu := hall u hune hAu
    have hu0 := flat0 u hune hfu
    refine ⟨(u 0)⁻¹ • u, ?_, ?_, ?_, ?_⟩
    · rw [mulVec_smul, hAu, smul_comm]
    · simp [hu0]
    · intro i
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
      rw [hfu i 0]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)
    · intro w hw hw0
      by_contra hne
      have hd : w - (u 0)⁻¹ • u ≠ 0 := sub_ne_zero.2 hne
      have hAd : A *ᵥ (w - (u 0)⁻¹ • u) = (t : ℂ) • (w - (u 0)⁻¹ • u) := by
        rw [mulVec_sub, mulVec_smul, hw, hAu, smul_sub, smul_comm]
      apply flat0 _ hd (hall _ hd hAd)
      simp [hw0, hu0]
  · rintro ⟨v, hAv, hv0, hv1, huniq⟩ w hw hAw
    by_cases hw0 : w 0 = 0
    · exfalso
      have h2 : A *ᵥ (w + v) = (t : ℂ) • (w + v) := by
        rw [mulVec_add, hAw, hAv, smul_add]
      have h3 := huniq (w + v) h2 (by simp [hw0, hv0])
      apply hw
      have := congrArg (fun x => x - v) h3
      simpa using this
    · have h2 : A *ᵥ ((w 0)⁻¹ • w) = (t : ℂ) • ((w 0)⁻¹ • w) := by
        rw [mulVec_smul, hAw, smul_comm]
      have h3 := huniq _ h2 (by simp [hw0])
      have hwi : w = (w 0) • v := by
        rw [← h3, smul_smul, mul_inv_cancel₀ hw0, one_smul]
      intro i k
      rw [hwi]
      simp [norm_mul, hv1]
