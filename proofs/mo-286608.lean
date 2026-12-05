import OMAStatements.S_mo_286608
open OMA.S_mo_286608
open scoped BigOperators
open Matrix
namespace OMAAux_S_mo_286608

theorem main_aux : ∀ (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hA : A.IsHermitian),
    ∀ t : ℝ, (IsLeast (Set.range hA.eigenvalues) t ∨
      IsGreatest (Set.range hA.eigenvalues) t) →
      ((∀ v : Fin (n + 1) → ℂ, v ≠ 0 →
        A *ᵥ v = (t : ℂ) • v → Flat v) ↔
      (∃ v : Fin (n + 1) → ℂ, A *ᵥ v = (t : ℂ) • v ∧ v 0 = 1 ∧
        (∀ i, ‖v i‖ = 1) ∧ ∀ w : Fin (n + 1) → ℂ,
          A *ᵥ w = (t : ℂ) • w → w 0 = 1 → w = v))  := by
  intro n A hA t ht
  have hex : ∃ v : Fin (n+1) → ℂ, v ≠ 0 ∧ A *ᵥ v = (t : ℂ) • v := by
    have h1 : t ∈ Set.range hA.eigenvalues := ht.elim (fun h => h.1) (fun h => h.1)
    obtain ⟨j, hj⟩ := h1
    refine ⟨⇑(hA.eigenvectorBasis j), ?_, ?_⟩
    · intro h
      have h2 : hA.eigenvectorBasis j = 0 := by
        ext i
        exact congrFun h i
      exact hA.eigenvectorBasis.orthonormal.ne_zero j h2
    · rw [hA.mulVec_eigenvectorBasis, hj]
      funext i
      simp [Complex.real_smul]
  have hsub : ∀ a b : Fin (n+1) → ℂ, A *ᵥ a = (t:ℂ) • a → A *ᵥ b = (t:ℂ) • b → A *ᵥ (a - b) = (t:ℂ) • (a - b) := by
    intro a b ha hb
    rw [Matrix.mulVec_sub, ha, hb, smul_sub]
  have hsmul : ∀ (c : ℂ) (a : Fin (n+1) → ℂ), A *ᵥ a = (t:ℂ) • a → A *ᵥ (c • a) = (t:ℂ) • (c • a) := by
    intro c a ha
    rw [Matrix.mulVec_smul, ha, smul_comm]
  constructor
  · intro hflat
    have h0 : ∀ u : Fin (n+1) → ℂ, A *ᵥ u = (t:ℂ) • u → u 0 = 0 → u = 0 := by
      intro u hu hu0
      by_contra hne
      apply hne
      funext i
      have := hflat u hne hu i 0
      rw [hu0, norm_zero, norm_eq_zero] at this
      exact this
    obtain ⟨a, ha0, ha⟩ := hex
    have ha00 : a 0 ≠ 0 := fun h => ha0 (h0 a ha h)
    have hv : A *ᵥ ((a 0)⁻¹ • a) = (t:ℂ) • ((a 0)⁻¹ • a) := hsmul _ _ ha
    have hv0 : ((a 0)⁻¹ • a) 0 = 1 := by
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ ha00]
    have hvne : (a 0)⁻¹ • a ≠ 0 := by
      intro h
      rw [h, Pi.zero_apply] at hv0
      exact zero_ne_one hv0
    refine ⟨(a 0)⁻¹ • a, hv, hv0, fun i => ?_, fun w hw hw0 => ?_⟩
    · rw [hflat _ hvne hv i 0, hv0, norm_one]
    · have := h0 _ (hsub _ _ hw hv) (by rw [Pi.sub_apply, hw0, hv0, sub_self])
      exact sub_eq_zero.mp this
  · rintro ⟨v, hv, hv0, hn, huni⟩ u hu0 hu i j
    have hne : u 0 ≠ 0 := by
      intro h
      have h1 : A *ᵥ (v - (-u)) = (t:ℂ) • (v - (-u)) := by
        refine hsub _ _ hv ?_
        rw [Matrix.mulVec_neg, hu, smul_neg]
      have h2 := huni _ h1 (by rw [Pi.sub_apply, Pi.neg_apply, h, hv0, neg_zero, sub_zero])
      rw [sub_neg_eq_add, add_eq_left] at h2
      exact hu0 h2
    have h3 := huni _ (hsmul (u 0)⁻¹ u hu) (by rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hne])
    have h4 : ∀ k, ‖u k‖ = ‖u 0‖ := by
      intro k
      have h5 : (u 0)⁻¹ * u k = v k := congrFun h3 k
      have h6 := congrArg norm h5
      rw [norm_mul, norm_inv, hn k] at h6
      have h7 : ‖u 0‖ ≠ 0 := norm_ne_zero_iff.mpr hne
      field_simp at h6
      exact h6
    rw [h4 i, h4 j]
end OMAAux_S_mo_286608

theorem OMA.solution : type_of% @OMA.S_mo_286608.main := by exact @OMAAux_S_mo_286608.main_aux
