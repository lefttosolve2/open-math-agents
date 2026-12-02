import OMAStatements.S_mo_304539

theorem OMA.solution : type_of% @OMA.S_mo_304539.main := by
  intro G V _ _ _ _ _ ρ hirr
  by_cases hnt : Nontrivial V
  · have : Nontrivial V := hnt
    let C : ℝ := ((Fintype.card G : ℝ)⁻¹) * ∑ g : G, ‖ρ g⁻¹‖
    refine ⟨C, ?_, ?_⟩
    · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun g _ => norm_nonneg _)
    · intro B ε hε hcomm
      have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hcard_ne : (Fintype.card G : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
      let A : V →L[ℂ] V :=
        ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, ρ g⁻¹ * B * ρ g
      have hAcomm : ∀ h : G, ρ h * A = A * ρ h := by
        intro h
        simp only [A, mul_smul_comm, smul_mul_assoc]
        congr 1
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Fintype.sum_equiv (Equiv.mulRight h⁻¹) _ _ fun g => ?_
        simp only [Equiv.coe_mulRight, mul_inv_rev, inv_inv, map_mul]
        have hh : ρ h⁻¹ * ρ h = 1 := by
          rw [← map_mul, inv_mul_cancel, map_one]
        calc
          ρ h * (ρ g⁻¹ * B * ρ g)
              = (ρ h * ρ g⁻¹) * B * (ρ g * (ρ h⁻¹ * ρ h)) := by
                rw [hh, mul_one]
                simp [mul_assoc]
          _ = ρ h * ρ g⁻¹ * B * ρ g * ρ h⁻¹ * ρ h := by
                simp [mul_assoc]
      obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue A.toLinearMap
      let W : Submodule ℂ V := LinearMap.ker (A.toLinearMap - lam • LinearMap.id)
      have hW_ne : W ≠ ⊥ := by
        rw [Submodule.ne_bot_iff]
        have hne : Module.End.eigenspace A.toLinearMap lam ≠ ⊥ := hlam
        rw [Submodule.ne_bot_iff] at hne
        rcases hne with ⟨v, hv, hv0⟩
        refine ⟨v, ?_, hv0⟩
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
        have hAv : A.toLinearMap v = lam • v := Module.End.mem_eigenspace_iff.mp hv
        rw [hAv, sub_self]
      have hW_inv : ∀ g v, v ∈ W → ρ g v ∈ W := by
        intro g v hv
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at hv ⊢
        have hAv : A v = lam • v := sub_eq_zero.mp hv
        have h1 : A (ρ g v) = ρ g (A v) := by
          have hc := congrArg (fun T : V →L[ℂ] V => T v) (hAcomm g).symm
          simpa using hc
        change A (ρ g v) - lam • ρ g v = 0
        rw [h1, hAv, map_smul, sub_self]
      have hW_top : W = ⊤ := (hirr W hW_inv).resolve_left hW_ne
      have hA_eq : A = lam • (1 : V →L[ℂ] V) := by
        ext v
        have hv : v ∈ W := hW_top ▸ Submodule.mem_top
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at hv
        have hAv : A v = lam • v := sub_eq_zero.mp hv
        simpa using hAv
      refine ⟨lam, ?_⟩
      rw [← hA_eq]
      have hB_eq : B = ((Fintype.card G : ℂ)⁻¹) • ∑ _g : G, B := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
          inv_mul_cancel₀ hcard_ne, one_smul]
      have hdiff : B - A =
          ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, (B - ρ g⁻¹ * B * ρ g) := by
        conv_lhs => rw [hB_eq]
        simp only [A, ← smul_sub, ← Finset.sum_sub_distrib]
      rw [hdiff, norm_smul, norm_inv, Complex.norm_natCast]
      calc
        ((Fintype.card G : ℝ)⁻¹) * ‖∑ g : G, (B - ρ g⁻¹ * B * ρ g)‖
            ≤ ((Fintype.card G : ℝ)⁻¹) * ∑ g : G, ‖B - ρ g⁻¹ * B * ρ g‖ := by
              gcongr
              exact norm_sum_le _ _
        _ ≤ ((Fintype.card G : ℝ)⁻¹) * ∑ g : G, (‖ρ g⁻¹‖ * ε) := by
              gcongr with g _
              have hfact : B - ρ g⁻¹ * B * ρ g = ρ g⁻¹ * (ρ g * B - B * ρ g) := by
                rw [mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul, mul_assoc]
              rw [hfact]
              calc
                ‖ρ g⁻¹ * (ρ g * B - B * ρ g)‖
                    ≤ ‖ρ g⁻¹‖ * ‖ρ g * B - B * ρ g‖ := ContinuousLinearMap.opNorm_comp_le _ _
                _ = ‖ρ g⁻¹‖ * ‖B * ρ g - ρ g * B‖ := by rw [norm_sub_rev]
                _ ≤ ‖ρ g⁻¹‖ * ε := by gcongr; exact hcomm g
        _ = C * ε := by
              rw [← Finset.sum_mul, mul_assoc]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have : Subsingleton V := hnt
    refine ⟨0, le_refl 0, fun B ε _ _ => ⟨0, ?_⟩⟩
    have h0 : B - (0 : ℂ) • (1 : V →L[ℂ] V) = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero, zero_mul]
