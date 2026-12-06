import OMAStatements.S_mo_347975

theorem OMA.solution : type_of% @OMA.S_mo_347975.main := by
  intro V J E _ _ _ _ _ q hq onto _ _ _ r hr f hf det_tensor b
  obtain ⟨v₀, hv₀⟩ := onto b
  obtain ⟨e, hv₀e, hqe⟩ := hq v₀
  refine ⟨e.target, e.open_target, ?_, ?_⟩
  · rw [← hv₀]
    have hqv₀ : q v₀ = e v₀ := congrFun hqe v₀
    rw [hqv₀]
    exact e.map_source hv₀e
  · let s : J → J := fun y => q (((r : ℂ)⁻¹) • e.symm y)
    have hs_mul : ∀ y ∈ e.target, r • s y = y := by
      intro y hy
      have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
      calc
        r • s y = q (r • (((r : ℂ)⁻¹) • e.symm y)) := (map_nsmul q r _).symm
        _ = q ((r : ℂ) • (((r : ℂ)⁻¹) • e.symm y)) := by rw [Nat.cast_smul_eq_nsmul]
        _ = q (((r : ℂ) * (r : ℂ)⁻¹) • e.symm y) := by rw [smul_smul]
        _ = q (e.symm y) := by rw [mul_inv_cancel₀ hrC, one_smul]
        _ = e (e.symm y) := congrFun hqe (e.symm y)
        _ = y := e.right_inv hy
    have hs_cont : ContinuousOn s e.target := by
      have hq_cont : Continuous q := hq.continuous
      exact hq_cont.comp_continuousOn (e.continuousOn_symm.const_smul ((r : ℂ)⁻¹))
    let t : (f ⁻¹' e.target) ≃ₜ (e.target × {x : E // f x = 0}) :=
      { toFun := fun x =>
          (⟨f x.1, x.2⟩,
            ⟨(-s (f x.1)) +ᵥ x.1, by
              rw [det_tensor, smul_neg, hs_mul (f x.1) x.2, neg_add_cancel]⟩)
        invFun := fun p =>
          ⟨s p.1.1 +ᵥ p.2.1, by
            show f (s p.1.1 +ᵥ p.2.1) ∈ e.target
            rw [det_tensor, hs_mul p.1.1 p.1.2, p.2.2, add_zero]
            exact p.1.2⟩
        left_inv := fun x => by
          apply Subtype.ext
          dsimp only
          rw [vadd_vadd, add_neg_cancel, zero_vadd]
        right_inv := fun ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ => by
          apply Prod.ext
          · apply Subtype.ext
            dsimp only
            rw [det_tensor, hs_mul y hy, hz, add_zero]
          · apply Subtype.ext
            dsimp only
            have hfy : f (s y +ᵥ z) = y := by
              rw [det_tensor, hs_mul y hy, hz, add_zero]
            rw [hfy, vadd_vadd, neg_add_cancel, zero_vadd]
        continuous_toFun := by
          have hfx_cont : Continuous (fun x : f ⁻¹' e.target => f x.1) :=
            hf.comp continuous_subtype_val
          have hsf_cont : Continuous (fun x : f ⁻¹' e.target => s (f x.1)) :=
            hs_cont.comp_continuous hfx_cont (fun x => x.2)
          refine Continuous.prodMk ?_ ?_
          · exact hfx_cont.subtype_mk _
          · exact (hsf_cont.neg.vadd continuous_subtype_val).subtype_mk _
        continuous_invFun := by
          have hsp_cont : Continuous (fun p : e.target × {x : E // f x = 0} => s p.1.1) :=
            hs_cont.comp_continuous (continuous_subtype_val.comp continuous_fst) (fun p => p.1.2)
          exact (hsp_cont.vadd (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
    exact ⟨t, fun _ => rfl⟩
