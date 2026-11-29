import OMAStatements.S_mo_360654

namespace OMA.Mo360654

theorem key (𝕜 : Type) [RCLike 𝕜] (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (U : Submodule 𝕜 X) [FiniteDimensional 𝕜 U] (ε : ℝ) (hε : 0 < ε) :
    ∃ V : Submodule 𝕜 X, FiniteDimensional 𝕜 (X ⧸ V) ∧
      ∀ u ∈ U, ∀ v ∈ V, ‖u‖ ≤ (1 + ε) * ‖u + v‖ := by
  set δ : ℝ := ε / (1 + ε) with hδ
  have hδ0 : 0 < δ := div_pos hε (by linarith)
  have hδ1 : (1 + ε) * (1 - δ) = 1 := by
    rw [hδ]; field_simp; ring
  have hc : IsCompact (Subtype.val '' (Metric.sphere (0 : U) 1) : Set X) :=
    (isCompact_sphere (0 : U) 1).image continuous_subtype_val
  obtain ⟨t, ht, htf, hcov⟩ := hc.finite_cover_balls hδ0
  have : Finite t := htf.to_subtype
  have hg : ∀ x : t, ∃ g : StrongDual 𝕜 X, ‖g‖ ≤ 1 ∧ g x = ‖(x : X)‖ :=
    fun x => exists_dual_vector'' 𝕜 (x : X)
  choose g hg1 hg2 using hg
  let Φ : X →ₗ[𝕜] (t → 𝕜) := LinearMap.pi (fun x : t => ((g x : X →L[𝕜] 𝕜) : X →ₗ[𝕜] 𝕜))
  refine ⟨LinearMap.ker Φ, ?_, ?_⟩
  · have : FiniteDimensional 𝕜 (LinearMap.range Φ) := inferInstance
    exact LinearEquiv.finiteDimensional (Φ.quotKerEquivRange).symm
  · intro u hu v hv
    have hvk : ∀ x : t, g x v = 0 := by
      intro x
      have := congrFun (LinearMap.mem_ker.1 hv) x
      simpa [Φ] using this
    by_cases h0 : u = 0
    · subst h0
      simp only [norm_zero, zero_add]
      exact mul_nonneg (by linarith) (norm_nonneg _)
    have hun : 0 < ‖u‖ := norm_pos_iff.2 h0
    set r := ‖u‖ with hr
    have hmem : (r⁻¹ : 𝕜) • u ∈ Subtype.val '' (Metric.sphere (0 : U) 1) := by
      refine ⟨⟨(r⁻¹ : 𝕜) • u, U.smul_mem _ hu⟩, ?_, rfl⟩
      simp only [mem_sphere_iff_norm, sub_zero]
      show ‖(r⁻¹ : 𝕜) • u‖ = 1
      rw [norm_smul]
      simp [hr, h0]
    obtain ⟨x, hxt, hxb⟩ := Set.mem_iUnion₂.1 (hcov hmem)
    have hxn : ‖x‖ = 1 := by
      obtain ⟨y, hy, rfl⟩ := ht hxt
      simpa using hy
    have hdist : ‖(r⁻¹ : 𝕜) • u - x‖ < δ := by
      simpa [dist_eq_norm] using hxb
    set w : t := ⟨x, hxt⟩
    have h1 : ‖g w ((r⁻¹ : 𝕜) • u)‖ ≥ 1 - δ := by
      have e1 : g w x = 1 := by
        have := hg2 w
        simpa [w, hxn] using this
      have e2 : g w ((r⁻¹ : 𝕜) • u) = g w x + g w ((r⁻¹ : 𝕜) • u - x) := by
        simp
      have e3 : ‖g w ((r⁻¹ : 𝕜) • u - x)‖ ≤ ‖(r⁻¹ : 𝕜) • u - x‖ :=
        ((g w).le_opNorm _).trans (by
          calc ‖g w‖ * ‖(r⁻¹ : 𝕜) • u - x‖ ≤ 1 * ‖(r⁻¹ : 𝕜) • u - x‖ :=
                mul_le_mul_of_nonneg_right (hg1 w) (norm_nonneg _)
            _ = _ := one_mul _)
      rw [e2, e1]
      have h := norm_sub_norm_le (1 : 𝕜) (-(g w ((r⁻¹ : 𝕜) • u - x)))
      rw [sub_neg_eq_add, norm_neg, norm_one] at h
      linarith
    have h2 : ‖g w ((r⁻¹ : 𝕜) • u)‖ * r ≤ ‖u + v‖ := by
      have hgu : g w (u + v) = g w u := by simp [hvk w]
      have : ‖g w (u + v)‖ ≤ ‖u + v‖ :=
        ((g w).le_opNorm _).trans (by
          calc ‖g w‖ * ‖u + v‖ ≤ 1 * ‖u + v‖ :=
                mul_le_mul_of_nonneg_right (hg1 w) (norm_nonneg _)
            _ = _ := one_mul _)
      rw [hgu] at this
      have e : ‖g w ((r⁻¹ : 𝕜) • u)‖ * r = ‖g w u‖ := by
        rw [map_smul, smul_eq_mul, norm_mul]
        have : ‖(r⁻¹ : 𝕜)‖ = r⁻¹ := by simp [hr]
        rw [this, mul_comm, ← mul_assoc, mul_inv_cancel₀ hun.ne', one_mul]
      rw [e]; exact this
    have h3 : (1 - δ) * r ≤ ‖u + v‖ := by
      calc (1 - δ) * r ≤ ‖g w ((r⁻¹ : 𝕜) • u)‖ * r :=
            mul_le_mul_of_nonneg_right h1 hun.le
        _ ≤ _ := h2
    calc ‖u‖ = (1 + ε) * ((1 - δ) * r) := by rw [← mul_assoc, hδ1, one_mul]
      _ ≤ (1 + ε) * ‖u + v‖ := mul_le_mul_of_nonneg_left h3 (by linarith)

end OMA.Mo360654

theorem OMA.solution : type_of% @OMA.S_mo_360654.main := by
  intro 𝕜 _ X _ _ _ _ U hU ε hε
  haveI := hU
  obtain ⟨V, hV, h⟩ := OMA.Mo360654.key 𝕜 X U ε hε
  refine ⟨V, hV, ?_, h⟩
  rw [eq_bot_iff]
  intro x hx
  have := h x hx.1 (-x) (V.neg_mem hx.2)
  simp at this
  simpa using this
