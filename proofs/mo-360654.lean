import OMAStatements.S_mo_360654

-- Cover the unit sphere of U by finitely many δ-balls around points y, δ = ε / (1 + ε), take
-- norming functionals g_y (Hahn–Banach) and let V be the common kernel. Then V has finite
-- codimension, and for u on the sphere near y, ‖u + v‖ ≥ ‖g_y u‖ ≥ 1 - δ = 1 / (1 + ε).

theorem OMA.solution : type_of% @OMA.S_mo_360654.main := by
  intro 𝕜 _ X _ _ _ _ U _ ε hε
  set δ : ℝ := ε / (1 + ε) with hδd
  have h1ε : 0 < 1 + ε := by linarith
  have hδ : 0 < δ := div_pos hε h1ε
  have hδ1 : (1 + ε) * (1 - δ) = 1 := by
    rw [hδd]; field_simp; ring
  haveI : ProperSpace U := FiniteDimensional.proper_rclike 𝕜 U
  set S : Set X := Subtype.val '' Metric.sphere (0 : U) 1 with hSd
  have hS : IsCompact S := (isCompact_sphere (0 : U) 1).image continuous_subtype_val
  obtain ⟨t, htS, hcov⟩ := hS.elim_nhds_subcover (fun x => Metric.ball x δ)
    (fun x _ => Metric.ball_mem_nhds x hδ)
  choose g hg1 hgx using fun y : X => exists_dual_vector'' 𝕜 y
  let L : X →ₗ[𝕜] (t → 𝕜) := LinearMap.pi (fun y : t => (g y.1 : X →ₗ[𝕜] 𝕜))
  have hker : ∀ v, v ∈ LinearMap.ker L ↔ ∀ y : t, g y.1 v = 0 := by
    intro v
    rw [LinearMap.mem_ker]
    constructor
    · intro h y
      have := congrFun h y
      simpa [L] using this
    · intro h
      funext y
      simpa [L] using h y
  have key : ∀ u ∈ U, ∀ v ∈ LinearMap.ker L, ‖u‖ ≤ (1 + ε) * ‖u + v‖ := by
    intro u hu v hv
    by_cases hu0 : u = 0
    · rw [hu0, norm_zero]; positivity
    have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
    set w : X := ((‖u‖⁻¹ : ℝ) : 𝕜) • u with hwd
    have hwU : w ∈ U := U.smul_mem _ hu
    have hwn : ‖w‖ = 1 := by
      rw [hwd, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hn), inv_mul_cancel₀ hn.ne']
    have hwS : w ∈ S := ⟨⟨w, hwU⟩, by simp [Submodule.coe_norm, hwn], rfl⟩
    have := hcov hwS
    simp only [Set.mem_iUnion] at this
    obtain ⟨y, hyt, hwy⟩ := this
    have hyS := htS y hyt
    obtain ⟨y', hy', rfl⟩ := hyS
    have hyn : ‖(y' : X)‖ = 1 := by
      have := mem_sphere_zero_iff_norm.1 hy'
      simpa [Submodule.coe_norm] using this
    have hgv : g y' v = 0 := (hker v).1 hv ⟨y', hyt⟩
    have hgy : g y' y' = 1 := by rw [hgx, hyn]; simp
    have hdist : ‖w - y'‖ < δ := by
      rw [← dist_eq_norm]; exact hwy
    -- ‖g w‖ ≥ 1 - δ
    have hgw : 1 - δ ≤ ‖g y' w‖ := by
      have e : g y' w = 1 + g y' (w - y') := by
        rw [map_sub, hgy]; ring
      have h2 : ‖g y' (w - y')‖ ≤ ‖w - y'‖ := by
        calc ‖g y' (w - y')‖ ≤ ‖g y'‖ * ‖w - y'‖ := (g y').le_opNorm _
          _ ≤ 1 * ‖w - y'‖ := by gcongr; exact hg1 _
          _ = ‖w - y'‖ := one_mul _
      have h3 : ‖(1 : 𝕜)‖ ≤ ‖g y' w‖ + ‖g y' (w - y')‖ := by
        calc ‖(1 : 𝕜)‖ = ‖g y' w - g y' (w - y')‖ := by rw [e]; ring_nf
          _ ≤ ‖g y' w‖ + ‖g y' (w - y')‖ := norm_sub_le _ _
      rw [norm_one] at h3
      linarith
    have hu_eq : u = ((‖u‖ : ℝ) : 𝕜) • w := by
      rw [hwd, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hn.ne', RCLike.ofReal_one,
        one_smul]
    have hgu : ‖g y' u‖ = ‖u‖ * ‖g y' w‖ := by
      conv_lhs => rw [hu_eq]
      rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hn]
    have hle : ‖g y' u‖ ≤ ‖u + v‖ := by
      have : g y' (u + v) = g y' u := by rw [map_add, hgv, add_zero]
      rw [← this]
      calc ‖g y' (u + v)‖ ≤ ‖g y'‖ * ‖u + v‖ := (g y').le_opNorm _
        _ ≤ 1 * ‖u + v‖ := by gcongr; exact hg1 _
        _ = ‖u + v‖ := one_mul _
    calc ‖u‖ = (1 + ε) * ((1 - δ) * ‖u‖) := by rw [← mul_assoc, hδ1, one_mul]
      _ ≤ (1 + ε) * (‖u‖ * ‖g y' w‖) := by
          refine mul_le_mul_of_nonneg_left ?_ h1ε.le
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hgw hn.le
      _ = (1 + ε) * ‖g y' u‖ := by rw [hgu]
      _ ≤ (1 + ε) * ‖u + v‖ := by gcongr
  refine ⟨LinearMap.ker L, ?_, ?_, key⟩
  · haveI : FiniteDimensional 𝕜 (LinearMap.range L) := inferInstance
    exact LinearEquiv.finiteDimensional (LinearMap.quotKerEquivRange L).symm
  · rw [eq_bot_iff]
    intro x hx
    have h := key x hx.1 (-x) (Submodule.neg_mem _ hx.2)
    rw [add_neg_cancel, norm_zero, mul_zero] at h
    exact (Submodule.mem_bot 𝕜).2 (norm_le_zero_iff.1 h)
