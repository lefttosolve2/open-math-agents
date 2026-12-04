import OMAStatements.S_mo_50156

namespace OMA.P_mo_50156

open OMA.S_mo_50156

theorem disproof : ¬ (type_of% @OMA.S_mo_50156.main) := by
  intro h
  -- Let V = ker (fun x : Vec => x 0 + x 1 + x 2)
  let φ : Vec →ₗ[ℝ] ℝ :=
    { toFun := fun x => x 0 + x 1 + x 2
      map_add' := fun x y => by simp only [Pi.add_apply]; ring
      map_smul' := fun c x => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let V : Submodule ℝ Vec := LinearMap.ker φ
  have hφ_surj : Function.Surjective φ := fun r =>
    ⟨![r, 0, 0], by simp [φ]⟩
  have hV_dim : Module.finrank ℝ V = 2 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hφ_surj
    have htop : Module.finrank ℝ Vec = 3 := by
      dsimp only [Vec]
      rw [Module.finrank_pi, Fintype.card_fin]
    rw [hrange, finrank_top, Module.finrank_self, htop] at h1
    change Module.finrank ℝ (LinearMap.ker φ) = 2
    omega
  obtain ⟨W, hW_dim, hW_norm⟩ := h V hV_dim
  -- testBall W is compact and nonempty
  have hball_ne : (testBall W).Nonempty := ⟨0, W.zero_mem, by simp⟩
  have hball_compact : IsCompact (testBall W) := by
    have hclosedW : IsClosed (W : Set Vec) := Submodule.closed_of_finiteDimensional W
    have hclosedL1 : IsClosed {y : Vec | ∑ j : Fin 3, |y j| ≤ 1} :=
      isClosed_le (continuous_finsetSum _ fun j _ => (continuous_apply j).abs) continuous_const
    have hclosed : IsClosed (testBall W) := hclosedW.inter hclosedL1
    have hbdd : Bornology.IsBounded (testBall W) := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun y hy => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      rw [Real.norm_eq_abs]
      calc |y j| ≤ ∑ i : Fin 3, |y i| :=
            Finset.single_le_sum (fun i _ => abs_nonneg (y i)) (Finset.mem_univ j)
        _ ≤ 1 := hy.2
    exact (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbdd⟩)
  -- Helper: for each i : Fin 3, Pi.single i (-1) ∈ W
  have hsingle_mem : ∀ i : Fin 3, (Pi.single i (-1 : ℝ) : Vec) ∈ W := by
    intro i
    let x : Vec := fun j => if j = i then -1 else 1 / 2
    have hxV : x ∈ V := by
      change x 0 + x 1 + x 2 = 0
      fin_cases i <;> simp [x] <;> norm_num
    have hx_norm : ‖x‖ = 1 := by
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro j
        dsimp only [x]
        split_ifs <;> norm_num
      · calc (1 : ℝ) = ‖x i‖ := by simp [x]
          _ ≤ ‖x‖ := norm_le_pi_norm x i
    have hsup : sSup (pairing x '' testBall W) = 1 := by
      rw [← hW_norm x hxV, hx_norm]
    have hcont : Continuous (pairing x) :=
      continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
    obtain ⟨y, hyW, hy_max⟩ := hball_compact.exists_isMaxOn hball_ne hcont.continuousOn
    have hy_sup : pairing x y = sSup (pairing x '' testBall W) := by
      apply le_antisymm
      · exact le_csSup (hball_compact.image hcont).bddAbove ⟨y, hyW, rfl⟩
      · refine csSup_le (hball_ne.image _) ?_
        rintro _ ⟨z, hz, rfl⟩
        exact hy_max hz
    rw [hsup] at hy_sup
    -- Now pairing x y = 1 and ∑ |y j| ≤ 1 forces y = Pi.single i (-1)
    have hpair_le : pairing x y ≤ ∑ j : Fin 3, |x j| * |y j| := by
      dsimp only [pairing]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← abs_mul]
      exact le_abs_self _
    have hy_eq : y = Pi.single i (-1 : ℝ) := by
      have h1 : ∀ j : Fin 3, j ≠ i → y j = 0 := by
        intro j hji
        by_contra hj0
        have hpos : 0 < |y j| := abs_pos.mpr hj0
        have hstrict : ∑ k : Fin 3, |x k| * |y k| < ∑ k : Fin 3, |y k| := by
          refine Finset.sum_lt_sum ?_ ⟨j, Finset.mem_univ j, ?_⟩
          · intro k _
            dsimp only [x]
            split_ifs
            · simp
            · linarith [abs_nonneg (y k)]
          · dsimp only [x]
            rw [if_neg hji]
            norm_num
            linarith
        linarith [hyW.2]
      have hyi : y i = -1 := by
        have hsum_eq : pairing x y = x i * y i := by
          dsimp only [pairing]
          rw [Finset.sum_eq_single i]
          · intro j _ hji; rw [h1 j hji, mul_zero]
          · intro h; exact (h (Finset.mem_univ i)).elim
        rw [hsum_eq] at hy_sup
        simp only [x, ite_true] at hy_sup
        linarith
      funext j
      by_cases hji : j = i
      · subst hji; simp [hyi]
      · simp [Pi.single_eq_of_ne hji, h1 j hji]
    rw [← hy_eq]
    exact hyW.1
  -- Therefore W = ⊤, contradicting finrank W = 2
  have hW_top : W = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ i : Fin 3, (-v i) • (Pi.single i (-1 : ℝ) : Vec) := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij.symm]
      · intro h; exact (h (Finset.mem_univ j)).elim
    rw [hv]
    exact W.sum_mem fun i _ => W.smul_mem (-v i) (hsingle_mem i)
  rw [hW_top, finrank_top, Module.finrank_pi, Fintype.card_fin] at hW_dim
  omega

end OMA.P_mo_50156

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_50156.main) :=
  OMA.P_mo_50156.disproof
