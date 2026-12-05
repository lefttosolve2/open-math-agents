import OMAStatements.S_mo_64417

/-!
# Proof for MathOverflow 64417

Shows that any eigenvalue `λ` of `A : Space n →L[ℂ] Space n` lies in `numericalRange A ⊆ closedBall 0 ‖A‖`,
and considers the outward radial ray `γ t = λ + t * u` (`‖u‖ = 1`). Letting `t₀ = sSup {t ∈ [0, ‖A‖ - ‖λ‖] | γ t ∈ closure W(A)}`,
metric-closure arguments give `γ t₀ ∈ frontier W(A)` with `dist λ (γ t₀) = t₀ ≤ ‖A‖ - ‖λ‖`.
-/

open scoped InnerProductSpace

/-- Every eigenvalue lies in the numerical range, whose closure is contained in `closedBall 0 ‖A‖`;
taking the last exit point along an outward ray yields a boundary point within `‖A‖ - ‖eigenvalue‖`. -/
theorem OMA.solution : type_of% @OMA.S_mo_64417.main := by
  intro n A lam ⟨x, hx_ne, hx_eig⟩
  let S : Set ℂ := OMA.S_mo_64417.numericalRange A
  have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  let x₀ : OMA.S_mo_64417.Space n := (‖x‖⁻¹ : ℝ) • x
  have hx₀_norm : ‖x₀‖ = 1 := by
    dsimp [x₀]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ hx_norm_pos.ne']
  have hx₀_eig : A x₀ = lam • x₀ := by
    dsimp [x₀]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), A.map_smul, hx_eig, smul_comm]
  have hlam_mem : lam ∈ S := by
    refine ⟨x₀, hx₀_norm, ?_⟩
    rw [hx₀_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, hx₀_norm]
    simp
  have hS_sub : S ⊆ Metric.closedBall 0 ‖A‖ := by
    rintro z ⟨y, hy_norm, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖⟪y, A y⟫_ℂ‖ ≤ ‖y‖ * ‖A y‖ := norm_inner_le_norm _ _
      _ ≤ ‖y‖ * (‖A‖ * ‖y‖) := mul_le_mul_of_nonneg_left (A.le_opNorm y) (norm_nonneg y)
      _ = ‖A‖ := by rw [hy_norm]; ring
  have hlam_le : ‖lam‖ ≤ ‖A‖ := by
    have := hS_sub hlam_mem
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  let R : ℝ := ‖A‖ - ‖lam‖
  have hR_nonneg : 0 ≤ R := sub_nonneg.mpr hlam_le
  let u : ℂ := if lam = 0 then 1 else lam / (‖lam‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    by_cases h0 : lam = 0
    · simp [u, h0]
    · simp [u, h0]
  let γ : ℝ → ℂ := fun t => lam + (t : ℂ) * u
  have hγ_norm : ∀ t : ℝ, 0 ≤ t → ‖γ t‖ = ‖lam‖ + t := fun t ht => by
    by_cases h0 : lam = 0
    · simp [γ, u, h0, abs_of_nonneg ht]
    · have hfac : γ t = (((1 + t / ‖lam‖ : ℝ) : ℂ)) * lam := by
        simp only [γ, u, h0, ↓reduceIte, Complex.ofReal_add, Complex.ofReal_one,
          Complex.ofReal_div]
        have hne : (‖lam‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
        field_simp
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hneR : ‖lam‖ ≠ 0 := norm_ne_zero_iff.mpr h0
      field_simp
  have hγ_dist : ∀ t s : ℝ, dist (γ t) (γ s) = |t - s| := fun t s => by
    rw [Complex.dist_eq]
    have hsub : γ t - γ s = (((t - s : ℝ) : ℂ)) * u := by
      simp only [γ, Complex.ofReal_sub]
      ring
    rw [hsub, norm_mul, hu_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
  let E : Set ℝ := {t ∈ Set.Icc 0 R | γ t ∈ closure S}
  have hE_nonempty : E.Nonempty := ⟨0, ⟨⟨le_rfl, hR_nonneg⟩, by simpa [γ] using subset_closure hlam_mem⟩⟩
  have hE_bdd : BddAbove E := ⟨R, fun _ ht => ht.1.2⟩
  let t₀ : ℝ := sSup E
  have ht₀_Icc : t₀ ∈ Set.Icc 0 R :=
    ⟨le_csSup hE_bdd ⟨⟨le_rfl, hR_nonneg⟩, by simpa [γ] using subset_closure hlam_mem⟩,
      csSup_le hE_nonempty fun _ ht => ht.1.2⟩
  have ht₀_closure : γ t₀ ∈ closure S := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases ht0 : t₀ = 0
    · have hmem : γ 0 ∈ closure S := by simpa [γ] using subset_closure hlam_mem
      rw [Metric.mem_closure_iff] at hmem
      obtain ⟨z, hzS, hdz⟩ := hmem ε hε
      exact ⟨z, hzS, by simpa [ht0] using hdz⟩
    · have ht0_pos : 0 < t₀ := lt_of_le_of_ne ht₀_Icc.1 (Ne.symm ht0)
      let a : ℝ := max 0 (t₀ - ε / 2)
      have ha_lt : a < t₀ := max_lt ht0_pos (by linarith)
      obtain ⟨t, htE, hat⟩ := exists_lt_of_lt_csSup hE_nonempty ha_lt
      have ht_le : t ≤ t₀ := le_csSup hE_bdd htE
      have hdt : dist (γ t₀) (γ t) < ε / 2 := by
        rw [hγ_dist, abs_of_nonneg (sub_nonneg.mpr ht_le)]
        have : t₀ - ε / 2 < t := lt_of_le_of_lt (le_max_right _ _) hat
        linarith
      have hmem := htE.2
      rw [Metric.mem_closure_iff] at hmem
      obtain ⟨z, hzS, hdz⟩ := hmem (ε / 2) (by linarith)
      exact ⟨z, hzS, (dist_triangle (γ t₀) (γ t) z).trans_lt (by linarith)⟩
  have ht₀_closure_compl : γ t₀ ∈ closure Sᶜ := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hlt : t₀ < R
    · let t' : ℝ := min R (t₀ + ε / 2)
      have ht'_gt : t₀ < t' := lt_min hlt (by linarith)
      have ht'_Icc : t' ∈ Set.Icc 0 R := ⟨le_trans ht₀_Icc.1 ht'_gt.le, min_le_left _ _⟩
      have ht'_not_mem : γ t' ∉ closure S := by
        intro hmem
        have ht'_E : t' ∈ E := ⟨ht'_Icc, hmem⟩
        exact ht'_gt.not_ge (le_csSup hE_bdd ht'_E)
      have ht'_compl : γ t' ∈ Sᶜ := fun hS => ht'_not_mem (subset_closure hS)
      have hdt' : dist (γ t₀) (γ t') < ε := by
        rw [hγ_dist, abs_of_nonpos (sub_nonpos.mpr ht'_gt.le), neg_sub]
        have : t' ≤ t₀ + ε / 2 := min_le_right _ _
        linarith
      exact ⟨γ t', ht'_compl, hdt'⟩
    · have ht0_eq : t₀ = R := le_antisymm ht₀_Icc.2 (le_of_not_gt hlt)
      let t' : ℝ := R + ε / 2
      have ht'_nonneg : 0 ≤ t' := by dsimp [t']; linarith
      have ht'_norm : ‖A‖ < ‖γ t'‖ := by
        rw [hγ_norm t' ht'_nonneg]
        dsimp [t', R]
        linarith
      have ht'_compl : γ t' ∈ Sᶜ := by
        intro hS
        have hle := hS_sub hS
        rw [Metric.mem_closedBall, dist_zero_right] at hle
        linarith
      have hdt' : dist (γ t₀) (γ t') < ε := by
        rw [ht0_eq, hγ_dist]
        have hsub : R - t' = -(ε / 2) := by dsimp [t']; ring
        rw [hsub, abs_neg, abs_of_pos (by linarith)]
        linarith
      exact ⟨γ t', ht'_compl, hdt'⟩
  have hfront : γ t₀ ∈ frontier S := by
    rw [frontier_eq_closure_inter_closure]
    exact ⟨ht₀_closure, ht₀_closure_compl⟩
  calc Metric.infDist lam (frontier S)
      ≤ dist lam (γ t₀) := Metric.infDist_le_dist_of_mem hfront
    _ = dist (γ 0) (γ t₀) := by simp [γ]
    _ = t₀ := by rw [hγ_dist, zero_sub, abs_neg, abs_of_nonneg ht₀_Icc.1]
    _ ≤ R := ht₀_Icc.2
