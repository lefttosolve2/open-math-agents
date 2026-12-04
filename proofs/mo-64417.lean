import OMAStatements.S_mo_64417

namespace OMA.P_mo_64417

open OMA.S_mo_64417
open scoped InnerProductSpace

theorem solution : type_of% @OMA.S_mo_64417.main := by
  intro n A lam ⟨x, hx0, hAx⟩
  -- Step 1: Normalize x to a unit vector u; then lam ∈ numericalRange A!
  let u : Space n := (‖x‖⁻¹ : ℂ) • x
  have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx_norm_pos.le,
      inv_mul_cancel₀ hx_norm_pos.ne']
  have hlam_mem : lam ∈ numericalRange A := by
    refine ⟨u, hu_norm, ?_⟩
    have hAu : A u = lam • u := by
      dsimp only [u]
      rw [map_smul, hAx, smul_comm]
    rw [hAu, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm]
    simp
  -- Step 2: Every z ∈ numericalRange A has ‖z‖ ≤ ‖A‖!
  have hbound : ∀ z ∈ numericalRange A, ‖z‖ ≤ ‖A‖ := by
    rintro z ⟨v, hv, rfl⟩
    calc ‖⟪v, A v⟫_ℂ‖ ≤ ‖v‖ * ‖A v‖ := norm_inner_le_norm v (A v)
      _ = ‖A v‖ := by rw [hv, one_mul]
      _ ≤ ‖A‖ * ‖v‖ := A.le_opNorm v
      _ = ‖A‖ := by rw [hv, mul_one]
  -- Step 3: For every ε > 0, pick w with ‖w‖ = ‖A‖ + ε > ‖A‖ and dist lam w = ‖A‖ - ‖lam‖ + ε!
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let dir : ℂ := if lam = 0 then 1 else (‖lam‖⁻¹ : ℂ) * lam
  have hdir_norm : ‖dir‖ = 1 := by
    dsimp only [dir]
    split_ifs with h0
    · simp
    · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  let d : ℝ := ‖A‖ - ‖lam‖ + ε
  have hlam_le : ‖lam‖ ≤ ‖A‖ := hbound lam hlam_mem
  have hd_pos : 0 < d := by linarith
  let w : ℂ := lam + (d : ℂ) * dir
  have hw_dist : dist lam w = d := by
    rw [dist_eq_norm, show lam - w = -((d : ℂ) * dir) by dsimp only [w]; ring, norm_neg,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hd_pos.le, hdir_norm, mul_one]
  have hw_norm : ‖w‖ = ‖A‖ + ε := by
    dsimp only [w, dir]
    split_ifs with h0
    · subst h0
      simp only [zero_add, mul_one, norm_zero, sub_zero, d]
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [norm_nonneg A])]
    · have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr h0
      have hw_eq : lam + (d : ℂ) * ((‖lam‖⁻¹ : ℂ) * lam) = ((‖A‖ + ε : ℝ) / ‖lam‖ : ℂ) * lam := by
        have h1 : (‖lam‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
        dsimp only [d]
        push_cast
        field_simp [h1]
        ring
      rw [hw_eq, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [norm_nonneg A]), Real.norm_of_nonneg hlam_pos.le,
        div_mul_cancel₀ _ hlam_pos.ne']
  have hw_nmem : w ∉ numericalRange A := fun h => by
    have := hbound w h
    linarith
  -- Step 4: The segment γ(t) = lam + t * (w - lam) connects lam ∈ S to w ∉ S, hence meets frontier S!
  let γ : ℝ → ℂ := fun t => lam + (t : ℂ) * (w - lam)
  have hγ_cont : Continuous γ := by fun_prop
  have hγ0 : γ 0 = lam := by simp [γ]
  have hγ1 : γ 1 = w := by simp [γ]
  let T : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | γ t ∈ closure (numericalRange A)}
  have hT_ne : T.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, hγ0 ▸ subset_closure hlam_mem⟩
  have hT_bdd : BddAbove T := ⟨1, fun _ ht => ht.1.2⟩
  let t₀ : ℝ := sSup T
  have ht0_Icc : t₀ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨le_csSup hT_bdd ⟨⟨le_rfl, zero_le_one⟩, hγ0 ▸ subset_closure hlam_mem⟩,
      csSup_le hT_ne fun _ ht => ht.1.2⟩
  have hT_closed : IsClosed T :=
    isClosed_Icc.inter (isClosed_closure.preimage hγ_cont)
  have ht0_mem : t₀ ∈ T := hT_closed.csSup_mem hT_ne hT_bdd
  have hγt0_cl : γ t₀ ∈ closure (numericalRange A) := ht0_mem.2
  have hγt0_nint : γ t₀ ∉ interior (numericalRange A) := by
    intro hint
    -- If t₀ = 1, then w = γ 1 ∈ interior S ⊆ S, contradiction!
    rcases eq_or_lt_of_le ht0_Icc.2 with h1 | hlt
    · rw [h1, hγ1] at hint
      exact hw_nmem (interior_subset hint)
    · -- Otherwise, by continuity, γ(t) ∈ interior S ⊆ closure S for t slightly > t₀, contradicting t₀ = sSup T!
      have hev : ∀ᶠ t in nhds t₀, γ t ∈ interior (numericalRange A) :=
        hγ_cont.continuousAt.eventually (isOpen_interior.mem_nhds hint)
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := hev
      let t₁ : ℝ := min 1 (t₀ + δ / 2)
      have ht1_gt : t₀ < t₁ := lt_min hlt (by linarith)
      have ht1_Icc : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0_Icc.1.trans ht1_gt.le, min_le_left _ _⟩
      have ht1_dist : dist t₁ t₀ < δ := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        linarith [min_le_right 1 (t₀ + δ / 2)]
      have ht1_mem : t₁ ∈ T :=
        ⟨ht1_Icc, subset_closure (interior_subset (hball ht1_dist))⟩
      have ht1_le : t₁ ≤ t₀ := le_csSup hT_bdd ht1_mem
      linarith
  have hγt0_fr : γ t₀ ∈ frontier (numericalRange A) := ⟨hγt0_cl, hγt0_nint⟩
  have hdist_le : dist lam (γ t₀) ≤ d := by
    rw [dist_eq_norm, show lam - γ t₀ = -((t₀ : ℂ) * (w - lam)) by dsimp only [γ]; ring,
      norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0_Icc.1,
      show ‖w - lam‖ = dist lam w by rw [dist_comm, dist_eq_norm], hw_dist]
    nlinarith [ht0_Icc.2]
  exact (Metric.infDist_le_dist_of_mem hγt0_fr).trans hdist_le

end OMA.P_mo_64417

theorem OMA.solution : type_of% @OMA.S_mo_64417.main :=
  OMA.P_mo_64417.solution
