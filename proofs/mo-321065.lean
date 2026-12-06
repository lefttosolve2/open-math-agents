import OMAStatements.S_mo_321065

open Filter Topology Metric in
theorem OMA.solution : type_of% @OMA.S_mo_321065.main := by
  intro H _ _ _ M _ _ n L hL hch
  classical
  choose p v hp0 hpn hv hvL using hch
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover
    (fun x => p x '' Metric.ball 0 (1/16 : ℝ)) hpn
  have : ∀ x, FiniteDimensional ℂ (L x) := fun x => (hL x).2
  have key : ∀ ξ ∈ (t.sup L)ᗮ, ∀ y, ∀ w ∈ L y, inner ℂ ξ w = 0 := by
    intro ξ hξ
    set S : Set ℝ := {r | ∃ y, ∃ w ∈ L y, ‖w‖ = 1 ∧ r = ‖inner ℂ ξ w‖} with hS
    have hSb : BddAbove S := ⟨‖ξ‖, by
      rintro r ⟨y, w, hw, hw1, rfl⟩
      calc ‖inner ℂ ξ w‖ ≤ ‖ξ‖ * ‖w‖ := norm_inner_le_norm _ _
        _ = ‖ξ‖ := by rw [hw1, mul_one]⟩
    set m := sSup S with hm
    have hm0 : 0 ≤ m :=
      Real.sSup_nonneg (by rintro r ⟨y, w, hw, hw1, rfl⟩; exact norm_nonneg _)
    have hbound : ∀ y, ∀ w ∈ L y, ‖inner ℂ ξ w‖ ≤ m * ‖w‖ := by
      intro y w hw
      by_cases hw0 : w = 0
      · simp [hw0]
      have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have h1 : ‖inner ℂ ξ (((‖w‖⁻¹ : ℝ) : ℂ) • w)‖ ≤ m :=
        le_csSup hSb ⟨y, _, (L y).smul_mem _ hw, by
          rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'], rfl⟩
      rw [inner_smul_right, norm_mul, Complex.norm_real, norm_inv, norm_norm] at h1
      rw [inv_mul_le_iff₀ hn] at h1
      linarith
    have hquarter : ∀ r ∈ S, r ≤ m / 4 := by
      rintro r ⟨y, w, hw, hw1, rfl⟩
      have hy : y ∈ ⋃ x ∈ t, p x '' ball 0 (1/16 : ℝ) := by rw [ht]; trivial
      simp only [Set.mem_iUnion] at hy
      obtain ⟨x, hxt, z0, hz0, rfl⟩ := hy
      have hz0' : z0 ∈ ball (0 : Fin n → ℂ) 1 := ball_subset_ball (by norm_num) hz0
      obtain ⟨hv1, hv2, hv3⟩ := hvL x z0 hz0'
      have hvne : v x z0 ≠ 0 := by
        intro h
        rw [h, norm_zero] at hv2
        linarith
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v x z0, hv1⟩ : L (p x z0))
        (by simpa [Subtype.ext_iff] using hvne)).mp (hL _).1 ⟨w, hw⟩
      have hc' : c • v x z0 = w := congrArg Subtype.val hc
      have hcn : ‖c‖ ≤ 2 := by
        have : ‖c‖ * ‖v x z0‖ = 1 := by rw [← norm_smul, hc', hw1]
        nlinarith [norm_nonneg c]
      have hmaps : ∀ τ ∈ ball (0 : ℂ) 16, τ • z0 ∈ ball (0 : Fin n → ℂ) 1 := by
        intro τ hτ
        rw [mem_ball_zero_iff] at hτ hz0 ⊢
        rw [norm_smul]
        nlinarith [norm_nonneg τ, norm_nonneg z0]
      have hd : DifferentiableOn ℂ (fun τ : ℂ => inner ℂ ξ (v x (τ • z0))) (ball 0 16) := by
        have h1 : DifferentiableOn ℂ (fun τ : ℂ => v x (τ • z0)) (ball 0 16) :=
          (hv x).comp (by fun_prop) hmaps
        exact (innerSL ℂ ξ).differentiable.comp_differentiableOn h1
      have h0 : (fun τ : ℂ => inner ℂ ξ (v x (τ • z0))) 0 = 0 := by
        simp only [zero_smul]
        have h2 := (hvL x 0 (mem_ball_self one_pos)).1
        rw [hp0] at h2
        exact Submodule.inner_left_of_mem_orthogonal (Finset.le_sup (f := L) hxt h2) hξ
      have hmp : Set.MapsTo (fun τ : ℂ => inner ℂ ξ (v x (τ • z0))) (ball 0 16)
          (closedBall ((fun τ : ℂ => inner ℂ ξ (v x (τ • z0))) 0) (2 * m)) := by
        intro τ hτ
        rw [h0, mem_closedBall_zero_iff]
        obtain ⟨g1, g2, g3⟩ := hvL x _ (hmaps τ hτ)
        calc ‖inner ℂ ξ (v x (τ • z0))‖ ≤ m * ‖v x (τ • z0)‖ := hbound _ _ g1
          _ ≤ m * 2 := mul_le_mul_of_nonneg_left g3 hm0
          _ = 2 * m := by ring
      have hsch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmp
        (show (1 : ℂ) ∈ ball (0 : ℂ) 16 by rw [mem_ball_zero_iff]; norm_num)
      have h0' : inner ℂ ξ (v x ((0 : ℂ) • z0)) = 0 := h0
      rw [h0'] at hsch
      simp only [one_smul, dist_zero_right, norm_one, mul_one] at hsch
      rw [← hc', inner_smul_right, norm_mul]
      nlinarith [norm_nonneg c, norm_nonneg (inner ℂ ξ (v x z0))]
    have hm4 : m ≤ m / 4 := Real.sSup_le hquarter (by linarith)
    have hmz : m = 0 := by linarith
    intro y w hw
    have := hbound y w hw
    rw [hmz, zero_mul] at this
    exact norm_le_zero_iff.mp this
  refine ⟨t.sup L, inferInstance, ?_⟩
  intro y w hw
  rw [← Submodule.orthogonal_orthogonal (t.sup L), Submodule.mem_orthogonal]
  intro u hu
  exact key u hu y w hw
