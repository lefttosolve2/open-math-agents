import OMAStatements.S_mo_332991

namespace OMA.P_mo_332991

open scoped RealInnerProductSpace

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem solution : type_of% @OMA.S_mo_332991.main := by
  intro d n
  constructor
  · refine ⟨fun _ l => EuclideanSpace.single l (1 : ℝ), ?_⟩
    intro v v' h
    funext i
    ext l
    have hl := h i l
    simpa [EuclideanSpace.inner_single_left] using hl
  · intro k hsum q
    have hex : ∃ i : Fin n, k i < d := by
      by_contra hall
      push_neg at hall
      have hle : n * d ≤ ∑ i : Fin n, k i := by
        calc n * d = ∑ _i : Fin n, d := by simp
          _ ≤ ∑ i : Fin n, k i := Finset.sum_le_sum fun i _ => hall i
      omega
    obtain ⟨i, hki⟩ := hex
    let S : Submodule ℝ (E d) := Submodule.span ℝ (Set.range (q i))
    have hfinS : Module.finrank ℝ S < Module.finrank ℝ (E d) := by
      have h1 : Module.finrank ℝ S ≤ k i := by
        calc Module.finrank ℝ S
            = Module.finrank ℝ (LinearMap.range (Fintype.linearCombination ℝ (q i))) := by
                rw [Fintype.range_linearCombination]
          _ ≤ Module.finrank ℝ (Fin (k i) → ℝ) := LinearMap.finrank_range_le _
          _ = k i := by simp
      rw [finrank_euclideanSpace_fin]
      omega
    have hS_ne_top : S ≠ ⊤ := by
      intro htop
      rw [htop, finrank_top] at hfinS
      exact lt_irrefl _ hfinS
    have horth_ne_bot : Sᗮ ≠ ⊥ := by
      intro hbot
      have htop : S = ⊤ := by
        rw [← Submodule.orthogonal_orthogonal S, hbot, Submodule.bot_orthogonal_eq_top]
      exact hS_ne_top htop
    obtain ⟨w, hwS, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne_bot
    let W : Submodule ℝ (E d) := (ℝ ∙ w)ᗮ
    have hW_ne_top : W ≠ ⊤ := by
      intro htop
      have hwW : w ∈ W := by rw [htop]; trivial
      have h0 : ⟪w, w⟫ = 0 := (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hwW)
      exact hw_ne (inner_self_eq_zero.mp h0)
    let R : E d ≃ₗᵢ[ℝ] E d := Submodule.reflection W
    have hR_apply : ∀ x : E d, R x = x - ((2 * ⟪w, x⟫) / ‖w‖ ^ 2) • w := by
      intro x
      have hspan : Wᗮ = ℝ ∙ w := Submodule.orthogonal_orthogonal (ℝ ∙ w)
      have hproj : (W.orthogonalProjection x : E d) = x - (⟪w, x⟫ / ‖w‖ ^ 2) • w := by
        have hnorm_ne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne)
        let v₀ : E d := x - (⟪w, x⟫ / ‖w‖ ^ 2) • w
        have hv₀W : v₀ ∈ W := by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
          simp only [v₀, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp
          ring
        have hxv₀ : x - v₀ ∈ Wᗮ := by
          rw [hspan, Submodule.mem_span_singleton]
          refine ⟨⟪w, x⟫ / ‖w‖ ^ 2, ?_⟩
          simp [v₀]
        have h1 : W.orthogonalProjection x = W.orthogonalProjection (v₀ + (x - v₀)) := by
          congr 1; abel
        rw [h1, map_add, Submodule.orthogonalProjection_mem_subspace_eq_self ⟨v₀, hv₀W⟩,
          Submodule.orthogonalProjection_mem_subspace_orthogonalComplement_eq_zero hxv₀, add_zero]
      rw [show R x = 2 • (W.orthogonalProjection x : E d) - x from Submodule.reflection_apply x, hproj]
      rw [smul_sub, two_smul, two_smul, ← add_smul,
        show ⟪w, x⟫ / ‖w‖ ^ 2 + ⟪w, x⟫ / ‖w‖ ^ 2 = 2 * ⟪w, x⟫ / ‖w‖ ^ 2 by ring]
      abel
    refine ⟨i, W, hW_ne_top, R, ?_⟩
    intro v hv_norm hv_inj hviW hne_R
    let v' : Fin n → E d := Function.update v i (R (v i))
    have hRvi_ne : R (v i) ≠ v i := by
      intro heq
      have hinner0 : ⟪w, v i⟫ = 0 := by
        rw [hR_apply] at heq
        have hsub0 : ((2 * ⟪w, v i⟫) / ‖w‖ ^ 2) • w = 0 := sub_eq_self.mp heq
        rcases smul_eq_zero.mp hsub0 with hc0 | hw0
        · have hnorm_ne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne)
          have h2 : 2 * ⟪w, v i⟫ = 0 := (div_eq_zero_iff.mp hc0).resolve_right hnorm_ne
          linarith
        · exact absurd hw0 hw_ne
      exact hviW (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hinner0)
    refine ⟨v', ?_, ?_, ?_, ?_⟩
    · intro j
      by_cases hji : j = i
      · subst hji; simp [v', hv_norm j]
      · simp [v', hji, hv_norm j]
    · intro j₁ j₂ hj
      by_cases h1 : j₁ = i <;> by_cases h2 : j₂ = i
      · exact h1.trans h2.symm
      · subst h1
        simp only [v', Function.update_self, Function.update_of_ne h2] at hj
        exact absurd hj.symm (hne_R j₂ h2)
      · subst h2
        simp only [v', Function.update_self, Function.update_of_ne h1] at hj
        exact absurd hj (hne_R j₁ h1)
      · simp only [v', Function.update_of_ne h1, Function.update_of_ne h2] at hj
        exact hv_inj hj
    · intro heq
      have := congrFun heq i
      simp only [v', Function.update_self] at this
      exact hRvi_ne this
    · intro j l
      by_cases hji : j = i
      · subst hji
        simp only [v', Function.update_self, hR_apply, inner_sub_right, inner_smul_right]
        have hqw : ⟪q j l, w⟫ = 0 := by
          have hmem : q j l ∈ S := Submodule.subset_span ⟨l, rfl⟩
          exact (Submodule.mem_orthogonal S w).mp hwS (q j l) hmem
        rw [hqw, mul_zero, sub_zero]
      · simp [v', hji]

end OMA.P_mo_332991

theorem OMA.solution : type_of% @OMA.S_mo_332991.main :=
  OMA.P_mo_332991.solution
