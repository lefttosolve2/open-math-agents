import OMAStatements.S_arxiv_2103_07435

open Filter
open scoped InnerProductSpace Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_07435.main := by
  intro H _ _ _ e he P hP hweak f
  let θ : H := ⟪e, f⟫_ℝ • e
  have hee : ⟪e, e⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hθ_norm : ⟪θ, θ⟫_ℝ = ⟪e, f⟫_ℝ ^ 2 := by
    simp only [θ, inner_smul_left, inner_smul_right, hee, mul_one, starRingEnd_apply, star_trivial]
    ring
  have hPθ : ∀ j : ℕ, P j θ = θ := fun j => by
    simp only [θ, map_smul, hP j]
  have hinner_θ : ⟪f, ⟪e, f⟫_ℝ • e⟫_ℝ = ⟪e, f⟫_ℝ ^ 2 := by
    rw [inner_smul_right, real_inner_comm f e, sq]
  have ht1 : Tendsto (fun j => ⟪P j f, P j f⟫_ℝ) atTop (𝓝 (⟪e, f⟫_ℝ ^ 2)) := by
    have hfun : (fun j => ⟪P j f, P j f⟫_ℝ) = (fun j => ⟪f, (P j).adjoint (P j f)⟫_ℝ) := by
      funext j
      exact (ContinuousLinearMap.adjoint_inner_right (P j) f (P j f)).symm
    rw [hfun, ← hinner_θ]
    exact hweak f f
  have ht2 : Tendsto (fun j => ⟪P j f, θ⟫_ℝ) atTop (𝓝 (⟪e, f⟫_ℝ ^ 2)) := by
    have hfun : (fun j => ⟪P j f, θ⟫_ℝ) = (fun j => ⟪f, (P j).adjoint (P j θ)⟫_ℝ) := by
      funext j
      calc
        ⟪P j f, θ⟫_ℝ = ⟪P j f, P j θ⟫_ℝ := by rw [hPθ j]
        _ = ⟪f, (P j).adjoint (P j θ)⟫_ℝ :=
          (ContinuousLinearMap.adjoint_inner_right (P j) f (P j θ)).symm
    have heθ : ⟪e, θ⟫_ℝ = ⟪e, f⟫_ℝ := by
      simp only [θ, inner_smul_right, hee, mul_one]
    rw [hfun, ← hinner_θ, ← heθ]
    exact hweak f θ
  have hsq : Tendsto (fun j => ‖P j f - θ‖ ^ 2) atTop (𝓝 0) := by
    have hfun : (fun j => ‖P j f - θ‖ ^ 2) =
        (fun j => ⟪P j f, P j f⟫_ℝ - 2 * ⟪P j f, θ⟫_ℝ + ⟪θ, θ⟫_ℝ) := by
      funext j
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (P j f), ← real_inner_self_eq_norm_sq θ]
    have hlim : ⟪e, f⟫_ℝ ^ 2 - 2 * ⟪e, f⟫_ℝ ^ 2 + ⟪θ, θ⟫_ℝ = (0 : ℝ) := by
      rw [hθ_norm]
      ring
    rw [hfun, ← hlim]
    exact ((ht1.sub (ht2.const_mul 2)).add_const ⟪θ, θ⟫_ℝ)
  have hnorm : Tendsto (fun j => ‖P j f - θ‖) atTop (𝓝 0) := by
    have hfun : (fun j => ‖P j f - θ‖) = (fun j => Real.sqrt (‖P j f - θ‖ ^ 2)) := by
      funext j
      exact (Real.sqrt_sq (norm_nonneg _)).symm
    rw [hfun, ← Real.sqrt_zero]
    exact Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  exact tendsto_iff_norm_sub_tendsto_zero.2 hnorm
