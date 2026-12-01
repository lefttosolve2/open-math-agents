import OMAStatements.S_arxiv_2610_00275

/-!
Proof. Lemma 6.4: for `‖y - x‖ ≤ δ` the gradient bound gives `‖∇f(y) - ∇f(x)‖ ≤ Hδ`, so the
Goldstein set lies in the closed ball of radius `Hδ` about `∇f(x)` (a closed convex set), and every
`g` in it has `‖∇f(x)‖ ≤ ‖g‖ + Hδ`. Proposition 4.3 instance: with `a = min(L₀, Δ/R) > ε` and
`v = -a e₀`, the affine function `f(x) = ⟨v, x - x₀⟩` has constant gradient `v` of norm `a`, so its
Goldstein set is `{v}`, it is `a`-Lipschitz, and `f(x₀) - f(x) ≤ a R ≤ Δ` on the query ball.
-/

open OMA.S_arxiv_2610_00275

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_00275.main := by
  refine ⟨?_, ?_⟩
  · intro d f H δ _ hH hlip hδ x
    have hsub : goldstein f δ x ⊆ Metric.closedBall (gradient f x) (H * δ) := by
      apply closure_minimal _ Metric.isClosed_closedBall
      apply convexHull_min _ (convex_closedBall _ _)
      rintro _ ⟨y, hy, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      exact le_trans (hlip y x) (mul_le_mul_of_nonneg_left hy hH)
    have hne : (goldstein f δ x).Nonempty :=
      ⟨gradient f x, subset_closure (subset_convexHull ℝ _
        ⟨x, Metric.mem_closedBall_self hδ.le, rfl⟩)⟩
    have := (Metric.le_infDist (x := (0 : EuclideanSpace ℝ (Fin d))) (r := ‖gradient f x‖ - H * δ)
      hne).2 (by
        intro g hg
        have h1 := hsub hg
        rw [Metric.mem_closedBall, dist_eq_norm] at h1
        rw [dist_zero_left]
        have h2 : ‖gradient f x‖ ≤ ‖g‖ + ‖gradient f x - g‖ := by
          calc ‖gradient f x‖ = ‖g + (gradient f x - g)‖ := by rw [add_sub_cancel]
            _ ≤ _ := norm_add_le _ _
        rw [norm_sub_rev] at h2
        linarith)
    unfold goldsteinResidual
    linarith
  · intro d L₀ ε Δ R δ x₀ hd hε hεL hR hRΔ hδ
    set a := min L₀ (Δ / R) with ha
    have hεΔ : ε < Δ / R := by
      rw [lt_div_iff₀ hR]
      rw [lt_div_iff₀ hε] at hRΔ
      linarith
    have haε : ε < a := lt_min hεL hεΔ
    have ha0 : 0 < a := lt_trans hε haε
    set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1 with he
    have hen : ‖e‖ = 1 := by simp [he]
    set v : EuclideanSpace ℝ (Fin d) := (-a) • e with hv
    have hvn : ‖v‖ = a := by
      rw [hv, norm_smul, hen, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos ha0]
    set L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v with hL
    have hLapp : ∀ y, L y = inner ℝ v y := fun y => by
      rw [hL, InnerProductSpace.toDual_apply_apply]
    have hgrad : ∀ y, gradient (fun x => L x - L x₀) y = v := fun y => by
      apply HasGradientAt.gradient
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt.sub_const _
    refine ⟨fun x => L x - L x₀, ?_, ?_, ?_, ?_, ?_⟩
    · exact (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.sub contDiff_const
    · intro H hH x y
      rw [hgrad, hgrad, sub_self, norm_zero]
      positivity
    · intro x y
      have : L x - L x₀ - (L y - L x₀) = inner ℝ v (x - y) := by
        rw [inner_sub_right, ← hLapp, ← hLapp]; ring
      rw [this]
      calc |inner ℝ v (x - y)| ≤ ‖v‖ * ‖x - y‖ := abs_real_inner_le_norm _ _
        _ ≤ L₀ * ‖x - y‖ := by
          rw [hvn]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
    · intro x hx
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      have : L x₀ - L x₀ - (L x - L x₀) = inner ℝ v (x₀ - x) := by
        rw [inner_sub_right, ← hLapp, ← hLapp]; ring
      rw [this]
      have h1 : inner ℝ v (x₀ - x) ≤ ‖v‖ * ‖x₀ - x‖ := real_inner_le_norm _ _
      rw [norm_sub_rev, hvn] at h1
      have h2 : a * ‖x - x₀‖ ≤ (Δ / R) * R :=
        mul_le_mul (min_le_right _ _) hx (norm_nonneg _) (le_trans ha0.le (min_le_right _ _))
      rw [div_mul_cancel₀ _ hR.ne'] at h2
      linarith
    · intro x
      have hG : goldstein (fun x => L x - L x₀) δ x = {v} := by
        unfold goldstein
        have : gradient (fun x => L x - L x₀) '' Metric.closedBall x δ = {v} := by
          rw [show gradient (fun x => L x - L x₀) = fun _ => v from funext hgrad]
          exact Set.Nonempty.image_const ⟨x, Metric.mem_closedBall_self hδ.le⟩ v
        rw [this, convexHull_singleton, closure_singleton]
      refine ⟨?_, ?_⟩
      · unfold goldsteinResidual
        rw [hG, Metric.infDist_singleton, dist_zero_left, hvn]
        exact haε
      · rw [hgrad, hvn]; exact haε
