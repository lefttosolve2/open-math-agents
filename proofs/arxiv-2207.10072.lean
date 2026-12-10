import OMAStatements.S_arxiv_2207_10072
import Mathlib

/-!
Take the closed ball of radius ε/2 inside U and the field
v x = (x - x₀) - (⟪x - x₀, ∇ f x⟫ / ⟪∇ f x, ∇ f x⟫) • ∇ f x,
the orthogonal projection of x - x₀ on the kernel of the differential. It is smooth where the
gradient does not vanish, it is killed by the differential, its inner product with x - x₀ is
‖v x‖² > 0 by linear independence, and it is orthogonal to every w orthogonal to both vectors.
-/

open scoped Gradient InnerProductSpace ContDiff in
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_10072.main := by
  intro E _ _ _ f x₀ U hU hx₀ hf _ hne hli
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hsub : Metric.closedBall x₀ (ε / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hfd : ∀ x w, fderiv ℝ f x w = ⟪∇ f x, w⟫_ℝ := by
    intro x w
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  have hg : ContDiffOn ℝ ∞ (fun x => ∇ f x) U :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (hf.fderiv_of_isOpen hU (m := ∞) (by simp))
  have hSU : {x ∈ Metric.closedBall x₀ (ε / 2) | f x = f x₀ ∧ x ≠ x₀} ⊆ U :=
    fun x hx => hsub hx.1
  have hgS : ContDiffOn ℝ ∞ (fun x => ∇ f x)
      {x ∈ Metric.closedBall x₀ (ε / 2) | f x = f x₀ ∧ x ≠ x₀} := hg.mono hSU
  have hd : ContDiffOn ℝ ∞ (fun x : E => x - x₀)
      {x ∈ Metric.closedBall x₀ (ε / 2) | f x = f x₀ ∧ x ≠ x₀} :=
    contDiffOn_id.sub contDiffOn_const
  have hpos : ∀ x ∈ {x ∈ Metric.closedBall x₀ (ε / 2) | f x = f x₀ ∧ x ≠ x₀},
      ⟪∇ f x, ∇ f x⟫_ℝ ≠ 0 := fun x hx =>
    (real_inner_self_pos.mpr (hne x (hSU hx) hx.2.2)).ne'
  refine ⟨ε / 2, by positivity, hsub,
    fun x => (x - x₀) - (⟪x - x₀, ∇ f x⟫_ℝ / ⟪∇ f x, ∇ f x⟫_ℝ) • ∇ f x, ?_, ?_⟩
  · exact hd.sub (((hd.inner ℝ hgS).div (hgS.inner ℝ hgS) hpos).smul hgS)
  · intro x hx hfx hxne
    have hxU : x ∈ U := hsub hx
    have hgne := hne x hxU hxne
    have hlin := hli x hxU hfx hxne
    beta_reduce
    simp only [hfd x]
    generalize ∇ f x = g at hgne hlin ⊢
    generalize x - x₀ = d at hlin ⊢
    obtain ⟨c, hc⟩ : ∃ c, ⟪d, g⟫_ℝ / ⟪g, g⟫_ℝ = c := ⟨_, rfl⟩
    rw [hc]
    have hgg : 0 < ⟪g, g⟫_ℝ := real_inner_self_pos.mpr hgne
    have hcg : c * ⟪g, g⟫_ℝ = ⟪d, g⟫_ℝ := by
      rw [← hc]
      exact div_mul_cancel₀ _ hgg.ne'
    have h1 : ⟪g, d - c • g⟫_ℝ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, hcg, real_inner_comm, sub_self]
    have hw : d - c • g ≠ 0 := by
      intro h0
      have := (LinearIndependent.pair_iff.mp hlin) 1 (-c)
        (by rw [one_smul, neg_smul, ← sub_eq_add_neg, h0])
      exact one_ne_zero this.1
    refine ⟨h1, ?_, ?_⟩
    · have : ⟪d, d - c • g⟫_ℝ = ⟪d - c • g, d - c • g⟫_ℝ := by
        rw [inner_sub_left, real_inner_smul_left, h1, mul_zero, sub_zero]
      rw [this]
      exact real_inner_self_pos.mpr hw
    · intro w hw1 hw2
      rw [inner_sub_left, real_inner_smul_left, hw1, hw2, mul_zero, sub_zero]
