import OMAStatements.S_arxiv_2207_10072
import Mathlib

namespace OMA.A220710072

open scoped Gradient InnerProductSpace ContDiff

theorem strict_cs {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u g : E) (h : LinearIndependent ℝ ![u, g]) : ⟪u, g⟫_ℝ ^ 2 < ‖u‖ ^ 2 * ‖g‖ ^ 2 := by
  have hu : u ≠ 0 := by
    intro hu0
    have := LinearIndependent.pair_iff.mp h 1 0 (by simp [hu0])
    simp at this
  have hg : g ≠ 0 := by
    intro hg0
    have := LinearIndependent.pair_iff.mp h 0 1 (by simp [hg0])
    simp at this
  have hle : |⟪u, g⟫_ℝ| ≤ ‖u‖ * ‖g‖ := abs_real_inner_le_norm u g
  have hne : |⟪u, g⟫_ℝ| ≠ ‖u‖ * ‖g‖ := by
    intro heq
    have h2 : ‖⟪u, g⟫_ℝ‖ = ‖u‖ * ‖g‖ := by rw [Real.norm_eq_abs]; exact heq
    obtain ⟨r, _, hr⟩ := (norm_inner_eq_norm_iff (𝕜 := ℝ) hu hg).mp h2
    have := LinearIndependent.pair_iff.mp h r (-1) (by rw [hr]; simp)
    simp at this
  have hlt : |⟪u, g⟫_ℝ| < ‖u‖ * ‖g‖ := lt_of_le_of_ne hle hne
  have h0 : 0 ≤ |⟪u, g⟫_ℝ| := abs_nonneg _
  calc ⟪u, g⟫_ℝ ^ 2 = |⟪u, g⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ < (‖u‖ * ‖g‖) ^ 2 := by gcongr
    _ = ‖u‖ ^ 2 * ‖g‖ ^ 2 := by ring

end OMA.A220710072

open scoped Gradient InnerProductSpace ContDiff in
open OMA.A220710072 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_10072.main := by
  intro E _ _ _ f x₀ U hU hx₀ hf hgrad hne hli
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hcb : Metric.closedBall x₀ (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  -- the gradient as a continuous linear image of the derivative
  let T : StrongDual ℝ E →L[ℝ] E :=
    { toFun := (InnerProductSpace.toDual ℝ E).symm
      map_add' := map_add _
      map_smul' := fun c y => by
        rw [LinearIsometryEquiv.map_smulₛₗ]
        simp
      cont := (InnerProductSpace.toDual ℝ E).symm.continuous }
  have hT : ∀ x, ∇ f x = T (fderiv ℝ f x) := fun x => rfl
  have hgradS : ContDiffOn ℝ ∞ (fun x => ∇ f x) U := by
    have h1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y) U :=
      hf.fderiv_of_isOpen hU (by simp)
    simp_rw [hT]
    exact T.contDiff.comp_contDiffOn h1
  let v : E → E := fun x =>
    (x - x₀) - (⟪x - x₀, ∇ f x⟫_ℝ / ‖∇ f x‖ ^ 2) • ∇ f x
  refine ⟨r / 2, by positivity, hcb, v, ?_, ?_⟩
  · have hsub : {x ∈ Metric.closedBall x₀ (r / 2) | f x = f x₀ ∧ x ≠ x₀} ⊆ U :=
      fun x hx => hcb hx.1
    have hg : ContDiffOn ℝ ∞ (fun x => ∇ f x) {x ∈ Metric.closedBall x₀ (r / 2) | f x = f x₀ ∧ x ≠ x₀} :=
      hgradS.mono hsub
    have hu : ContDiffOn ℝ ∞ (fun x : E => x - x₀) {x ∈ Metric.closedBall x₀ (r / 2) | f x = f x₀ ∧ x ≠ x₀} :=
      (contDiff_id.sub contDiff_const).contDiffOn
    have hnz : ∀ x ∈ {x ∈ Metric.closedBall x₀ (r / 2) | f x = f x₀ ∧ x ≠ x₀}, ‖∇ f x‖ ^ 2 ≠ 0 := by
      intro x hx
      have := hne x (hcb hx.1) hx.2.2
      positivity
    refine hu.sub (ContDiffOn.smul ?_ hg)
    refine ContDiffOn.div (hu.inner ℝ hg) ?_ hnz
    exact (hg.norm_sq ℝ)
  · intro x hx hfx hxne
    have hxU : x ∈ U := hcb hx
    have hgx : ∇ f x ≠ 0 := hne x hxU hxne
    have hg2 : ‖∇ f x‖ ^ 2 ≠ 0 := by positivity
    have hgg : ⟪∇ f x, ∇ f x⟫_ℝ = ‖∇ f x‖ ^ 2 := real_inner_self_eq_norm_sq _
    refine ⟨?_, ?_, ?_⟩
    · rw [← inner_gradient_left]
      simp only [v]
      rw [inner_sub_right, inner_smul_right, hgg, real_inner_comm (∇ f x) (x - x₀)]
      field_simp
      ring
    · have hcs := strict_cs (x - x₀) (∇ f x) (hli x hxU hfx hxne)
      simp only [v]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hpos : 0 < ‖∇ f x‖ ^ 2 := by positivity
      have e : (⟪x - x₀, ∇ f x⟫_ℝ / ‖∇ f x‖ ^ 2) * ⟪x - x₀, ∇ f x⟫_ℝ =
          ⟪x - x₀, ∇ f x⟫_ℝ ^ 2 / ‖∇ f x‖ ^ 2 := by ring
      rw [e, sub_pos, div_lt_iff₀ hpos]
      linarith
    · intro w hw1 hw2
      rw [← inner_gradient_left] at hw1
      simp only [v, inner_sub_left, inner_smul_left, hw1, hw2]
      simp
