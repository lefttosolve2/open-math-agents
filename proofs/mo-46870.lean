import OMAStatements.S_mo_46870
import Mathlib

namespace OMA.X_mo_46870

open OMA.S_mo_46870
open scoped InnerProductSpace

lemma shift_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (T : E →ₗ.[ℂ] E)
    (hs : ∀ u v : T.domain, ⟪T u, (v : E)⟫_ℂ = ⟪(u : E), T v⟫_ℂ) (u : T.domain) :
    ‖shift T u‖ ^ 2 = ‖(u : E)‖ ^ 2 + ‖T u‖ ^ 2 := by
  unfold shift
  rw [@norm_add_sq ℂ, norm_smul, Complex.norm_I, one_mul, inner_smul_right]
  have h := hs u u
  have him : (⟪T u, (u : E)⟫_ℂ).im = 0 := by
    have h2 : ⟪(u : E), T u⟫_ℂ = (starRingEnd ℂ) ⟪T u, (u : E)⟫_ℂ := (inner_conj_symm _ _).symm
    rw [h2] at h
    have := congrArg Complex.im h
    rw [Complex.conj_im] at this
    linarith
  have : RCLike.re (Complex.I * ⟪T u, (u : E)⟫_ℂ) = 0 := by simp [Complex.mul_re, him]
  rw [this]
  ring

end OMA.X_mo_46870

open OMA.S_mo_46870 OMA.X_mo_46870 in
open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_46870.main := by
  intro E _ _ _ T hcl hsym hdense
  refine ⟨?_, ?_⟩
  · let e : T.domain →ₗ[ℂ] E := T.toFun + Complex.I • T.domain.subtype
    have he : ∀ u, e u = shift T u := fun u => rfl
    have hfun : (e : T.domain → E) = shift T := funext he
    have hdense' : DenseRange e := by rw [hfun]; exact hdense
    have hbd : ∀ u, ‖T.domain.subtype u‖ ≤ 1 * ‖e u‖ := by
      intro u
      rw [one_mul, he]
      simp only [Submodule.subtype_apply]
      have := shift_norm T hsym u
      nlinarith [norm_nonneg (u : E), norm_nonneg (shift T u), sq_nonneg ‖T u‖]
    let R : E →L[ℂ] E := T.domain.subtype.extendOfNorm e
    have hR : ∀ u, R (shift T u) = u := by
      intro u
      rw [← he]
      exact LinearMap.extendOfNorm_eq hdense' ⟨1, hbd⟩ u
    refine ⟨R, hR, ?_⟩
    have h1 : {x : E | ∃ u : T.domain, (u : E) = x ∧ ‖(u : E)‖ ^ 2 + ‖T u‖ ^ 2 < 1} ⊆
        R '' Metric.ball 0 1 := by
      rintro x ⟨u, rfl, hu⟩
      refine ⟨shift T u, ?_, hR u⟩
      rw [Metric.mem_ball, dist_zero_right]
      have := shift_norm T hsym u
      nlinarith [norm_nonneg (shift T u)]
    have h2 : R '' Metric.ball 0 1 ⊆
        closure {x : E | ∃ u : T.domain, (u : E) = x ∧ ‖(u : E)‖ ^ 2 + ‖T u‖ ^ 2 < 1} := by
      have hb : Metric.ball (0 : E) 1 ⊆ closure (Metric.ball 0 1 ∩ Set.range (shift T)) :=
        Dense.open_subset_closure_inter hdense Metric.isOpen_ball
      calc R '' Metric.ball 0 1 ⊆ R '' closure (Metric.ball 0 1 ∩ Set.range (shift T)) :=
            Set.image_mono hb
        _ ⊆ closure (R '' (Metric.ball 0 1 ∩ Set.range (shift T))) :=
            image_closure_subset_closure_image R.continuous
        _ ⊆ _ := by
            apply closure_mono
            rintro _ ⟨y, ⟨hy, ⟨u, rfl⟩⟩, rfl⟩
            refine ⟨u, (hR u).symm, ?_⟩
            rw [Metric.mem_ball, dist_zero_right] at hy
            have := shift_norm T hsym u
            nlinarith [norm_nonneg (shift T u)]
    have hc := isCompactOperator_iff_isCompact_closure_image_ball (R : E →ₗ[ℂ] E) one_pos
    simp only [ContinuousLinearMap.coe_coe] at hc
    rw [hc]
    constructor
    · intro hK
      exact (totallyBounded_closure.1 hK.totallyBounded).subset h1
    · intro hS
      have : TotallyBounded (R '' Metric.ball 0 1) := (totallyBounded_closure.2 hS).subset h2
      exact (totallyBounded_closure.2 this).isCompact_of_isClosed isClosed_closure
  · intro A C hAC
    have hg : ∀ p ∈ T.graph, ((A p.1, A p.2 + C p.1) : E × E) ∈ T.graph := by
      rintro ⟨x, y⟩ hp
      rw [LinearPMap.mem_graph_iff] at hp ⊢
      obtain ⟨u, hu1, hu2⟩ := hp
      obtain ⟨v, hv1, hv2⟩ := hAC u
      refine ⟨v, ?_, ?_⟩
      · simp only at hu1 ⊢; rw [hv1, hu1]
      · simp only at hu1 hu2 ⊢; rw [hv2, hu1, hu2]
    let Φ : E × E → E × E := fun p => (A p.1, A p.2 + C p.1)
    have hΦ : Continuous Φ := by fun_prop
    intro u
    have hmem : ((u : E), T.closure u) ∈ (T.graph.topologicalClosure : Set (E × E)) := by
      rw [hcl.graph_closure_eq_closure_graph]
      exact LinearPMap.mem_graph _ u
    rw [Submodule.topologicalClosure_coe] at hmem
    have himg : Φ ((u : E), T.closure u) ∈ closure (T.graph : Set (E × E)) := by
      have := image_closure_subset_closure_image hΦ ⟨_, hmem, rfl⟩
      exact closure_mono (by rintro _ ⟨p, hp, rfl⟩; exact hg p hp) this
    have hfin : Φ ((u : E), T.closure u) ∈ T.closure.graph := by
      rw [← hcl.graph_closure_eq_closure_graph]
      change _ ∈ (T.graph.topologicalClosure : Set (E × E))
      rw [Submodule.topologicalClosure_coe]
      exact himg
    rw [LinearPMap.mem_graph_iff] at hfin
    obtain ⟨v, hv1, hv2⟩ := hfin
    exact ⟨v, hv1, hv2⟩
