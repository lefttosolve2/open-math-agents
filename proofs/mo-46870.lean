import OMAStatements.S_mo_46870
import Mathlib

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_46870.main := by
  intro E _ _ _ T hcl hsym hdense
  let S : T.domain →ₗ[ℂ] E := T.toFun + Complex.I • T.domain.subtype
  have hSfun : (⇑S : T.domain → E) = OMA.S_mo_46870.shift T := rfl
  have hdS : DenseRange S := by rw [hSfun]; exact hdense
  have hnorm : ∀ u : T.domain, ‖S u‖ ^ 2 = ‖(u : E)‖ ^ 2 + ‖T u‖ ^ 2 := by
    intro u
    have h1 : S u = T u + Complex.I • (u : E) := rfl
    have h2 : (⟪T u, (u : E)⟫_ℂ).im = 0 := by
      apply Complex.conj_eq_iff_im.mp
      rw [inner_conj_symm]
      exact (hsym u u).symm
    rw [h1, norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul, Complex.norm_I]
    simp [h2]
    ring
  have hbound : ∀ u : T.domain, ‖T.domain.subtype u‖ ≤ 1 * ‖S u‖ := by
    intro u
    rw [one_mul]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [hnorm u]
    simp only [Submodule.subtype_apply]
    nlinarith [sq_nonneg ‖T u‖]
  let R : E →L[ℂ] E := (T.domain.subtype).extendOfNorm S
  have hR : ∀ u : T.domain, R (S u) = (u : E) := fun u =>
    LinearMap.extendOfNorm_eq hdS ⟨1, hbound⟩ u
  have hlt : ∀ u : T.domain, (‖S u‖ < 1 ↔ ‖(u : E)‖ ^ 2 + ‖T u‖ ^ 2 < 1) := by
    intro u
    rw [← hnorm u]
    constructor
    · intro h
      nlinarith [norm_nonneg (S u)]
    · intro h
      nlinarith [norm_nonneg (S u)]
  refine ⟨⟨R, hR, ?_⟩, ?_⟩
  · set D : Set E := {x : E | ∃ u : T.domain, (u : E) = x ∧ ‖(u : E)‖ ^ 2 + ‖T u‖ ^ 2 < 1}
      with hD
    have c1 : D ⊆ R '' Metric.ball (0 : E) 1 := by
      rintro x ⟨u, rfl, hu⟩
      refine ⟨S u, ?_, hR u⟩
      rw [mem_ball_zero_iff]
      exact (hlt u).mpr hu
    have c2 : R '' Metric.ball (0 : E) 1 ⊆ closure D := by
      have h1 : Metric.ball (0 : E) 1 ⊆ closure (Metric.ball (0 : E) 1 ∩ Set.range S) :=
        Dense.open_subset_closure_inter hdS Metric.isOpen_ball
      have h2 : R '' (Metric.ball (0 : E) 1 ∩ Set.range S) ⊆ D := by
        rintro _ ⟨_, ⟨hy, ⟨u, rfl⟩⟩, rfl⟩
        rw [mem_ball_zero_iff] at hy
        exact ⟨u, (hR u).symm, (hlt u).mp hy⟩
      calc R '' Metric.ball (0 : E) 1
          ⊆ R '' closure (Metric.ball (0 : E) 1 ∩ Set.range S) := Set.image_mono h1
        _ ⊆ closure (R '' (Metric.ball (0 : E) 1 ∩ Set.range S)) :=
            image_closure_subset_closure_image R.continuous
        _ ⊆ closure D := closure_mono h2
    have c3 : closure (R '' Metric.ball (0 : E) 1) = closure D :=
      Set.Subset.antisymm (closure_minimal c2 isClosed_closure) (closure_mono c1)
    have c4 : IsCompactOperator R ↔ IsCompact (closure (R '' Metric.ball (0 : E) 1)) :=
      isCompactOperator_iff_isCompact_closure_image_ball (R : E →ₗ[ℂ] E) one_pos
    rw [c4, c3]
    constructor
    · intro h
      exact h.totallyBounded.subset subset_closure
    · intro h
      exact h.closure.isCompact_of_isClosed isClosed_closure
  · intro A C h u
    let Φ : E × E → E × E := fun p => (A p.1, A p.2 + C p.1)
    have hΦc : Continuous Φ := by fun_prop
    have hΦ : Set.MapsTo Φ (T.graph : Set (E × E)) (T.graph : Set (E × E)) := by
      intro p hp
      obtain ⟨y, hy1, hy2⟩ := (T.mem_graph_iff).1 hp
      obtain ⟨v, hv1, hv2⟩ := h y
      refine (T.mem_graph_iff).2 ⟨v, ?_, ?_⟩
      · show (v : E) = A p.1
        rw [hv1, hy1]
      · show T v = A p.2 + C p.1
        rw [hv2, hy1, hy2]
    have hmem : ((u : E), T.closure u) ∈ T.closure.graph := T.closure.mem_graph u
    rw [← hcl.graph_closure_eq_closure_graph] at hmem
    have hmem' : ((u : E), T.closure u) ∈ closure (T.graph : Set (E × E)) := by
      rw [← Submodule.topologicalClosure_coe]
      exact hmem
    have h3 : Φ ((u : E), T.closure u) ∈ closure (T.graph : Set (E × E)) :=
      map_mem_closure hΦc hmem' hΦ
    rw [← Submodule.topologicalClosure_coe] at h3
    have h4 : Φ ((u : E), T.closure u) ∈ T.closure.graph := by
      rw [← hcl.graph_closure_eq_closure_graph]
      exact h3
    obtain ⟨v, hv1, hv2⟩ := (T.closure.mem_graph_iff).1 h4
    exact ⟨v, hv1, hv2⟩
