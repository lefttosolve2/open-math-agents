import OMAStatements.S_mo_46870

open OMA.S_mo_46870
open scoped InnerProductSpace

private lemma norm_shift_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →ₗ.[ℂ] E) (hsym : ∀ u v : T.domain, ⟪T u, (v : E)⟫_ℂ = ⟪(u : E), T v⟫_ℂ)
    (u : T.domain) :
    ‖shift T u‖ ^ 2 = ‖(u : E)‖ ^ 2 + ‖T u‖ ^ 2 := by
  have him : (⟪T u, (u : E)⟫_ℂ).im = 0 := by
    have hconj : starRingEnd ℂ ⟪T u, (u : E)⟫_ℂ = ⟪T u, (u : E)⟫_ℂ := by
      rw [inner_conj_symm, hsym u u]
    have him' := congrArg Complex.im hconj
    rw [Complex.conj_im] at him'
    linarith
  have hre : RCLike.re ⟪T u, Complex.I • (u : E)⟫_ℂ = 0 := by
    rw [inner_smul_right, RCLike.re_to_complex]
    simp [Complex.mul_re, him]
  have hnormI : ‖Complex.I • (u : E)‖ = ‖(u : E)‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
  calc
    ‖shift T u‖ ^ 2 = ‖T u + Complex.I • (u : E)‖ ^ 2 := rfl
    _ = ‖T u‖ ^ 2 + 2 * RCLike.re ⟪T u, Complex.I • (u : E)⟫_ℂ + ‖Complex.I • (u : E)‖ ^ 2 :=
      norm_add_sq (T u) (Complex.I • (u : E))
    _ = ‖(u : E)‖ ^ 2 + ‖T u‖ ^ 2 := by rw [hre, hnormI]; ring

private def shiftLinearMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →ₗ.[ℂ] E) : T.domain →ₗ[ℂ] E where
  toFun := shift T
  map_add' u v := by
    change T.toFun (u + v) + Complex.I • ((u + v : T.domain) : E) =
      (T.toFun u + Complex.I • (u : E)) + (T.toFun v + Complex.I • (v : E))
    rw [T.toFun.map_add, Submodule.coe_add, smul_add]
    abel
  map_smul' c u := by
    change T.toFun (c • u) + Complex.I • ((c • u : T.domain) : E) =
      c • (T.toFun u + Complex.I • (u : E))
    rw [T.toFun.map_smul, SetLike.val_smul, smul_add, smul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_46870.main := by
  intro E _ _ _ T hT hsym hd
  refine ⟨?_, ?_⟩
  · let e : T.domain →ₗ[ℂ] E := shiftLinearMap T
    have he_dense : DenseRange e := hd
    have he_norm : ∃ C : ℝ, ∀ u : T.domain, ‖T.domain.subtype u‖ ≤ C * ‖e u‖ := by
      refine ⟨1, fun u => ?_⟩
      rw [one_mul]
      have hsq : ‖(u : E)‖ ^ 2 ≤ ‖shift T u‖ ^ 2 := by
        rw [norm_shift_sq T hsym u]
        exact le_add_of_nonneg_right (sq_nonneg _)
      exact abs_le_of_sq_le_sq' hsq (norm_nonneg _) |>.2
    let R : E →L[ℂ] E := T.domain.subtype.extendOfNorm e
    have hR_eq : ∀ u : T.domain, R (shift T u) = (u : E) := fun u =>
      LinearMap.extendOfNorm_eq he_dense he_norm u
    refine ⟨R, hR_eq, ?_⟩
    let S : Set E := {x : E | ∃ u : T.domain, (u : E) = x ∧ ‖(u : E)‖ ^ 2 + ‖T u‖ ^ 2 < 1}
    have hS_eq : S = R '' (Set.range (shift T) ∩ Metric.ball 0 1) := by
      ext x
      constructor
      · rintro ⟨u, rfl, hu⟩
        refine ⟨shift T u, ⟨⟨u, rfl⟩, ?_⟩, hR_eq u⟩
        rw [Metric.mem_ball, dist_zero_right]
        have hsq : ‖shift T u‖ ^ 2 < 1 ^ 2 := by
          rw [norm_shift_sq T hsym u, one_pow]
          exact hu
        exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq
      · rintro ⟨_, ⟨⟨u, rfl⟩, hy⟩, rfl⟩
        rw [Metric.mem_ball, dist_zero_right] at hy
        refine ⟨u, (hR_eq u).symm, ?_⟩
        rw [← norm_shift_sq T hsym u]
        have h1 : ‖shift T u‖ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hy (norm_nonneg _) two_ne_zero
        simpa using h1
    change IsCompactOperator R ↔ TotallyBounded S
    rw [hS_eq]
    constructor
    · intro hR_comp
      obtain ⟨K, hK_comp, hK_sub⟩ := hR_comp.image_ball_subset_compact 1
      exact hK_comp.totallyBounded.subset ((Set.image_mono Set.inter_subset_right).trans hK_sub)
    · intro hS_tb
      rw [isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image]
      refine ⟨Metric.ball 0 1, Metric.ball_mem_nhds 0 zero_lt_one, ?_⟩
      have h_sub_closure : Metric.ball (0 : E) 1 ⊆ closure (Set.range (shift T) ∩ Metric.ball 0 1) := by
        intro y hy
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨z, ⟨hzU, hzB⟩, hzR⟩ :=
          hd.inter_open_nonempty (Metric.ball y ε ∩ Metric.ball 0 1)
            (Metric.isOpen_ball.inter Metric.isOpen_ball)
            ⟨y, Metric.mem_ball_self hε, hy⟩
        exact ⟨z, ⟨hzR, hzB⟩, dist_comm y z ▸ hzU⟩
      have h_img_sub : R '' Metric.ball 0 1 ⊆ closure (R '' (Set.range (shift T) ∩ Metric.ball 0 1)) :=
        (Set.image_mono h_sub_closure).trans (image_closure_subset_closure_image R.continuous)
      have h_tb : TotallyBounded (closure (R '' Metric.ball 0 1)) :=
        (hS_tb.closure.subset h_img_sub).closure
      exact isCompact_iff_totallyBounded_isComplete.mpr ⟨h_tb, isClosed_closure.isComplete⟩
  · intro A C hAC u
    let Φ : E × E → E × E := fun p => (A p.1, A p.2 + C p.1)
    have hΦ_cont : Continuous Φ := by fun_prop
    have hΦ_img : Φ '' (T.graph : Set (E × E)) ⊆ (T.graph : Set (E × E)) := by
      rintro _ ⟨p, hp, rfl⟩
      rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hp ⊢
      obtain ⟨w, hw1, hw2⟩ := hp
      obtain ⟨v, hv1, hv2⟩ := hAC w
      refine ⟨v, ?_, ?_⟩
      · simp [Φ, hv1, hw1]
      · simp [Φ, hv2, hw1, hw2]
    have hu_mem : ((u : E), T.closure u) ∈ closure (T.graph : Set (E × E)) := by
      have hm := T.closure.mem_graph u
      rw [← SetLike.mem_coe, ← hT.graph_closure_eq_closure_graph,
        Submodule.topologicalClosure_coe] at hm
      exact hm
    have hΦ_mem : (A u, A (T.closure u) + C u) ∈ (T.closure.graph : Set (E × E)) := by
      rw [← hT.graph_closure_eq_closure_graph, Submodule.topologicalClosure_coe]
      change Φ ((u : E), T.closure u) ∈ closure (T.graph : Set (E × E))
      exact closure_mono hΦ_img
        (image_closure_subset_closure_image hΦ_cont (Set.mem_image_of_mem Φ hu_mem))
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hΦ_mem
    exact hΦ_mem
