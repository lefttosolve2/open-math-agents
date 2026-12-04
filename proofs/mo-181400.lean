import OMAStatements.S_mo_181400

open OMA.S_mo_181400
open scoped InnerProductSpace ContDiff
open MeasureTheory Set ContinuousLinearMap

theorem OMA.solution : type_of% @OMA.S_mo_181400.main := by
  intro V H _ _ _ _ _ _ i hd
  have hinner (x y : V) : ⟪(i.adjoint ∘L i) x, y⟫_ℝ = ⟪i x, i y⟫_ℝ := by
    change ⟪i.adjoint (i x), y⟫_ℝ = ⟪i x, i y⟫_ℝ
    exact adjoint_inner_left i y (i x)
  have hEq : (i.adjoint ∘L i) = 1 ↔ ∀ x y : V, ⟪i x, i y⟫_ℝ = ⟪x, y⟫_ℝ := by
    constructor
    · intro h x y
      rw [← hinner, h]
      rfl
    · intro h
      apply ContinuousLinearMap.ext
      intro x
      change (i.adjoint ∘L i) x = x
      have hh (y : V) : ⟪(i.adjoint ∘L i) x, y⟫_ℝ = ⟪x, y⟫_ℝ :=
        (hinner x y).trans (h x y)
      have hz : ⟪(i.adjoint ∘L i) x - x, (i.adjoint ∘L i) x - x⟫_ℝ = 0 := by
        rw [inner_sub_left, hh, sub_self]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)
  have hIso : (∀ x y : V, ⟪i x, i y⟫_ℝ = ⟪x, y⟫_ℝ) ↔ Isometry i := by
    constructor
    · intro h
      have hn (x : V) : ‖i x‖ = ‖x‖ := by
        have hx := h x x
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hx
        nlinarith [norm_nonneg (i x), norm_nonneg x]
      apply Isometry.of_dist_eq
      intro x y
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, hn]
    · intro hi
      have hn (x : V) : ‖i x‖ = ‖x‖ := by
        simpa only [map_zero, dist_zero_right] using hi.dist_eq x 0
      let f : V →ₗᵢ[ℝ] H := { i.toLinearMap with norm_map' := hn }
      intro x y
      exact f.inner_map_map x y
  refine ⟨?_, hEq.trans hIso, ?_⟩
  · intro u du
    simp only [weakTimeDerivative, hinner]
  · classical
    intro hn
    by_contra! h
    have hc : IsClosed (Set.range i) := (hIso.mp h).isClosedEmbedding.isClosed_range
    have hr := hd.closure_range
    rw [hc.closure_eq, Set.range_eq_univ] at hr
    exact hn hr
