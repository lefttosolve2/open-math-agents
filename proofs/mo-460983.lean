import OMAStatements.S_mo_460983

/-!
Proof for mo-460983 (the operator `A A_D^{-1}`).

By hypothesis `R f` solves the weak Dirichlet problem with right-hand side `f`, i.e.
`weakExpression b g (R f) = asLoad f`. Hence `A A_D^{-1}` acts as the identity on `L^2(O)`:
take `T = id` (norm at most one). On `L^2(ℝ^d)`, restriction followed by zero extension is
multiplication by the indicator of `O`, which we build as `T₀` with operator norm at most one
(pointwise `‖1_O f‖ ≤ ‖f‖`). Restricting `T₀ f` back to `O` gives the same element as
restricting `f`, so the weak identity transfers.
-/

namespace OMA.S_mo_460983
open MeasureTheory

theorem solution_aux (d n : ℕ) (O : Set (Point d)) (hO : MeasurableSet O)
    (𝕜 : Type) [RCLike 𝕜] :
    ∃ T₀ : AmbientL2 d 𝕜 n →L[𝕜] AmbientL2 d 𝕜 n, ‖T₀‖ ≤ 1 ∧
      (∀ f, restrictTo O 𝕜 (T₀ f) = restrictTo O 𝕜 f) ∧
      (∀ f, T₀ f =ᵐ[volume] O.indicator f) := by
  classical
  let L : AmbientL2 d 𝕜 n →ₗ[𝕜] AmbientL2 d 𝕜 n :=
    { toFun := fun f => ((Lp.memLp f).indicator hO).toLp _
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [((Lp.memLp (f + g)).indicator hO).coeFn_toLp,
          ((Lp.memLp f).indicator hO).coeFn_toLp, ((Lp.memLp g).indicator hO).coeFn_toLp,
          Lp.coeFn_add f g,
          Lp.coeFn_add (((Lp.memLp f).indicator hO).toLp _)
            (((Lp.memLp g).indicator hO).toLp _)] with x h1 h2 h3 h4 h5
        rw [h5, Pi.add_apply, h1, h2, h3, Set.indicator_apply, Set.indicator_apply,
          Set.indicator_apply, h4]
        split_ifs <;> simp
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [((Lp.memLp (c • f)).indicator hO).coeFn_toLp,
          ((Lp.memLp f).indicator hO).coeFn_toLp,
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c (((Lp.memLp f).indicator hO).toLp _)] with x h1 h2 h4 h5
        rw [RingHom.id_apply, h5, Pi.smul_apply, h1, h2, Set.indicator_apply,
          Set.indicator_apply, h4]
        split_ifs <;> simp }
  have hL : ∀ f, L f =ᵐ[volume] O.indicator f := fun f =>
    ((Lp.memLp f).indicator hO).coeFn_toLp
  refine ⟨L.mkContinuous 1 ?_, ?_, ?_, ?_⟩
  · intro f
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hL f] with x hx
    rw [hx, Set.indicator_apply]
    split_ifs <;> simp
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun f => by
      rw [one_mul]
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hL f] with x hx
      rw [LinearMap.mkContinuous_apply, hx, Set.indicator_apply]
      split_ifs <;> simp)
  · intro f
    apply Lp.ext
    filter_upwards [LpToLpRestrictCLM_coeFn 𝕜 O (L f), LpToLpRestrictCLM_coeFn 𝕜 O f,
      ae_restrict_of_ae (hL f), ae_restrict_mem hO] with x h1 h2 h3 h4
    simp only [restrictTo, LinearMap.mkContinuous_apply] at *
    rw [h1, h2, h3, Set.indicator_of_mem h4]
  · intro f
    exact hL f

end OMA.S_mo_460983

open OMA.S_mo_460983 in
theorem OMA.solution : type_of% @OMA.S_mo_460983.main := by
  intro d n m O hO 𝕜 _ b g _ _ R hR
  obtain ⟨T₀, hT₀n, hT₀r, hT₀i⟩ := solution_aux d n O hO.1.measurableSet 𝕜
  refine ⟨ContinuousLinearMap.id 𝕜 _, T₀, ContinuousLinearMap.norm_id_le, hT₀n, rfl,
    fun f => hR f, fun f => ?_, hT₀i⟩
  rw [hT₀r]
  exact hR _
