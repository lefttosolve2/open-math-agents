import OMAStatements.S_mo_248372
import Mathlib

/-!
J G is the squared norm of the real-linear map U ↦ trace (Gᴴ * U), hence differentiable, and
L G (U s t) (U' s t) is the derivative of t ↦ J G (U s t) by the chain rule. The fundamental
theorem of calculus gives the first claim; with fixed endpoints the integral is then constant in s.
-/

open scoped Matrix.Norms.Elementwise in
theorem OMA.solution : type_of% @OMA.S_mo_248372.main := by
  intro n G A B _ a b U w _ hODE hint ha hb
  let ℓ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℂ :=
    (Matrix.traceLinearMap (Fin n) ℝ ℂ).comp (LinearMap.mulLeft ℝ G.conjTranspose)
  have hℓ : Differentiable ℝ ℓ := (LinearMap.toContinuousLinearMap ℓ).differentiable
  have hJ : Differentiable ℝ (OMA.S_mo_248372.J G) := by
    have h1 : OMA.S_mo_248372.J G = fun V => ‖ℓ V‖ ^ 2 := by
      funext V
      exact Complex.normSq_eq_norm_sq _
    rw [h1]
    exact hℓ.norm_sq ℝ
  have hD : ∀ s t, HasDerivAt (fun t => OMA.S_mo_248372.J G (U s t))
      (OMA.S_mo_248372.L G (U s t) ((A + w s t • B) * U s t)) t :=
    fun s t => (hJ (U s t)).hasFDerivAt.comp_hasDerivAt t (hODE s t)
  have h1 : ∀ s, (∫ t in a..b, OMA.S_mo_248372.L G (U s t) ((A + w s t • B) * U s t)) =
      OMA.S_mo_248372.J G (U s b) - OMA.S_mo_248372.J G (U s a) :=
    fun s => intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD s t) (hint s)
  refine ⟨h1, ?_⟩
  have h2 : (fun s => ∫ t in a..b, OMA.S_mo_248372.L G (U s t) ((A + w s t • B) * U s t)) =
      fun _ => OMA.S_mo_248372.J G (U 0 b) - OMA.S_mo_248372.J G (U 0 a) := by
    funext s
    rw [h1 s, ha s, hb s]
  rw [h2]
  exact hasDerivAt_const 0 _
