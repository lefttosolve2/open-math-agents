import OMAStatements.S_mo_286182

-- Problem: Justification for using polar coordinate with Riemannian metric
-- Upstream: formal-conjectures statements/mo-286182.lean:0 (declaration OMA.S_mo_286182.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
The polar map `(r, θ) ↦ r • ω θ` has derivative `(s, w) ↦ r • Dω(a) w + s • ω a` at `(r, a)`.
At `r = 0` the pulled-back metric is `G 0 (u₁ ω a) (v₁ ω a) = u₁ v₁ ‖ω a‖² = u₁ v₁`. The map
`r ↦ G (r • ω a) (r • Dω u₂ + u₁ ω a) (r • Dω v₂ + v₁ ω a)` is continuous at `0` (continuity of
`G` at `0` and of evaluation of continuous bilinear maps), giving the limit.
-/

open Filter Topology OMA.S_mo_286182 in
theorem OMA.solution : type_of% @OMA.S_mo_286182.main := by
  intro n _ G hG hG0 ω a hω hωa u v
  have hωd : HasFDerivAt ω (fderiv ℝ ω a) a :=
    (hω.differentiableAt (by norm_num)).hasFDerivAt
  have hD : ∀ (r : ℝ) (w : ℝ × E n),
      fderiv ℝ (polar ω) (r, a) w = r • fderiv ℝ ω a w.2 + w.1 • ω a := by
    intro r w
    have h1 : HasFDerivAt (fun p : ℝ × E n => ω p.2)
        ((fderiv ℝ ω a).comp (ContinuousLinearMap.snd ℝ ℝ (E n))) (r, a) :=
      hωd.comp (r, a) hasFDerivAt_snd
    have h2 := (hasFDerivAt_fst (p := (r, a))).smul h1
    have h3 : fderiv ℝ (polar ω) (r, a) =
        (r, a).1 • (fderiv ℝ ω a).comp (ContinuousLinearMap.snd ℝ ℝ (E n)) +
          (ContinuousLinearMap.fst ℝ ℝ (E n)).smulRight (ω (r, a).2) := h2.fderiv
    rw [h3]
    simp
  have hF : (fun r : ℝ => polarMetric G ω (r, a) u v) = fun r =>
      G (r • ω a) (r • fderiv ℝ ω a u.2 + u.1 • ω a) (r • fderiv ℝ ω a v.2 + v.1 • ω a) := by
    funext r
    simp only [polarMetric, polar, hD]
  have h0 : polarMetric G ω (0, a) u v = u.1 * v.1 := by
    have := congrFun hF 0
    rw [this]
    simp only [zero_smul, zero_add, hG0]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hωa]
    ring
  refine ⟨h0, ?_⟩
  rw [hF]
  have hc : ContinuousAt (fun r : ℝ =>
      G (r • ω a) (r • fderiv ℝ ω a u.2 + u.1 • ω a) (r • fderiv ℝ ω a v.2 + v.1 • ω a)) 0 := by
    have hGr : ContinuousAt (fun r : ℝ => G (r • ω a)) 0 := by
      apply ContinuousAt.comp (g := G)
      · simpa using hG
      · exact (continuous_id.smul continuous_const).continuousAt
    refine (hGr.clm_apply ?_).clm_apply ?_
    · exact ((continuous_id.smul continuous_const).add continuous_const).continuousAt
    · exact ((continuous_id.smul continuous_const).add continuous_const).continuousAt
  have := hc.tendsto
  have e : G ((0 : ℝ) • ω a) ((0 : ℝ) • fderiv ℝ ω a u.2 + u.1 • ω a)
      ((0 : ℝ) • fderiv ℝ ω a v.2 + v.1 • ω a) = u.1 * v.1 := by
    rw [← h0, ← congrFun hF 0]
  rw [e] at this
  exact this
