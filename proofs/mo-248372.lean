import OMAStatements.S_mo_248372

open OMA.S_mo_248372
open MeasureTheory
open scoped Matrix.Norms.Elementwise

private lemma mo248372_differentiable {n : ℕ} (G : M n) : Differentiable ℝ (J G) := by
  let T : M n →ₗ[ℝ] ℂ :=
    { toFun := fun U => (G.conjTranspose * U).trace
      map_add' := by
        intro X Y
        rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := by
        intro c X
        rw [Matrix.mul_smul, Matrix.trace_smul]
        rfl }
  let C : M n →L[ℝ] ℂ := T.toContinuousLinearMap
  have hC : Differentiable ℝ C := C.differentiable
  change Differentiable ℝ (fun U => Complex.normSq (C U))
  have hRe : Differentiable ℝ (fun U => (C U).re) := Complex.reCLM.differentiable.comp hC
  have hIm : Differentiable ℝ (fun U => (C U).im) := Complex.imCLM.differentiable.comp hC
  simp only [Complex.normSq_apply]
  exact (hRe.mul hRe).add (hIm.mul hIm)

theorem OMA.solution : type_of% @OMA.S_mo_248372.main := by
  intro n G A B hG a b U w hSU hODE hint ha hb
  have hdiff := mo248372_differentiable G
  have heq : ∀ s, (∫ t in a..b, L G (U s t) ((A + w s t • B) * U s t)) =
      J G (U s b) - J G (U s a) := by
    intro s
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hint s)
    intro t ht
    exact (hdiff (U s t)).hasFDerivAt.comp_hasDerivAt t (hODE s t)
  refine ⟨heq, ?_⟩
  have hconst : (fun s => ∫ t in a..b, L G (U s t) ((A + w s t • B) * U s t)) =
      fun _ => J G (U 0 b) - J G (U 0 a) := by
    funext s
    rw [heq s, hb s, ha s]
  rw [hconst]
  exact hasDerivAt_const 0 _
