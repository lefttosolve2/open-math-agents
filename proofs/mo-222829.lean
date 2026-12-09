import OMAStatements.S_mo_222829
import Mathlib

-- Problem: Uniform convergence of the best L_1 approximations by polynomials
-- Statement: statements/mo-222829.lean (declaration OMA.S_mo_222829.main)

/-! The statement is the negation of "for every compact `X ⊂ ℝ^d`, every `f` continuous on `X` and every
sequence of best `L_1(X)` approximations `p_n` of degree at most `n`, `p_n → f` uniformly on `X`".

Counterexample, in the spirit of the one named in the statement's own doc comment (the `L_1(X)` norm does
not see a Lebesgue-null part of `X`): `d = 1`, `X = {0}`, `f = 0`, `p_n = 1` (the constant polynomial).
Lebesgue measure restricted to a single point is the zero measure, so every integral in the hypothesis is
`0` and every polynomial of degree at most `n` is a best `L_1(X)` approximation; but `p_n(0) = 1` does not
tend to `f(0) = 0`. -/

open Filter MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_222829.main := by
  intro h
  have hμ : (volume : Measure (Fin 1 → ℝ)).restrict {(0 : Fin 1 → ℝ)} = 0 := by
    rw [Measure.restrict_eq_zero]
    exact measure_singleton _
  have key := h 1 {(0 : Fin 1 → ℝ)} isCompact_singleton (fun _ => (0 : ℝ)) continuousOn_const
    (fun _ => (MvPolynomial.C (1 : ℝ) : MvPolynomial (Fin 1) ℝ))
    (by
      intro n _
      refine ⟨by simp, ?_⟩
      intro q _
      simp [hμ])
  have ht := key.tendsto_at (Set.mem_singleton (0 : Fin 1 → ℝ))
  simp only [MvPolynomial.eval_C] at ht
  have := tendsto_nhds_unique ht tendsto_const_nhds
  norm_num at this
