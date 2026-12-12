import OMAStatements.S_mo_429877

/-!
The two inputs in the conditional argument at https://mathoverflow.net/questions/429877
are the irrationality of log 2 and the specialization of Schanuel's conjecture to
(log 2, 1). In that specialization the other two generators are exp (log 2) = 2
and exp 1, so only log 2 and exp 1 contribute to the transcendence degree.
-/

namespace OMA.R_mo_429877_R1

private theorem independent_of_irrational (h : Irrational (Real.log 2)) :
    LinearIndependent ℚ ![Real.log 2, (1 : ℝ)] := by
  apply linearIndependent_fin2.mpr
  refine ⟨by simp, fun q hq => h ⟨q, ?_⟩⟩
  simpa [Algebra.smul_def] using hq

private theorem dependence_of_relation {x y : ℝ} (hy : y ≠ 0) {a b : ℚ}
    (h : (a : ℝ) + (b : ℝ) * x = 1 / y) : ¬ AlgebraicIndependent ℚ ![x, y] := by
  intro independent
  let p : MvPolynomial (Fin 2) ℚ :=
    (MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0) * MvPolynomial.X 1 - 1
  have hroot : MvPolynomial.aeval ![x, y] p = 0 := by
    have hmul := (eq_div_iff hy).mp h
    simpa [p, sub_eq_zero] using hmul
  have hp : p = 0 := (algebraicIndependent_iff.mp independent) p hroot
  have hzero := congrArg (MvPolynomial.aeval (fun _ : Fin 2 => (0 : ℚ))) hp
  norm_num [p] at hzero

/-- The classical irrationality input, which also follows from the target. -/
def H1 : Prop := Irrational (Real.log 2)

/-- The rank-two Schanuel input for the specific pair `(log 2, 1)`. -/
def H2 : Prop :=
  LinearIndependent ℚ ![Real.log 2, (1 : ℝ)] →
    AlgebraicIndependent ℚ ![Real.exp 1, Real.log 2]

/-- Any rational relation from the target gives a nonzero polynomial relation. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_429877.main := by
  intro hlog hschanuel ⟨a, b, hab⟩
  have hnonzero : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  exact dependence_of_relation hnonzero hab (hschanuel (independent_of_irrational hlog))

/-- A rational logarithm would already give a counterexample with `b = 0`. -/
theorem irrationality_necessary (h : type_of% @OMA.S_mo_429877.main) : H1 := by
  rintro ⟨q, hq⟩
  apply h
  exact ⟨q⁻¹, 0, by simp [← hq, one_div]⟩

end OMA.R_mo_429877_R1
