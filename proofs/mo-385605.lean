-- mo-385605: proof. The error second-moment matrix of ANY estimator g(Y) built from the observations Y
-- (linear or not, biased or not) is at least that of the conditional expectation given Y, in the positive
-- semidefinite order; not only in trace. For the linear Gaussian system the conditional expectation is
-- what the Kalman filter computes, so the Kalman filter is optimal in every direction.
-- Idea: the error of the conditional expectation is orthogonal to every function of the observations, so
-- the difference of the two error matrices is the second-moment (Gram) matrix of E[x | Y] - g(Y), and a
-- Gram matrix is positive semidefinite (Mathlib: Matrix.posSemidef_gram, in L2).
-- Prior work: this is a known fact. Kar and Moura, arXiv:1004.0381, inequality (116), use it for the Kalman
-- filter against a generic estimator; S. E. Cohn, NASA DAO Office Note 97-01 (1997), Section 3.2, citing
-- Jazwinski (1970), Theorem 5.3, states that the conditional mean minimizes every positive definite
-- quadratic form of the error. What is new here is only the machine-checked proof.
-- Scope: the statement represents the Kalman estimate by the conditional expectation; the Kalman recursion
-- and the Gaussian model are not formalized.
import OMAStatements.S_mo_385605
open MeasureTheory

theorem Mo385605.L {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (x t : Fin n → Ω → ℝ)
    (hx : ∀ i, MemLp (x i) 2 P) (ht : ∀ i, MemLp (t i) 2 P)
    (hs : ∀ i, StronglyMeasurable[m] (t i)) :
    ((Matrix.of fun i j => ∫ ω, (x i ω - t i ω) * (x j ω - t j ω) ∂P)
      - (Matrix.of fun i j => ∫ ω, (x i ω - (P[x i | m]) ω) * (x j ω - (P[x j | m]) ω) ∂P)).PosSemidef := by
  have c : ∀ i, MemLp (P[x i | m]) 2 P := fun i => (hx i).condExp one_le_two
  have d : ∀ i, MemLp (fun ω => x i ω - (P[x i | m]) ω) 2 P := fun i => (hx i).sub (c i)
  have h : ∀ i, MemLp (fun ω => (P[x i | m]) ω - t i ω) 2 P := fun i => (c i).sub (ht i)
  have o : ∀ i j, ∫ ω, (x i ω - (P[x i | m]) ω) * ((P[x j | m]) ω - t j ω) ∂P = 0 := by
    intro i j
    have e : P[fun ω => (x i ω - (P[x i | m]) ω) * ((P[x j | m]) ω - t j ω) | m] =ᵐ[P]
        P[fun ω => x i ω - (P[x i | m]) ω | m] * fun ω => (P[x j | m]) ω - t j ω :=
      condExp_mul_of_stronglyMeasurable_right (stronglyMeasurable_condExp.sub (hs j))
        ((d i).integrable_mul (h j)) ((d i).integrable one_le_two)
    have z : P[fun ω => x i ω - (P[x i | m]) ω | m] =ᵐ[P] 0 := by
      refine (condExp_sub ((hx i).integrable one_le_two) integrable_condExp m).trans ?_
      rw [condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp integrable_condExp]; simp
    rw [← integral_condExp hm, integral_congr_ae (e.trans (z.mul .rfl))]; simp
  have k : ∀ i j, (∫ ω, (x i ω - t i ω) * (x j ω - t j ω) ∂P)
      - ∫ ω, (x i ω - (P[x i | m]) ω) * (x j ω - (P[x j | m]) ω) ∂P
      = ∫ ω, ((P[x i | m]) ω - t i ω) * ((P[x j | m]) ω - t j ω) ∂P := by
    intro i j
    have a : Integrable (fun ω => (x i ω - (P[x i | m]) ω) * (x j ω - (P[x j | m]) ω)) P :=
      (d i).integrable_mul (d j)
    have b : Integrable (fun ω => ((P[x i | m]) ω - t i ω) * ((P[x j | m]) ω - t j ω)) P :=
      (h i).integrable_mul (h j)
    have u : Integrable (fun ω => (x i ω - (P[x i | m]) ω) * ((P[x j | m]) ω - t j ω)) P :=
      (d i).integrable_mul (h j)
    have w : Integrable (fun ω => (x j ω - (P[x j | m]) ω) * ((P[x i | m]) ω - t i ω)) P :=
      (d j).integrable_mul (h i)
    have p : Integrable (fun ω => (x i ω - t i ω) * (x j ω - t j ω)) P :=
      ((hx i).sub (ht i)).integrable_mul ((hx j).sub (ht j))
    rw [← integral_sub p a,
      show (fun ω => (x i ω - t i ω) * (x j ω - t j ω)
        - (x i ω - (P[x i | m]) ω) * (x j ω - (P[x j | m]) ω)) = fun ω =>
        ((P[x i | m]) ω - t i ω) * ((P[x j | m]) ω - t j ω)
        + ((x i ω - (P[x i | m]) ω) * ((P[x j | m]) ω - t j ω)
          + (x j ω - (P[x j | m]) ω) * ((P[x i | m]) ω - t i ω)) from funext fun ω => by ring,
      integral_add b (u.add w : Integrable (fun ω => _ + _) P), integral_add u w, o i j, o j i]
    simp
  refine (congrArg _ (Matrix.ext fun i j => ?_)).mp (Matrix.posSemidef_gram ℝ fun i => (h i).toLp _)
  simp only [Matrix.gram, Matrix.sub_apply, Matrix.of_apply, k, L2.inner_def]
  exact integral_congr_ae (by
    filter_upwards [(h i).coeFn_toLp, (h j).coeFn_toLp] with ω a b; simp [a, b, mul_comm])

theorem OMA.solution : type_of% @OMA.S_mo_385605.main := by
  intro n p Ω mΩ P hP x Y g hx hY hg hG
  exact Mo385605.L (mΩ := mΩ) (m := .comap Y inferInstance) hY.comap_le x (fun i ω => g i (Y ω)) hx hG
    fun i => ((hg i).comp (comap_measurable Y)).stronglyMeasurable
