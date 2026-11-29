-- mo-385605: proof. The error second-moment matrix of ANY estimator g(Y) built from the observations Y
-- (linear or not, biased or not) is at least that of the conditional expectation given Y, in the positive
-- semidefinite order; not only in trace. For the linear Gaussian system the conditional expectation is
-- what the Kalman filter computes, so the Kalman filter is optimal in every direction.
-- Idea: the error of the conditional expectation is orthogonal to every function of the observations, so
-- for every direction v the squared error splits as (best error)^2 + (difference)^2.
-- Prior work: this is a known fact. Kar and Moura, arXiv:1004.0381, inequality (116), use it for the Kalman
-- filter against a generic estimator; S. E. Cohn, NASA DAO Office Note 97-01 (1997), Section 3.2, citing
-- Jazwinski (1970), Theorem 5.3, states that the conditional mean minimizes every positive definite
-- quadratic form of the error. What is new here is only the machine-checked proof.
-- Scope: the statement represents the Kalman estimate by the conditional expectation; the Kalman recursion
-- and the Gaussian model are not formalized.
import OMAStatements.S_mo_385605
open MeasureTheory

namespace Mo385605
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma quad {n : ℕ} (f : Fin n → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 P) (v : Fin n → ℝ) :
    ∑ i, v i * ∑ j, (∫ ω, f i ω * f j ω ∂P) * v j = ∫ ω, (∑ i, v i * f i ω) ^ 2 ∂P := by
  have hint : ∀ i j, Integrable (fun ω => f i ω * f j ω) P := fun i j => (hf i).integrable_mul (hf j)
  have h1 : ∀ ω, (∑ i, v i * f i ω) ^ 2 = ∑ i, ∑ j, v i * (f i ω * f j ω * v j) := by
    intro ω; rw [pow_two, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h1]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => ((hint i j).mul_const _).const_mul _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => ((hint i j).mul_const _).const_mul _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_mul_const]

/-- the error of the conditional expectation is orthogonal to every `m`-measurable `L²` function -/
lemma orth {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (z h : Ω → ℝ) (hz : MemLp z 2 P) (hh : MemLp h 2 P)
    (hhm : StronglyMeasurable[m] h) : ∫ ω, (z ω - (P[z | m]) ω) * h ω ∂P = 0 := by
  have hzi : Integrable z P := hz.integrable one_le_two
  have hc2 : MemLp (P[z | m]) 2 P := hz.condExp one_le_two
  have hd : MemLp (fun ω => z ω - (P[z | m]) ω) 2 P := hz.sub hc2
  have hdi : Integrable (fun ω => z ω - (P[z | m]) ω) P := hd.integrable one_le_two
  have hprod : Integrable ((fun ω => z ω - (P[z | m]) ω) * h) P := hd.integrable_mul hh
  have e1 : P[(fun ω => z ω - (P[z | m]) ω) * h | m] =ᵐ[P] P[(fun ω => z ω - (P[z | m]) ω) | m] * h :=
    condExp_mul_of_stronglyMeasurable_right hhm hprod hdi
  have e2 : P[(fun ω => z ω - (P[z | m]) ω) | m] =ᵐ[P] 0 := by
    have := condExp_sub hzi integrable_condExp m (μ := P) (f := z) (g := P[z | m])
    have e3 : P[P[z | m] | m] = P[z | m] :=
      condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp integrable_condExp
    rw [e3] at this
    refine this.trans ?_
    simp
  have : ∫ ω, ((fun ω => z ω - (P[z | m]) ω) * h) ω ∂P = 0 := by
    rw [← integral_condExp hm (f := (fun ω => z ω - (P[z | m]) ω) * h)]
    rw [integral_congr_ae (e1.trans (e2.mul Filter.EventuallyEq.rfl))]
    simp
  simpa using this

lemma main_ineq {n : ℕ} {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (x xt : Fin n → Ω → ℝ)
    (hx : ∀ i, MemLp (x i) 2 P) (hxt : ∀ i, MemLp (xt i) 2 P)
    (hxtm : ∀ i, StronglyMeasurable[m] (xt i)) (v : Fin n → ℝ) :
    ∫ ω, (∑ i, v i * (x i ω - (P[x i | m]) ω)) ^ 2 ∂P ≤ ∫ ω, (∑ i, v i * (x i ω - xt i ω)) ^ 2 ∂P := by
  set D : Ω → ℝ := fun ω => ∑ i, v i * (x i ω - (P[x i | m]) ω) with hD
  set H : Ω → ℝ := fun ω => ∑ i, v i * ((P[x i | m]) ω - xt i ω) with hH
  have hc : ∀ i, MemLp (P[x i | m]) 2 P := fun i => (hx i).condExp one_le_two
  have hDm : MemLp D 2 P := by
    have : D = fun ω => ∑ i : Fin n, (fun ω => v i * (x i ω - (P[x i | m]) ω)) ω := rfl
    rw [this]
    exact memLp_finsetSum _ (fun i _ =>
      (show MemLp (fun ω => v i * (x i ω - (P[x i | m]) ω)) 2 P from ((hx i).sub (hc i)).const_mul (v i)))
  have hHm : MemLp H 2 P := by
    have : H = fun ω => ∑ i : Fin n, (fun ω => v i * ((P[x i | m]) ω - xt i ω)) ω := rfl
    rw [this]
    exact memLp_finsetSum _ (fun i _ =>
      (show MemLp (fun ω => v i * ((P[x i | m]) ω - xt i ω)) 2 P from ((hc i).sub (hxt i)).const_mul (v i)))
  have hHs : StronglyMeasurable[m] H := by
    have : H = fun ω => ∑ i : Fin n, (fun ω => v i * ((P[x i | m]) ω - xt i ω)) ω := rfl
    rw [this]
    exact Finset.stronglyMeasurable_fun_sum _ (fun i _ =>
      (show StronglyMeasurable[m] (fun ω => v i * ((P[x i | m]) ω - xt i ω)) from
        (stronglyMeasurable_condExp.sub (hxtm i)).const_mul (v i)))
  have hE : ∀ ω, (∑ i, v i * (x i ω - xt i ω)) = D ω + H ω := by
    intro ω; simp only [hD, hH, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hDH : ∫ ω, D ω * H ω ∂P = 0 := by
    have h1 : (fun ω => D ω * H ω) = fun ω => ∑ i : Fin n, (fun ω => v i * ((x i ω - (P[x i | m]) ω) * H ω)) ω := by
      funext ω; simp only [hD, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    have hi : ∀ i, Integrable (fun ω => v i * ((x i ω - (P[x i | m]) ω) * H ω)) P := fun i =>
      (show Integrable (fun ω => (x i ω - (P[x i | m]) ω) * H ω) P from
        ((hx i).sub (hc i)).integrable_mul hHm).const_mul (v i)
    rw [h1, integral_finset_sum _ (fun i _ => hi i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, orth (mΩ := mΩ) hm (x i) H (hx i) hHm hHs, mul_zero]
  have hexp : (fun ω => (∑ i, v i * (x i ω - xt i ω)) ^ 2)
      = fun ω => (D ω ^ 2 + H ω ^ 2) + 2 * (D ω * H ω) := by
    funext ω; rw [hE]; ring
  have iD : Integrable (fun ω => D ω ^ 2) P := hDm.integrable_sq
  have iH : Integrable (fun ω => H ω ^ 2) P := hHm.integrable_sq
  have iDH : Integrable (fun ω => D ω * H ω) P := hDm.integrable_mul hHm
  rw [hexp, integral_add (show Integrable (fun ω => D ω ^ 2 + H ω ^ 2) P from iD.add iH)
    (show Integrable (fun ω => 2 * (D ω * H ω)) P from iDH.const_mul 2), integral_add iD iH, integral_const_mul, hDH]
  have : 0 ≤ ∫ ω, H ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  linarith

lemma alg {n : ℕ} (a b : Fin n → Fin n → ℝ) (v : Fin n → ℝ) :
    ∑ i, v i * ∑ j, (a i j - b i j) * v j
      = ∑ i, v i * ∑ j, a i j * v j - ∑ i, v i * ∑ j, b i j * v j := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

lemma final {n : ℕ} {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (x xt : Fin n → Ω → ℝ)
    (hx : ∀ i, MemLp (x i) 2 P) (hxt : ∀ i, MemLp (xt i) 2 P)
    (hxtm : ∀ i, StronglyMeasurable[m] (xt i)) :
    ((Matrix.of fun i j => ∫ ω, (x i ω - xt i ω) * (x j ω - xt j ω) ∂P)
      - (Matrix.of fun i j => ∫ ω, (x i ω - (P[x i | m]) ω) * (x j ω - (P[x j | m]) ω) ∂P)).PosSemidef := by
  have hc : ∀ i, MemLp (P[x i | m]) 2 P := fun i => (hx i).condExp one_le_two
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.of_apply, star_trivial]
    congr 1 <;> (congr 1; funext ω; ring)
  · intro v
    have h := main_ineq (mΩ := mΩ) hm x xt hx hxt hxtm v
    rw [← quad (mΩ := mΩ) (fun i ω => x i ω - (P[x i | m]) ω) (fun i => (hx i).sub (hc i)) v,
      ← quad (mΩ := mΩ) (fun i ω => x i ω - xt i ω) (fun i => (hx i).sub (hxt i)) v] at h
    have e := alg (fun i j => ∫ ω, (x i ω - xt i ω) * (x j ω - xt j ω) ∂P)
      (fun i j => ∫ ω, (x i ω - (P[x i | m]) ω) * (x j ω - (P[x j | m]) ω) ∂P) v
    beta_reduce at e
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.of_apply]
    rw [e]
    linarith
end Mo385605

theorem OMA.solution : type_of% @OMA.S_mo_385605.main := by
  intro n p Ω mΩ P hP x Y g hx hY hg hgY
  exact Mo385605.final (mΩ := mΩ) (m := MeasurableSpace.comap Y inferInstance) hY.comap_le x
    (fun i ω => g i (Y ω)) hx hgY
    (fun i => ((hg i).comp (comap_measurable Y)).stronglyMeasurable)

