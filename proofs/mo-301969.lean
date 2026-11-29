import OMAStatements.S_mo_301969

open MeasureTheory

private lemma terminateSeries (a b c z : ℝ) (d : ℕ) (h : (d : ℝ) = -a) :
    ordinaryHypergeometric a b c z =
      ∑ i ∈ Finset.range (d+1), ordinaryHypergeometricCoefficient a b c i * z^i := by
  rw [ordinaryHypergeometric_eq_tsum]
  apply tsum_eq_sum
  intro i hi
  have hdi : d < i := by simpa using hi
  simp [(ascPochhammer_eval_eq_zero_iff i a).2 ⟨d, hdi, h⟩]

private lemma integratePair (A B : ℕ → ℝ) (s t : Finset ℕ) :
    (∫ z : ℝ in 0..1, (∑ i ∈ s, A i * z^i) * (∑ j ∈ t, B j * z^j)) =
    ∑ i ∈ s, ∑ j ∈ t, A i * B j / (i+j+1 : ℝ) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun i hi => Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [intervalIntegral.integral_finsetSum (fun j hj => Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h : ∀ z : ℝ, A i * z^i * (B j * z^j) = (A i * B j) * z^(i+j) := by
    intro z
    rw [pow_add]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp [Nat.cast_add, div_eq_mul_inv]

theorem OMA.solution : type_of% @OMA.S_mo_301969.main := by
  intro m n k h1 h2
  have h₁ : ((n-m : ℕ) : ℝ) = -((m : ℝ)-n) := by rw [Nat.cast_sub h1]; ring
  have h₂ : ((k-(m+1) : ℕ) : ℝ) = -((m : ℝ)-k+1) := by rw [Nat.cast_sub h2]; push_cast; ring
  simp_rw [terminateSeries _ _ _ _ _ h₁, terminateSeries _ _ _ _ _ h₂]
  exact integratePair _ _ _ _
