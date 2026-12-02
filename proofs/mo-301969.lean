import OMAStatements.S_mo_301969
import Mathlib

namespace OMA.W214

lemma hyp_poly (N : ℕ) (b c z : ℝ) :
    ordinaryHypergeometric (-(N : ℝ)) b c z =
      ∑ i ∈ Finset.range (N + 1), ordinaryHypergeometricCoefficient (-(N : ℝ)) b c i * z ^ i := by
  rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq]
  rw [tsum_eq_sum (s := Finset.range (N + 1))]
  · exact Finset.sum_congr rfl (fun i _ => by simp [smul_eq_mul])
  · intro i hi
    simp only [Finset.mem_range, not_lt] at hi
    have h0 : (ascPochhammer ℝ i).eval (-(N : ℝ)) = 0 :=
      (ascPochhammer_eval_eq_zero_iff i _).2 ⟨N, by omega, by simp⟩
    simp [h0]

lemma int_prod (N M : ℕ) (A B : ℕ → ℝ) :
    (∫ z : ℝ in (0:ℝ)..1, (∑ i ∈ Finset.range N, A i * z ^ i) * (∑ j ∈ Finset.range M, B j * z ^ j)) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M, A i * B j / (i + j + 1 : ℝ) := by
  simp_rw [Finset.sum_mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      have : (fun z : ℝ => A i * z ^ i * (B j * z ^ j)) = fun z => (A i * B j) * z ^ (i + j) := by
        funext z; ring
      rw [this, intervalIntegral.integral_const_mul, integral_pow]
      push_cast
      ring
    · intro j _
      exact (by fun_prop : Continuous fun z : ℝ => A i * z ^ i * (B j * z ^ j)).intervalIntegrable _ _
  · intro i _
    exact (by fun_prop : Continuous fun z : ℝ =>
      ∑ j ∈ Finset.range M, A i * z ^ i * (B j * z ^ j)).intervalIntegrable _ _

end OMA.W214

theorem OMA.solution : type_of% @OMA.S_mo_301969.main := by
  intro m n k hmn hmk
  have e1 : ((m : ℝ) - n) = -((n - m : ℕ) : ℝ) := by
    rw [Nat.cast_sub hmn]; ring
  have e2 : ((m : ℝ) - k + 1) = -((k - (m + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sub hmk]; push_cast; ring
  rw [e1, e2]
  simp_rw [OMA.W214.hyp_poly]
  exact OMA.W214.int_prod _ _ _ _
