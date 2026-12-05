import OMAStatements.S_mo_57407
import Mathlib

/-!
The weighted sum is the image of the Gaussian vector under a continuous linear form, so it is a
real Gaussian variable, and its law is the real Gaussian law with its own mean and variance.
The mean is `-(1/m) * m * b + (1/n) * n * (b + d) = d`. The variance is the covariance of the
sum with itself, which expands by bilinearity into the double sum of the hypothesis.
-/

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_57407.main := by
  intro Ω _ P _ m n hm hn X hX b d K hb hbd hK R hR
  have hXi : ∀ i, HasGaussianLaw (fun ω => X ω i) P := fun i =>
    HasGaussianLaw.eval (X := fun i ω => X ω i) hX i
  have hY : HasGaussianLaw (fun ω => ∑ i, OMA.S_mo_57407.w i * X ω i) P := by
    have h := hX.map_fun (∑ i, OMA.S_mo_57407.w i •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : OMA.S_mo_57407.Obs m n => ℝ) i)
    have e : (fun ω => (∑ i, OMA.S_mo_57407.w i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : OMA.S_mo_57407.Obs m n => ℝ) i)
          (X ω)) =
        fun ω => ∑ i, OMA.S_mo_57407.w i * X ω i := by
      funext ω
      simp
    rw [e] at h
    exact h
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hmean : (∫ ω, ∑ i, OMA.S_mo_57407.w i * X ω i ∂P) = d := by
    rw [integral_finsetSum Finset.univ fun i _ => (hXi i).integrable.const_mul _]
    simp only [integral_const_mul]
    rw [Fintype.sum_sum_type]
    simp only [OMA.S_mo_57407.w, Sum.elim_inl, Sum.elim_inr, hb, hbd, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [neg_mul, mul_neg, mul_inv_cancel_left₀ hm0, mul_inv_cancel_left₀ hn0]
    ring
  have hvar : Var[fun ω => ∑ i, OMA.S_mo_57407.w i * X ω i; P] =
      ∑ i, ∑ j, OMA.S_mo_57407.w i * (OMA.S_mo_57407.w j * K i j) := by
    rw [← covariance_self hY.aemeasurable,
      covariance_fun_sum_fun_sum (fun i => (hXi i).memLp_two.const_mul _)
        (fun i => (hXi i).memLp_two.const_mul _)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, hK]
  have hset : {ω | (∑ i, OMA.S_mo_57407.w i * X ω i) ∈ R} =
      (fun ω => ∑ i, OMA.S_mo_57407.w i * X ω i) ⁻¹' R := rfl
  rw [hset, ← Measure.map_apply_of_aemeasurable hY.aemeasurable hR, hY.map_eq_gaussianReal,
    hmean, hvar]
