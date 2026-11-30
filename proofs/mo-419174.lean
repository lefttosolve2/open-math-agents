import OMAStatements.S_mo_419174
import Mathlib

namespace W419174
open MeasureTheory Real
open scoped BigOperators

lemma moment (c : ℝ) (hc : 0 < c) (k : ℕ) :
    Integrable (fun y : ℝ => y^k * Real.exp (-c * y^2)) ∧
    ∫ y : ℝ, y^k * Real.exp (-c * y^2) = (1 + (-1:ℝ)^k) *
      (c ^ (-((k:ℝ)+1)/2) * (1/2) * Real.Gamma (((k:ℝ)+1)/2)) := by
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hint : Integrable (fun y : ℝ => y^k * Real.exp (-c * y^2)) := by
    have := integrable_rpow_mul_exp_neg_mul_sq hc (s := (k:ℝ)) (by linarith)
    simpa [Real.rpow_natCast] using this
  refine ⟨hint, ?_⟩
  have h1 := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (k:ℝ)) (b := c) (by norm_num)
    (by linarith) hc
  have h2 : ∫ x in Set.Ioi (0:ℝ), x^k * Real.exp (-c * x^2)
      = c ^ (-((k:ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((k:ℝ) + 1) / 2) := by
    rw [← h1]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [Real.rpow_natCast, Real.rpow_two]
  have h3 : ∫ x in Set.Iic (0:ℝ), x^k * Real.exp (-c * x^2)
      = (-1)^k * ∫ x in Set.Ioi (0:ℝ), x^k * Real.exp (-c * x^2) := by
    have := integral_comp_neg_Ioi (0:ℝ) (fun x : ℝ => x^k * Real.exp (-c * x^2))
    rw [neg_zero] at this
    rw [← this, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    show (-x)^k * Real.exp (-c * (-x)^2) = (-1)^k * (x^k * Real.exp (-c * x^2))
    rw [neg_sq, neg_pow]; ring
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hint.integrableOn hint.integrableOn, h3, h2]
  ring

noncomputable def w (a b : ℝ) (j : ℕ) (x : ℝ) : ℝ := Real.exp (-a * x^2/2 + b * x) * (-x)^j

lemma one_dim (a b : ℝ) (ha : 0 < a) (j : ℕ) :
    Integrable (w a b j) ∧ ∫ x, w a b j x = OMA.S_mo_419174.entry a b j := by
  have hc : 0 < a/2 := by positivity
  have ha' := ha.ne'
  have hsh : ∀ y : ℝ, w a b j (y + b/a) = ∑ k ∈ Finset.range (j+1),
      (Real.exp (b^2/(2*a)) * (-1:ℝ)^j * (b/a)^(j-k) * (j.choose k : ℝ)) *
        (y^k * Real.exp (-(a/2) * y^2)) := by
    intro y
    unfold w
    rw [show -a * (y + b/a)^2/2 + b * (y + b/a) = b^2/(2*a) + (-(a/2) * y^2) by field_simp; ring,
      Real.exp_add, neg_pow, add_pow, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _; ring
  have hI : Integrable (fun y : ℝ => w a b j (y + b/a)) := by
    simp only [hsh]
    exact integrable_finsetSum _ (fun k _ => ((moment (a/2) hc k).1).const_mul _)
  refine ⟨?_, ?_⟩
  · have := hI.comp_sub_right (b/a)
    simpa using this
  · rw [← integral_add_right_eq_self (w a b j) (b/a)]
    simp only [hsh]
    rw [integral_finsetSum _ (fun k _ => ((moment (a/2) hc k).1).const_mul _)]
    unfold OMA.S_mo_419174.entry OMA.S_mo_419174.centered
    apply Finset.sum_congr rfl; intro k _
    rw [integral_const_mul, (moment (a/2) hc k).2]

end W419174

open MeasureTheory W419174

theorem OMA.solution : type_of% @OMA.S_mo_419174.main := by
  intro N a b ha
  have h1 : ∀ x : Fin N → ℝ, Real.exp (∑ i, (-a i * x i ^ 2 / 2 + b i * x i)) *
      (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x i - x j))
      = ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i, w (a i) (b i) (σ i) (x i) := by
    intro x
    have hv : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x i - x j))
        = Matrix.det (Matrix.vandermonde (fun i => - x i)).transpose := by
      rw [Matrix.det_transpose, Matrix.det_vandermonde]
      apply Finset.prod_congr rfl; intro i _; apply Finset.prod_congr rfl; intro j _; ring
    rw [hv, Matrix.det_apply', Real.exp_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro σ _
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
  simp only [h1]
  rw [integral_finsetSum]
  · change _ = Matrix.det (Matrix.of fun i j : Fin N => OMA.S_mo_419174.entry (a i) (b i) j.val)
    rw [← Matrix.det_transpose, Matrix.det_apply']
    apply Finset.sum_congr rfl; intro σ _
    rw [integral_const_mul,
      integral_fintype_prod_volume_eq_prod (fun i => w (a i) (b i) (σ i))]
    congr 1
    apply Finset.prod_congr rfl; intro i _
    rw [(one_dim (a i) (b i) (ha i) (σ i)).2]; rfl
  · intro σ _
    exact (Integrable.fintype_prod (f := fun i => w (a i) (b i) (σ i))
      (fun i => (one_dim (a i) (b i) (ha i) (σ i)).1)).const_mul _
