import OMAStatements.S_mo_128072

open MvPolynomial
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_128072.main := by
  classical
  intro n d p q c hd hp hq hc hpos x hx
  let r := ‖x‖
  by_cases hr : r ≤ 1
  · exact hr.trans (le_max_left _ _)
  have hro : 1 < r := lt_of_not_ge hr
  have hrpos : 0 < r := zero_lt_one.trans hro
  let u : Fin n → ℝ := r⁻¹ • x
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrpos)]
    exact inv_mul_cancel₀ hrpos.ne'
  have heval : eval x p = r ^ d * eval u p := by
    have hxru : x = r • u := by
      simp [u, smul_smul, mul_inv_cancel₀ hrpos.ne']
    conv_lhs => rw [p.as_sum, map_sum]
    rw [show eval u p = ∑ v ∈ p.support, eval u (monomial v (p.coeff v)) by
      conv_lhs => rw [p.as_sum, map_sum]]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    rw [eval_monomial, eval_monomial]
    have hm (i : Fin n) : x i = r * u i := congrFun hxru i
    simp only [Finsupp.prod, hm, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hdeg : (∑ i ∈ v.support, v i) = d := by
      simpa [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul] using hp (mem_support_iff.mp hv)
    rw [hdeg]
    ring
  have hbound : |eval x q| ≤ (∑ s ∈ q.support, |q.coeff s|) * r ^ (d - 1) := by
    conv_lhs => rw [q.as_sum, map_sum]
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v hv => ?_)
    rw [eval_monomial, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [Finsupp.prod, Finset.abs_prod]
    simp only [abs_pow]
    calc
      (∏ i ∈ v.support, |x i| ^ v i) ≤ ∏ i ∈ v.support, r ^ v i := by
        apply Finset.prod_le_prod (fun _ _ => by positivity)
        intro i _
        apply pow_le_pow_left₀ (abs_nonneg _)
        simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
      _ = r ^ (∑ i ∈ v.support, v i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ r ^ (d - 1) := pow_le_pow_right₀ hro.le (by
        have e := le_totalDegree hv
        change (∑ i ∈ v.support, v i) ≤ q.totalDegree at e
        omega)
  have hlow : r ^ d * c ≤ eval x p :=
    heval ▸ mul_le_mul_of_nonneg_left (hpos u hu) (by positivity)
  have hb : r ^ d * c ≤ (∑ s ∈ q.support, |q.coeff s|) * r ^ (d - 1) := by
    rw [map_add] at hx
    linarith [neg_abs_le (eval x q)]
  have hd' : d - 1 + 1 = d := by omega
  rw [← hd', pow_succ] at hb
  rw [show d - 1 + 1 - 1 = d - 1 by omega] at hb
  have hmul : r * c ≤ ∑ s ∈ q.support, |q.coeff s| := by
    apply le_of_mul_le_mul_left _ (pow_pos hrpos (d - 1))
    simpa [mul_assoc, mul_comm, mul_left_comm] using hb
  exact ((le_div_iff₀ hc).mpr hmul).trans (le_max_right _ _)
