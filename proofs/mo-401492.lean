import OMAStatements.S_mo_401492

open OMA.S_mo_401492
open MvPolynomial

namespace OMA.P_mo_401492

lemma affine {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (hP : IsMultilinear P)
    (z : Fin n → ℂ) (i : Fin n) (w c : ℂ) :
    eval (Function.update z i w) P =
      eval (Function.update z i c) P + (w-c) *
        (eval (Function.update z i 1) P - eval (Function.update z i 0) P) := by
  classical
  simp only [MvPolynomial.eval_eq', ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have aux (v : ℂ) : (∏ j, (Function.update z i v) j ^ m j) =
      v ^ m i * ∏ j ∈ Finset.univ.erase i, z j ^ m j := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [aux]
  have h := hP m hm i
  have hcases : m i = 0 ∨ m i = 1 := by omega
  rcases hcases with h0 | h1
  · simp [h0]
  · simp only [h1, pow_one, one_mul, zero_mul, mul_zero, sub_zero]
    ring

lemma disk {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (hP : IsMultilinear P)
    (z : Fin n → ℂ) (i : Fin n) (c : ℂ) (r : ℝ) (hr : 0 ≤ r) :
    ((∃ w ∈ Metric.closedBall c r, eval (Function.update z i w) P = 0) ↔
      ‖eval (Function.update z i c) P‖ ≤ r *
        ‖eval (Function.update z i 1) P - eval (Function.update z i 0) P‖) := by
  let a := eval (Function.update z i 1) P - eval (Function.update z i 0) P
  let b := eval (Function.update z i c) P
  have H (w : ℂ) : eval (Function.update z i w) P = b + (w-c)*a :=
    affine P hP z i w c
  change (∃ w ∈ Metric.closedBall c r, eval (Function.update z i w) P = 0) ↔ ‖b‖ ≤ r * ‖a‖
  constructor
  · rintro ⟨w, hw, hz⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [H] at hz
    have hb : b = -((w-c)*a) := by linear_combination hz
    rw [hb, norm_neg, norm_mul]
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  · intro h
    by_cases ha : a = 0
    · have hb : b = 0 := by simpa [ha] using h
      exact ⟨c, by simpa using hr, by simp [H, hb]⟩
    · refine ⟨c - b/a, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have he : c - b / a - c = -(b/a) := by ring
        rw [he, norm_neg, norm_div]
        exact (div_le_iff₀ (norm_pos_iff.mpr ha)).mpr h
      · rw [H]
        field_simp
        <;> ring

lemma dominant {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (r : ℝ) (hr : 0 ≤ r)
    (h : (∑ m ∈ P.support.erase 0, ‖P.coeff m‖ * r ^ (∑ i : Fin n, m i)) < ‖P.coeff 0‖)
    (z : Fin n → ℂ) (hz : ∀ i, z i ∈ Metric.closedBall (0 : ℂ) r) :
    eval z P ≠ 0 := by
  classical
  have hnon : 0 ≤ ∑ m ∈ P.support.erase 0, ‖P.coeff m‖ * r ^ (∑ i : Fin n, m i) :=
    Finset.sum_nonneg fun m _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr _)
  have h0 : (0 : Fin n →₀ ℕ) ∈ P.support := by
    rw [MvPolynomial.mem_support_iff]
    intro hh
    rw [hh, norm_zero] at h
    linarith
  intro he
  rw [MvPolynomial.eval_eq', ← Finset.sum_erase_add _ _ h0] at he
  simp only [Finsupp.zero_apply, pow_zero, Finset.prod_const_one, mul_one] at he
  have hneg : P.coeff 0 = -(∑ m ∈ P.support.erase 0, P.coeff m * ∏ i, z i ^ m i) := by
    linear_combination he
  have hbound : ‖∑ m ∈ P.support.erase 0, P.coeff m * ∏ i, z i ^ m i‖ ≤
      ∑ m ∈ P.support.erase 0, ‖P.coeff m‖ * r ^ (∑ i : Fin n, m i) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    rw [norm_mul, norm_prod, ← Finset.prod_pow_eq_pow_sum]
    simp_rw [norm_pow]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Finset.prod_le_prod (fun _ _ => pow_nonneg (norm_nonneg _) _)
    intro j hj
    have hjr : ‖z j‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz j
    exact pow_le_pow_left₀ (norm_nonneg _) hjr _
  rw [hneg, norm_neg] at h
  exact (not_lt_of_ge hbound) h

end OMA.P_mo_401492

open OMA.P_mo_401492

theorem OMA.solution : type_of% @OMA.S_mo_401492.main := by
  classical
  refine ⟨fun n P hP => disk P hP, fun n P r hr h => dominant P r hr h, ?_, ?_⟩
  · intro m hm i
    rw [MvPolynomial.mem_support_iff] at hm
    by_contra hi
    have h0 : Finsupp.single (0 : Fin 2) (1 : ℕ) ≠ m := by
      intro he
      subst m
      fin_cases i <;> simp [Finsupp.single_apply] at hi
    have h1 : Finsupp.single (1 : Fin 2) (1 : ℕ) ≠ m := by
      intro he
      subst m
      fin_cases i <;> simp [Finsupp.single_apply] at hi
    have h01 : Finsupp.single (0 : Fin 2) (1 : ℕ) + Finsupp.single 1 1 ≠ m := by
      intro he
      subst m
      fin_cases i <;> simp [Finsupp.single_apply] at hi
    have hz : 0 ≠ m := by
      intro he
      subst m
      simp at hi
    apply hm
    simp [examplePoly, MvPolynomial.X, MvPolynomial.coeff_add, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_one, h0, h1, h01, hz]
  · refine ⟨fun i => if i = 0 then 1 else 0, ?_, ?_⟩
    · intro i
      by_cases hi : i = 0 <;> simp [hi, Metric.mem_closedBall, dist_eq_norm]
    · simp [examplePoly]
