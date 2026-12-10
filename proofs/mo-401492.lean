import OMAStatements.S_mo_401492

open OMA.S_mo_401492

namespace OMA.P_mo_401492

private lemma eval_update_affine {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (hP : IsMultilinear P)
    (z : Fin n → ℂ) (i : Fin n) (w : ℂ) :
    MvPolynomial.eval (Function.update z i w) P =
      (MvPolynomial.eval (Function.update z i 1) P -
        MvPolynomial.eval (Function.update z i 0) P) * w +
      MvPolynomial.eval (Function.update z i 0) P := by
  simp only [MvPolynomial.eval_eq']
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have hdeg : m i ≤ 1 := hP m hm i
  have hprod : ∀ x : ℂ,
      (∏ j : Fin n, Function.update z i x j ^ m j) =
        x ^ m i * ∏ j ∈ Finset.univ.erase i, z j ^ m j := by
    intro x
    rw [← Finset.mul_prod_erase Finset.univ (fun j => Function.update z i x j ^ m j) (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hprod w, hprod 1, hprod 0]
  have hcases : m i = 0 ∨ m i = 1 := by omega
  rcases hcases with h0 | h1
  · simp [h0]
  · simp [h1]
    ring

private lemma part1 (n : ℕ) (P : MvPolynomial (Fin n) ℂ) (hP : IsMultilinear P)
    (z : Fin n → ℂ) (i : Fin n) (c : ℂ) (r : ℝ) (hr : 0 ≤ r) :
    (∃ w ∈ Metric.closedBall c r, MvPolynomial.eval (Function.update z i w) P = 0) ↔
      ‖MvPolynomial.eval (Function.update z i c) P‖ ≤
        r * ‖MvPolynomial.eval (Function.update z i 1) P -
          MvPolynomial.eval (Function.update z i 0) P‖ := by
  set a : ℂ := MvPolynomial.eval (Function.update z i 1) P -
      MvPolynomial.eval (Function.update z i 0) P
  set b : ℂ := MvPolynomial.eval (Function.update z i 0) P
  have haff : ∀ w : ℂ, MvPolynomial.eval (Function.update z i w) P = a * w + b :=
    fun w => eval_update_affine P hP z i w
  rw [haff c]
  constructor
  · rintro ⟨w, hw, hw0⟩
    rw [haff w] at hw0
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have hEq : a * c + b = a * (c - w) := by linear_combination hw0
    rw [hEq, norm_mul, norm_sub_rev c w]
    calc
      ‖a‖ * ‖w - c‖ ≤ ‖a‖ * r := mul_le_mul_of_nonneg_left hw (norm_nonneg a)
      _ = r * ‖a‖ := mul_comm _ _
  · intro hle
    by_cases ha : a = 0
    · rw [ha] at hle
      simp only [zero_mul, zero_add, norm_zero, mul_zero] at hle
      have hb : b = 0 := norm_le_zero_iff.mp hle
      refine ⟨c, Metric.mem_closedBall_self hr, ?_⟩
      rw [haff c, ha, zero_mul, hb, add_zero]
    · refine ⟨-b / a, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have hsub : -b / a - c = -(a * c + b) / a := by field_simp [ha]; ring
        rw [hsub, norm_div, norm_neg]
        have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
        exact (div_le_iff₀ ha_pos).mpr hle
      · rw [haff (-b / a)]
        field_simp [ha]
        ring

private lemma part2 (n : ℕ) (P : MvPolynomial (Fin n) ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hdom : (∑ m ∈ P.support.erase 0, ‖P.coeff m‖ * r ^ (∑ i : Fin n, m i)) < ‖P.coeff 0‖)
    (z : Fin n → ℂ) (hz : ∀ i, z i ∈ Metric.closedBall (0 : ℂ) r) :
    MvPolynomial.eval z P ≠ 0 := by
  intro heval
  have hnorm_z : ∀ i, ‖z i‖ ≤ r := by
    intro i
    have hi := hz i
    simpa [Metric.mem_closedBall, dist_eq_norm] using hi
  have h0_mem : (0 : Fin n →₀ ℕ) ∈ P.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0
    rw [h0, norm_zero] at hdom
    have hnonneg : 0 ≤ ∑ m ∈ P.support.erase 0, ‖P.coeff m‖ * r ^ (∑ i : Fin n, m i) :=
      Finset.sum_nonneg fun m _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr _)
    linarith
  have hsplit : MvPolynomial.eval z P =
      P.coeff 0 + ∑ m ∈ P.support.erase 0, P.coeff m * ∏ i : Fin n, z i ^ m i := by
    rw [MvPolynomial.eval_eq', ← Finset.add_sum_erase _ _ h0_mem]
    simp
  have hneg : P.coeff 0 = -(∑ m ∈ P.support.erase 0, P.coeff m * ∏ i : Fin n, z i ^ m i) := by
    linear_combination -hsplit + heval
  have hle : ‖P.coeff 0‖ ≤ ∑ m ∈ P.support.erase 0, ‖P.coeff m‖ * r ^ (∑ i : Fin n, m i) := by
    rw [hneg, norm_neg]
    calc
      ‖∑ m ∈ P.support.erase 0, P.coeff m * ∏ i : Fin n, z i ^ m i‖
        ≤ ∑ m ∈ P.support.erase 0, ‖P.coeff m * ∏ i : Fin n, z i ^ m i‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ P.support.erase 0, ‖P.coeff m‖ * r ^ (∑ i : Fin n, m i) := by
          apply Finset.sum_le_sum
          intro m _
          rw [norm_mul, norm_prod]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          calc
            ∏ i : Fin n, ‖z i ^ m i‖
              = ∏ i : Fin n, ‖z i‖ ^ m i := by simp [norm_pow]
            _ ≤ ∏ i : Fin n, r ^ m i := by
                apply Finset.prod_le_prod
                · intro i _; exact pow_nonneg (norm_nonneg _) _
                · intro i _; exact pow_le_pow_left₀ (norm_nonneg _) (hnorm_z i) _
            _ = r ^ (∑ i : Fin n, m i) := by rw [Finset.prod_pow_eq_pow_sum]
  linarith

private lemma part3 :
    IsMultilinear examplePoly ∧
      ∃ z : Fin 2 → ℂ, (∀ i, z i ∈ Metric.closedBall (0 : ℂ) 1) ∧
        MvPolynomial.eval z examplePoly = 0 := by
  constructor
  · intro m hm i
    have hcoeff : examplePoly.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hexp : examplePoly =
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 -
        MvPolynomial.monomial (Finsupp.single 0 1) 1 +
        MvPolynomial.monomial (Finsupp.single 1 1) 1 +
        MvPolynomial.monomial 0 1 := by
      simp [examplePoly, MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.C_1]
    rw [hexp] at hcoeff
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial] at hcoeff
    by_cases h1 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 = m
    · subst h1; fin_cases i <;> simp
    · by_cases h2 : Finsupp.single (0 : Fin 2) 1 = m
      · subst h2; fin_cases i <;> simp
      · by_cases h3 : Finsupp.single (1 : Fin 2) 1 = m
        · subst h3; fin_cases i <;> simp
        · by_cases h4 : (0 : Fin 2 →₀ ℕ) = m
          · subst h4; simp
          · simp [h1, h2, h3, h4] at hcoeff
  · refine ⟨![1, 0], ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [Metric.mem_closedBall]
    · simp [examplePoly]

end OMA.P_mo_401492

theorem OMA.solution : type_of% @OMA.S_mo_401492.main :=
  ⟨OMA.P_mo_401492.part1, OMA.P_mo_401492.part2, OMA.P_mo_401492.part3⟩
