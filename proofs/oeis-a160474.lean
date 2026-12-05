import OMAStatements.S_oeis_a160474
open Polynomial
namespace OMA.S_oeis_a160474
lemma zetaPolynomial_succ (r : ℕ) (hr : 1 ≤ r) :
    zetaPolynomial (r + 1) =
      C (rowDenominator (r + 1) * constantInput (r + 1)) +
        C (rowDenominator (r + 1)) *
          (∑ j ∈ Finset.Icc 1 r,
            C (constantInput j) * ∏ k ∈ Finset.Ioc j r,
              (C (stepScale k) * (X - C ((k : ℚ) ^ 2)))) *
          (C (stepScale (r + 1)) * (X - C (((r + 1 : ℕ) : ℚ) ^ 2))) := by
  unfold zetaPolynomial
  rw [Finset.sum_Icc_succ_top (by omega)]
  have hsum :
      (∑ j ∈ Finset.Icc 1 r,
        C (constantInput j) * ∏ k ∈ Finset.Ioc j (r + 1),
          (C (stepScale k) * (X - C ((k : ℚ) ^ 2)))) =
      (∑ j ∈ Finset.Icc 1 r,
        (C (constantInput j) * ∏ k ∈ Finset.Ioc j r,
          (C (stepScale k) * (X - C ((k : ℚ) ^ 2)))) *
          (C (stepScale (r + 1)) * (X - C (((r + 1 : ℕ) : ℚ) ^ 2)))) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.prod_Ioc_succ_top (Finset.mem_Icc.mp hj).2]
    ring
  rw [hsum]
  simp only [Finset.Ioc_self, Finset.prod_empty, mul_one]
  rw [← Finset.sum_mul]
  rw [mul_add, ← C_mul]
  ring


lemma rationalLcm_pos {x y : ℚ} (hx : 0 < x) (hy : 0 < y) :
    0 < rationalLcm x y := by
  unfold rationalLcm
  apply div_pos
  · exact_mod_cast Nat.lcm_pos
      (Nat.mul_pos (Int.natAbs_pos.mpr (ne_of_gt (Rat.num_pos.mpr hx))) y.den_pos)
      (Nat.mul_pos (Int.natAbs_pos.mpr (ne_of_gt (Rat.num_pos.mpr hy))) x.den_pos)
  · exact_mod_cast Nat.mul_pos x.den_pos y.den_pos

lemma rowDenominator_pos (r : ℕ) : 0 < rowDenominator r := by
  induction r using Nat.twoStepInduction with
  | zero => norm_num [rowDenominator]
  | one =>
      change 0 < ((constantInput 1).den : ℚ)
      exact_mod_cast (Rat.den_pos (constantInput 1))
  | more r _ ih1 =>
      simp only [rowDenominator]
      apply rationalLcm_pos
      · positivity
      · exact_mod_cast (Rat.den_pos (constantInput (r + 2)))

lemma coeff_mul_X_sub_C {p : ℚ[X]} {n : ℕ} (hn : 0 < n) (a : ℚ) :
    (p * (X - C a)).coeff n = p.coeff (n - 1) - a * p.coeff n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [mul_sub, coeff_sub, coeff_mul_X, coeff_mul_C]
  simp [mul_comm]


lemma zl_scale (r : ℕ) (hr : 1 ≤ r) :
    zl (r + 2) * rowDenominator r = rowDenominator (r + 1) * stepScale (r + 1) := by
  have hD : rowDenominator r ≠ 0 := (rowDenominator_pos r).ne'
  unfold zl a160476 stepScale
  field_simp [hD]
  have h1 : r + 2 - 1 = r + 1 := by omega
  have hprev : r + 1 - 1 = r := by omega
  have hexp : 2 * (r + 2) - 3 = (2 * (r + 1) - 3) + 2 := by omega
  have hfact : 2 * (r + 2) - 1 = (2 * (r + 1) - 1) + 2 := by omega
  rw [h1, hprev, hexp, hfact, pow_add]
  simp [Nat.factorial_succ]
  ring

theorem proved_main : ∀ n m : ℕ, 3 ≤ n → 2 ≤ m →
    zeta n m = zl n *
      (zeta (n - 1) (m - 1) - ((n - 1 : ℕ) : ℚ) ^ 2 * zeta (n - 1) m) := by
  intro n m hn hm
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = i + 3 := by
    refine ⟨n - 3, ?_⟩
    omega
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = j + 2 := by
    refine ⟨m - 2, ?_⟩
    omega
  change (zetaPolynomial (i + 2)).coeff (j + 1) =
      zl (i + 3) *
        ((zetaPolynomial (i + 1)).coeff j -
          ((i + 2 : ℕ) : ℚ) ^ 2 * (zetaPolynomial (i + 1)).coeff (j + 1))
  let S : ℚ[X] := ∑ k ∈ Finset.Icc 1 (i + 1),
    C (constantInput k) * ∏ k ∈ Finset.Ioc k (i + 1),
      (C (stepScale k) * (X - C ((k : ℚ) ^ 2)))
  have hrec : zetaPolynomial (i + 2) =
      C (rowDenominator (i + 2) * constantInput (i + 2)) +
        C (rowDenominator (i + 2) * stepScale (i + 2)) *
          (S * (X - C (((i + 2 : ℕ) : ℚ) ^ 2))) := by
    have h := zetaPolynomial_succ (i + 1) (by omega)
    calc
      zetaPolynomial (i + 2) =
          C (rowDenominator (i + 2) * constantInput (i + 2)) +
            (C (rowDenominator (i + 2)) * S) *
              (C (stepScale (i + 2)) *
                (X - C (((i + 2 : ℕ) : ℚ) ^ 2))) := by
          change zetaPolynomial (i + 2) =
            C (rowDenominator (i + 2) * constantInput (i + 2)) +
              (C (rowDenominator (i + 2)) * S) *
                (C (stepScale (i + 2)) *
                  (X - C (((i + 2 : ℕ) : ℚ) ^ 2))) at h
          exact h
      _ = _ := by
          have hfactor :
              (C (rowDenominator (i + 2)) * S) *
                  (C (stepScale (i + 2)) *
                    (X - C (((i + 2 : ℕ) : ℚ) ^ 2))) =
                C (rowDenominator (i + 2) * stepScale (i + 2)) *
                  (S * (X - C (((i + 2 : ℕ) : ℚ) ^ 2))) := by
            calc
              (C (rowDenominator (i + 2)) * S) *
                  (C (stepScale (i + 2)) *
                    (X - C (((i + 2 : ℕ) : ℚ) ^ 2))) =
                  (C (rowDenominator (i + 2)) * C (stepScale (i + 2))) *
                    (S * (X - C (((i + 2 : ℕ) : ℚ) ^ 2))) := by ring
              _ = C (rowDenominator (i + 2) * stepScale (i + 2)) *
                    (S * (X - C (((i + 2 : ℕ) : ℚ) ^ 2))) := by rw [← C_mul]
          rw [hfactor]
  have hprev : zetaPolynomial (i + 1) = C (rowDenominator (i + 1)) * S := by
    rfl
  rw [hrec, coeff_add]
  simp only [coeff_C, Nat.succ_ne_zero, if_false, zero_add, coeff_C_mul]
  rw [coeff_mul_X_sub_C (p := S) (n := j + 1) (by omega)
    (((i + 2 : ℕ) : ℚ) ^ 2)]
  simp only [hprev, coeff_C_mul]
  rw [← zl_scale (i + 1) (by omega)]
  rw [show j + 1 - 1 = j by omega]
  ring
end OMA.S_oeis_a160474

theorem OMA.solution : type_of% @OMA.S_oeis_a160474.main := by
  exact OMA.S_oeis_a160474.proved_main
