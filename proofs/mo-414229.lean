import OMAStatements.S_mo_414229
import Mathlib

/-!
1. The two points `(y, v)` and `(-y, v)` differ since `2 y ≠ 0`; `P² = X Q²` is impossible by
   parity of degrees.
2. The difference quotient identity is the geometric sum identity applied coefficientwise, and
   on the diagonal each coefficient contributes `k y^(k-1)`.
3. Dual-number evaluation: `eval` and `derivative` are additive and satisfy the Leibniz rule.
4. Second-order Taylor expansion is `Polynomial.binomExpansion`; the Newton step estimates
   follow by substituting it for `P` and for `P'`.
-/

open OMA.S_mo_414229 in
theorem OMA.solution : type_of% @OMA.S_mo_414229.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro K _ h2 V φ v y hy hφ
    refine ⟨⟨(y, v), hφ.symm⟩,
      ⟨(-y, v), by show (-y) ^ 2 = φ v; rw [neg_sq]; exact hφ.symm⟩, rfl, rfl, ?_⟩
    intro h
    have h1 := congrArg (fun p => p.1.1) h
    change y = -y at h1
    have h3 : 2 * y = 0 := by linear_combination h1
    exact (mul_ne_zero h2 hy) h3
  · intro K _ P Q hQ h
    have h1 := congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_mul (pow_ne_zero 2 hQ),
      Polynomial.natDegree_pow] at h1
    omega
  · intro R _ P x y
    constructor
    · simp only [diffQuot, Polynomial.eval_eq_sum, Polynomial.sum_def]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      linear_combination (-(P.coeff k)) * geom_sum₂_mul x y k
    · rw [Polynomial.derivative_eval]
      simp only [diffQuot, Polynomial.sum_def]
      apply Finset.sum_congr rfl
      intro k _
      have hterm : ∀ j ∈ Finset.range k, y ^ j * y ^ (k - 1 - j) = y ^ (k - 1) := by
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [← pow_add]
        congr 1
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
  · intro R _ _ P x y hd
    have hsub : ∀ x y : R, P.eval x - P.eval y = (x - y) * diffQuot P x y := by
      intro x y
      simp only [diffQuot, Polynomial.eval_eq_sum, Polynomial.sum_def]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      linear_combination (-(P.coeff k)) * geom_sum₂_mul x y k
    have hdiag : diffQuot P y y = (Polynomial.derivative P).eval y := by
      rw [Polynomial.derivative_eval]
      simp only [diffQuot, Polynomial.sum_def]
      apply Finset.sum_congr rfl
      intro k _
      have hterm : ∀ j ∈ Finset.range k, y ^ j * y ^ (k - 1 - j) = y ^ (k - 1) := by
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [← pow_add]
        congr 1
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    constructor
    · constructor
      · intro h
        have h0 : (x - y) * diffQuot P x y = 0 := by rw [← hsub, h, sub_self]
        rcases mul_eq_zero.mp h0 with h1 | h1
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr h1
      · rintro (h | h)
        · rw [h]
        · have h0 := hsub x y
          rw [h, mul_zero] at h0
          exact sub_eq_zero.mp h0
    · rintro ⟨h1, h2⟩
      rw [h1, hdiag] at h2
      exact hd h2
  · intro R _ P Q a b
    constructor
    · simp only [evalDual, dualAdd, Polynomial.derivative_add, Polynomial.eval_add]
      rw [Prod.mk.injEq]
      exact ⟨rfl, by ring⟩
    · simp only [evalDual, dualMul, Polynomial.derivative_mul, Polynomial.eval_add,
        Polynomial.eval_mul]
      rw [Prod.mk.injEq]
      exact ⟨rfl, by ring⟩
  · intro K _ P a w hd
    refine ⟨w / (Polynomial.derivative P).eval a, ?_, ?_⟩
    · show (P.eval a, (Polynomial.derivative P).eval a *
        (w / (Polynomial.derivative P).eval a)) = (P.eval a, w)
      rw [mul_comm, div_mul_cancel₀ w hd]
    · intro b hb
      have h2 := congrArg Prod.snd hb
      change (Polynomial.derivative P).eval a * b = w at h2
      exact eq_div_of_mul_eq hd (by rw [mul_comm]; exact h2)
  · intro R _ P a h
    obtain ⟨k, hk⟩ := Polynomial.binomExpansion P a h
    exact ⟨k, by rw [hk]; ring⟩
  · intro R _ P a u m h1 h2
    simp only [newtonStep, newtonInvStep]
    obtain ⟨c1, hc1⟩ := h1
    obtain ⟨c2, hc2⟩ := h2
    obtain ⟨k, hk⟩ := Polynomial.binomExpansion P a (-(u * P.eval a))
    obtain ⟨k', hk'⟩ :=
      Polynomial.binomExpansion (Polynomial.derivative P) a (-(u * P.eval a))
    have ea : a - u * P.eval a = a + -(u * P.eval a) := by ring
    refine ⟨⟨-(u * c1), by rw [hc1]; ring⟩, ?_, ?_⟩
    · rw [ea, hk]
      refine ⟨c1 * c2 + k * u ^ 2 * c1 ^ 2, ?_⟩
      linear_combination ((1 - (Polynomial.derivative P).eval a * u) +
        k * u ^ 2 * (P.eval a + m * c1)) * hc1 + (m * c1) * hc2
    · have ht : 1 - (Polynomial.derivative P).eval (a + -(u * P.eval a)) * u =
          m * (c2 + u ^ 2 * c1 * (Polynomial.derivative (Polynomial.derivative P)).eval a -
            k' * u ^ 3 * m * c1 ^ 2) := by
        rw [hk']
        linear_combination hc2 +
          (u ^ 2 * (Polynomial.derivative (Polynomial.derivative P)).eval a -
            k' * u ^ 3 * (P.eval a + m * c1)) * hc1
      have hsq : 1 - (Polynomial.derivative P).eval (a + -(u * P.eval a)) *
          (u * (2 - (Polynomial.derivative P).eval (a + -(u * P.eval a)) * u)) =
          (1 - (Polynomial.derivative P).eval (a + -(u * P.eval a)) * u) ^ 2 := by ring
      rw [ea, hsq, ht]
      exact ⟨(c2 + u ^ 2 * c1 * (Polynomial.derivative (Polynomial.derivative P)).eval a -
        k' * u ^ 3 * m * c1 ^ 2) ^ 2, by ring⟩
