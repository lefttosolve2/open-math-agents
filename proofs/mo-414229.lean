import OMAStatements.S_mo_414229

namespace OMA

open OMA.S_mo_414229

private lemma pow_sub_pow_eq {R : Type*} [CommRing R] (x y : R) :
    ∀ k : ℕ, x ^ k - y ^ k = (x - y) * ∑ j ∈ Finset.range k, x ^ j * y ^ (k - 1 - j)
  | 0 => by simp
  | k + 1 => by
    have ih := pow_sub_pow_eq x y k
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hsum :
        ∑ j ∈ Finset.range k, x ^ j * y ^ (k - j) =
          y * ∑ j ∈ Finset.range k, x ^ j * y ^ (k - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      have hsub : k - j = (k - 1 - j) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [hsum]
    calc x ^ (k + 1) - y ^ (k + 1)
        = y * (x ^ k - y ^ k) + (x - y) * x ^ k := by ring
      _ = y * ((x - y) * ∑ j ∈ Finset.range k, x ^ j * y ^ (k - 1 - j)) + (x - y) * x ^ k := by
            rw [ih]
      _ = (x - y) * (y * ∑ j ∈ Finset.range k, x ^ j * y ^ (k - 1 - j) + x ^ k) := by ring

private lemma diffQuot_add {R : Type*} [CommRing R] (P Q : Polynomial R) (x y : R) :
    diffQuot (P + Q) x y = diffQuot P x y + diffQuot Q x y := by
  unfold diffQuot
  exact Polynomial.sum_add_index P Q _ (fun _ => by simp) (fun _ _ _ => by ring)

private lemma diffQuot_monomial {R : Type*} [CommRing R] (k : ℕ) (c x y : R) :
    diffQuot (Polynomial.monomial k c) x y =
      c * ∑ j ∈ Finset.range k, x ^ j * y ^ (k - 1 - j) := by
  unfold diffQuot
  exact Polynomial.sum_monomial_index c _ (by simp)

private lemma diffQuot_spec {R : Type*} [CommRing R] (P : Polynomial R) (x y : R) :
    P.eval x - P.eval y = (x - y) * diffQuot P x y := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.eval_add, Polynomial.eval_add, diffQuot_add]
    calc p.eval x + q.eval x - (p.eval y + q.eval y)
        = (p.eval x - p.eval y) + (q.eval x - q.eval y) := by ring
      _ = (x - y) * diffQuot p x y + (x - y) * diffQuot q x y := by rw [ihp, ihq]
      _ = (x - y) * (diffQuot p x y + diffQuot q x y) := by ring
  | monomial k c =>
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial, diffQuot_monomial]
    calc c * x ^ k - c * y ^ k = c * (x ^ k - y ^ k) := by ring
      _ = c * ((x - y) * ∑ j ∈ Finset.range k, x ^ j * y ^ (k - 1 - j)) := by
            rw [pow_sub_pow_eq]
      _ = (x - y) * (c * ∑ j ∈ Finset.range k, x ^ j * y ^ (k - 1 - j)) := by ring

private lemma diffQuot_diag {R : Type*} [CommRing R] (P : Polynomial R) (y : R) :
    diffQuot P y y = (Polynomial.derivative P).eval y := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [diffQuot_add, Polynomial.derivative_add, Polynomial.eval_add, ihp, ihq]
  | monomial k c =>
    rw [diffQuot_monomial, Polynomial.derivative_monomial, Polynomial.eval_monomial]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have hsum : ∑ j ∈ Finset.range (m + 1), y ^ j * y ^ (m - j) = ((m + 1 : ℕ) : R) * y ^ m := by
        have hconst : ∀ j ∈ Finset.range (m + 1), y ^ j * y ^ (m - j) = y ^ m := by
          intro j hj
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [← pow_add, Nat.add_sub_of_le hjm]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hsum]
      ring

private lemma pow_taylor2 {R : Type*} [CommRing R] (a h : R) :
    ∀ k : ℕ, ∃ r : R, (a + h) ^ k = a ^ k + (k : R) * a ^ (k - 1) * h + h ^ 2 * r
  | 0 => ⟨0, by simp⟩
  | 1 => ⟨0, by simp⟩
  | k + 2 => by
    rcases pow_taylor2 a h (k + 1) with ⟨r, hr⟩
    refine ⟨(a + h) * r + ((k + 1 : ℕ) : R) * a ^ k, ?_⟩
    have hsub1 : k + 1 - 1 = k := by omega
    have hsub2 : k + 2 - 1 = k + 1 := by omega
    rw [hsub1] at hr
    rw [hsub2, pow_succ' (a + h) (k + 1), hr]
    push_cast
    ring

private lemma poly_taylor2 {R : Type*} [CommRing R] (P : Polynomial R) (a h : R) :
    ∃ r : R, P.eval (a + h) = P.eval a + (Polynomial.derivative P).eval a * h + h ^ 2 * r := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rcases ihp with ⟨rp, hrp⟩
    rcases ihq with ⟨rq, hrq⟩
    refine ⟨rp + rq, ?_⟩
    rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.derivative_add,
      Polynomial.eval_add, hrp, hrq]
    ring
  | monomial k c =>
    rcases pow_taylor2 a h k with ⟨r, hr⟩
    refine ⟨c * r, ?_⟩
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial, Polynomial.derivative_monomial,
      Polynomial.eval_monomial, hr]
    ring

private lemma no_rational_sqrt {K : Type*} [Field K] (P Q : Polynomial K) (hQ : Q ≠ 0) :
    P ^ 2 ≠ Polynomial.X * Q ^ 2 := by
  intro heq
  by_cases hP : P = 0
  · rw [hP, zero_pow (by decide : 2 ≠ 0)] at heq
    have hX : (Polynomial.X : Polynomial K) ≠ 0 := Polynomial.X_ne_zero
    have hQ2 : Q ^ 2 ≠ 0 := pow_ne_zero 2 hQ
    exact mul_ne_zero hX hQ2 heq.symm
  · have hdeg := congrArg Polynomial.natDegree heq
    have hL : (P ^ 2).natDegree = 2 * P.natDegree := by
      rw [sq, Polynomial.natDegree_mul hP hP]
      omega
    have hQ2 : Q ^ 2 ≠ 0 := pow_ne_zero 2 hQ
    have hR : (Polynomial.X * Q ^ 2).natDegree = 1 + 2 * Q.natDegree := by
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hQ2, Polynomial.natDegree_X,
        sq, Polynomial.natDegree_mul hQ hQ]
      omega
    rw [hL, hR] at hdeg
    omega

private lemma newton_quadratic_lift {R : Type*} [CommRing R] (P : Polynomial R) (a u m : R)
    (hPa : m ∣ P.eval a) (hinv : m ∣ (1 - (Polynomial.derivative P).eval a * u)) :
    let a1 := newtonStep P a u
    let u1 := newtonInvStep P a1 u
    m ∣ (a1 - a) ∧
    m ^ 2 ∣ P.eval a1 ∧
    m ^ 2 ∣ (1 - (Polynomial.derivative P).eval a1 * u1) := by
  dsimp only
  set a1 := newtonStep P a u
  set u1 := newtonInvStep P a1 u
  rcases hPa with ⟨d, hd⟩
  rcases hinv with ⟨e, he⟩
  have hstep : a1 - a = m * (-u * d) := by
    unfold a1 newtonStep
    rw [hd]
    ring
  have hdiv1 : m ∣ (a1 - a) := ⟨-u * d, hstep⟩
  have hdiv2 : m ^ 2 ∣ P.eval a1 := by
    rcases poly_taylor2 P a (a1 - a) with ⟨r, hr⟩
    have ha1 : a + (a1 - a) = a1 := by ring
    rw [ha1] at hr
    refine ⟨d * e + u ^ 2 * d ^ 2 * r, ?_⟩
    have h1 : P.eval a + (Polynomial.derivative P).eval a * (a1 - a) =
        P.eval a * (1 - (Polynomial.derivative P).eval a * u) := by
      unfold a1 newtonStep
      ring
    rw [hr, h1, hd, he, hstep]
    ring
  have hdiv3 : m ^ 2 ∣ (1 - (Polynomial.derivative P).eval a1 * u1) := by
    have hder := diffQuot_spec (Polynomial.derivative P) a1 a
    set q := diffQuot (Polynomial.derivative P) a1 a
    have h1m : 1 - (Polynomial.derivative P).eval a1 * u = m * (e + u ^ 2 * d * q) := by
      have hsub : (Polynomial.derivative P).eval a1 =
          (Polynomial.derivative P).eval a + (a1 - a) * q := by
        calc (Polynomial.derivative P).eval a1
            = ((Polynomial.derivative P).eval a1 - (Polynomial.derivative P).eval a) +
                (Polynomial.derivative P).eval a := by ring
          _ = (a1 - a) * q + (Polynomial.derivative P).eval a := by rw [hder]
          _ = (Polynomial.derivative P).eval a + (a1 - a) * q := by ring
      rw [hsub, hstep]
      calc 1 - ((Polynomial.derivative P).eval a + m * (-u * d) * q) * u
          = (1 - (Polynomial.derivative P).eval a * u) + m * (u ^ 2 * d * q) := by ring
        _ = m * e + m * (u ^ 2 * d * q) := by rw [he]
        _ = m * (e + u ^ 2 * d * q) := by ring
    refine ⟨(e + u ^ 2 * d * q) ^ 2, ?_⟩
    have hsq : 1 - (Polynomial.derivative P).eval a1 * u1 =
        (1 - (Polynomial.derivative P).eval a1 * u) ^ 2 := by
      unfold u1 newtonInvStep
      ring
    rw [hsq, h1m]
    ring
  exact ⟨hdiv1, hdiv2, hdiv3⟩

end OMA

open OMA OMA.S_mo_414229 in
theorem OMA.solution : type_of% @OMA.S_mo_414229.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro K _ h2 V φ v y hy hφ
      refine ⟨⟨(y, v), hφ.symm⟩, ⟨(-y, v), by simp [hφ]⟩, rfl, rfl, ?_⟩
      intro heq
      have hyy : y = -y := congrArg (fun p => p.1.1) heq
      have h2y : (2 : K) * y = 0 := by
        calc (2 : K) * y = y + y := by ring
          _ = y + -y := by congr 1
          _ = 0 := by ring
      exact mul_ne_zero h2 hy h2y
    · intro K _ P Q hQ
      exact no_rational_sqrt P Q hQ
  · refine ⟨?_, ?_⟩
    · intro R _ P x y
      exact ⟨diffQuot_spec P x y, diffQuot_diag P y⟩
    · intro R _ _ P x y hder
      have hsp := diffQuot_spec P x y
      have hdg := diffQuot_diag P y
      refine ⟨?_, ?_⟩
      · constructor
        · intro heq
          have h0 : (x - y) * diffQuot P x y = 0 := by
            rw [← hsp, heq, sub_self]
          rcases mul_eq_zero.mp h0 with hxy | hq
          · exact Or.inl (sub_eq_zero.mp hxy)
          · exact Or.inr hq
        · rintro (rfl | hq)
          · rfl
          · have h0 : P.eval x - P.eval y = 0 := by
              rw [hsp, hq, mul_zero]
            exact sub_eq_zero.mp h0
      · rintro ⟨rfl, hq⟩
        rw [hdg] at hq
        exact hder hq
  · refine ⟨?_, ?_⟩
    · intro R _ P Q a b
      refine ⟨?_, ?_⟩
      · unfold evalDual dualAdd
        rw [Polynomial.eval_add, Polynomial.derivative_add, Polynomial.eval_add]
        congr 1
        ring
      · unfold evalDual dualMul
        rw [Polynomial.eval_mul, Polynomial.derivative_mul, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_mul]
        congr 1
        ring
    · intro K _ P a w hder
      refine ⟨w / (Polynomial.derivative P).eval a, ?_, ?_⟩
      · unfold evalDual
        congr 1
        exact mul_div_cancel₀ w hder
      · intro b hb
        unfold evalDual at hb
        have h2 := congrArg Prod.snd hb
        dsimp only at h2
        calc b = (Polynomial.derivative P).eval a * b / (Polynomial.derivative P).eval a :=
                (mul_div_cancel_left₀ b hder).symm
          _ = w / (Polynomial.derivative P).eval a := by rw [h2]
  · refine ⟨?_, ?_⟩
    · intro R _ P a h
      exact poly_taylor2 P a h
    · intro R _ P a u m hPa hinv
      exact newton_quadratic_lift P a u m hPa hinv
