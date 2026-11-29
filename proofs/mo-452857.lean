import OMAStatements.S_mo_452857
import Mathlib

namespace OMA.P_mo_452857

open OMA.S_mo_452857 Polynomial

private theorem wt_two_mul (k : ℕ) : wt (2 * k) = wt k := by
  cases k with
  | zero => rfl
  | succ k =>
    have hpos : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hpos, wt]
    have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have hmod : (2 * k + 1 + 1) % 2 = 0 := by omega
    rw [hdiv, hmod, add_zero]

private theorem wt_two_mul_add_one (k : ℕ) : wt (2 * k + 1) = wt k + 1 := by
  rw [wt]
  have hdiv : (2 * k + 1) / 2 = k := by omega
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  rw [hdiv, hmod]

private theorem f_two_mul (k : ℕ) : f (2 * k) = k := by
  cases k with
  | zero => simp [f]
  | succ k =>
    have hpos : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hpos, f]
    have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have hmod : (2 * k + 1 + 1) % 2 = 0 := by omega
    simp [hdiv, hmod]

private theorem f_two_mul_add_one (k : ℕ) : f (2 * k + 1) = f k := by
  rw [f]
  have hdiv : (2 * k + 1) / 2 = k := by omega
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  simp [hdiv, hmod]

private theorem g_two_mul {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) : g (2 * k) m = g k m := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  induction m with
  | zero =>
    simp only [g]
    have hsub : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
    rw [hsub, f_two_mul_add_one]
  | succ m ih =>
    change f (g (2 * k) (m + 1) - 1) = f (g k (m + 1) - 1)
    rw [ih (by omega)]

private theorem g_two_mul_add_one (k m : ℕ) : g (2 * k + 1) (m + 1) = g k m := by
  induction m with
  | zero =>
    simp only [g, Nat.add_sub_cancel, f_two_mul]
  | succ m ih =>
    change f (g (2 * k + 1) (m + 1) - 1) = f (g k m - 1)
    rw [ih]

private theorem sum_range_two_mul {α : Type*} [AddCommMonoid α] (M : ℕ) (F : ℕ → α) :
    ∑ k ∈ Finset.range (2 * M), F k = ∑ k ∈ Finset.range M, (F (2 * k) + F (2 * k + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h2 : 2 * (M + 1) = 2 * M + 1 + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

private def s (b : ℕ → ℚ) (n : ℕ) : ℚ := ∑ k ∈ Finset.range (2 ^ n), b k

private noncomputable def Fterm (b : ℕ → ℚ) (k : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.Icc 1 (wt k), Polynomial.C (b (g k j)) * (-Polynomial.X) ^ (j - 1)

private noncomputable def P (b : ℕ → ℚ) (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (2 ^ n), Fterm b k

private theorem Fterm_two_mul (b : ℕ → ℚ) (k : ℕ) : Fterm b (2 * k) = Fterm b k := by
  cases k with
  | zero => simp
  | succ k =>
    unfold Fterm
    rw [wt_two_mul]
    refine Finset.sum_congr rfl ?_
    intro j hj
    simp only [Finset.mem_Icc] at hj
    rw [g_two_mul (by omega) hj.1]

private theorem Fterm_two_mul_add_one (b : ℕ → ℚ) (k : ℕ) :
    Fterm b (2 * k + 1) = Polynomial.C (b k) + (-Polynomial.X) * Fterm b k := by
  unfold Fterm
  rw [wt_two_mul_add_one]
  have hIcc : Finset.Icc 1 (wt k + 1) = insert 1 (Finset.Icc 2 (wt k + 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  have h1 : g (2 * k + 1) 1 = k := by simpa [g] using g_two_mul_add_one k 0
  rw [h1]
  simp only [Nat.sub_self, pow_zero, mul_one]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_nbij (· - 1) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · intro a ha b' hb' h
    simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb'
    dsimp at h
    omega
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_Icc, Set.mem_image] at hm ⊢
    exact ⟨m + 1, by omega, by omega⟩
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    have hj_eq : j = (j - 1) + 1 := by omega
    conv_lhs => rw [hj_eq]
    rw [g_two_mul_add_one]
    have hsub : j - 1 = (j - 1 - 1) + 1 := by omega
    conv_lhs => rw [show j - 1 + 1 - 1 = (j - 1 - 1) + 1 by omega, pow_succ']
    ring

private theorem P_zero (b : ℕ → ℚ) : P b 0 = 0 := by
  simp [P, Fterm, wt]

private theorem P_succ (b : ℕ → ℚ) (n : ℕ) :
    P b (n + 1) = Polynomial.C (s b n) + (1 - Polynomial.X) * P b n := by
  unfold P s
  rw [show 2 ^ (n + 1) = 2 * 2 ^ n by ring, sum_range_two_mul]
  have hterm : ∀ k, Fterm b (2 * k) + Fterm b (2 * k + 1) =
      Polynomial.C (b k) + (1 - Polynomial.X) * Fterm b k := by
    intro k
    rw [Fterm_two_mul, Fterm_two_mul_add_one]
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← map_sum, ← Finset.mul_sum]

private theorem P_eq (b : ℕ → ℚ) (n : ℕ) :
    P b n = ∑ i ∈ Finset.range n, Polynomial.C (s b i) * (1 - Polynomial.X) ^ (n - 1 - i) := by
  induction n with
  | zero => simp [P_zero]
  | succ n ih =>
    rw [P_succ, ih, Finset.mul_sum, Finset.sum_range_succ]
    have hcongr : ∑ i ∈ Finset.range n,
        (1 - Polynomial.X) * (Polynomial.C (s b i) * (1 - Polynomial.X) ^ (n - 1 - i)) =
        ∑ i ∈ Finset.range n, Polynomial.C (s b i) * (1 - Polynomial.X) ^ (n + 1 - 1 - i) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [Finset.mem_range] at hi
      have hexp : n + 1 - 1 - i = (n - 1 - i) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    rw [hcongr]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, add_comm]

private noncomputable def Ilin : Polynomial ℚ →ₗ[ℚ] ℚ where
  toFun p := ∑ m ∈ p.support, p.coeff m / (m + 1 : ℚ)
  map_add' p q := by
    have h1 : ∑ m ∈ (p + q).support, (p + q).coeff m / (m + 1 : ℚ) =
        ∑ m ∈ p.support ∪ q.support, (p + q).coeff m / (m + 1 : ℚ) :=
      Finset.sum_subset Polynomial.support_add
        (fun m _ hm => by rw [Polynomial.notMem_support_iff.mp hm, zero_div])
    have h2 : ∑ m ∈ p.support, p.coeff m / (m + 1 : ℚ) =
        ∑ m ∈ p.support ∪ q.support, p.coeff m / (m + 1 : ℚ) :=
      Finset.sum_subset Finset.subset_union_left
        (fun m _ hm => by rw [Polynomial.notMem_support_iff.mp hm, zero_div])
    have h3 : ∑ m ∈ q.support, q.coeff m / (m + 1 : ℚ) =
        ∑ m ∈ p.support ∪ q.support, q.coeff m / (m + 1 : ℚ) :=
      Finset.sum_subset Finset.subset_union_right
        (fun m _ hm => by rw [Polynomial.notMem_support_iff.mp hm, zero_div])
    rw [h1, h2, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.coeff_add, add_div]
  map_smul' c p := by
    simp only [RingHom.id_apply]
    have h1 : ∑ m ∈ (c • p).support, (c • p).coeff m / (m + 1 : ℚ) =
        ∑ m ∈ p.support, (c • p).coeff m / (m + 1 : ℚ) :=
      Finset.sum_subset (Polynomial.support_smul c p)
        (fun m _ hm => by rw [Polynomial.notMem_support_iff.mp hm, zero_div])
    rw [h1, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.coeff_smul, smul_eq_mul, mul_div_assoc]

private theorem Ilin_monomial (m : ℕ) (c : ℚ) :
    Ilin (Polynomial.monomial m c) = c / (m + 1 : ℚ) := by
  by_cases hc : c = 0
  · subst hc; simp [Ilin]
  · simp [Ilin, Polynomial.support_monomial, hc]

private theorem Ilin_C_mul_neg_X_pow (c : ℚ) (m : ℕ) :
    Ilin (Polynomial.C c * (-Polynomial.X) ^ m) = c * ((-1 : ℚ) ^ m / (m + 1 : ℚ)) := by
  have hpow : (-Polynomial.X : Polynomial ℚ) ^ m =
      Polynomial.C ((-1 : ℚ) ^ m) * Polynomial.X ^ m := by
    rw [neg_eq_neg_one_mul, mul_pow, ← map_one Polynomial.C, ← map_neg, ← map_pow]
  rw [hpow, ← mul_assoc, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial, Ilin_monomial]
  ring

private theorem Ilin_derivative (Q : Polynomial ℚ) :
    Ilin (Polynomial.derivative Q) = Q.eval 1 - Q.eval 0 := by
  induction Q using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq, Polynomial.eval_add]
    ring
  | monomial m c =>
    cases m with
    | zero =>
      simp
    | succ m =>
      rw [Polynomial.derivative_monomial, Nat.add_sub_cancel, Ilin_monomial]
      have hne : ((m : ℚ) + 1) ≠ 0 := by positivity
      simp only [Polynomial.eval_monomial, one_pow, mul_one, zero_pow (Nat.succ_ne_zero m),
        mul_zero, sub_zero, Nat.cast_succ]
      field_simp [hne]

private theorem Ilin_C_mul_one_sub_X_pow (c : ℚ) (m : ℕ) :
    Ilin (Polynomial.C c * (1 - Polynomial.X) ^ m) = c / (m + 1 : ℚ) := by
  have hsmul : Polynomial.C c * (1 - Polynomial.X) ^ m = c • (1 - Polynomial.X) ^ m := by
    rw [Polynomial.smul_eq_C_mul]
  rw [hsmul, LinearMap.map_smul, smul_eq_mul]
  have hderiv : Polynomial.derivative ((1 - Polynomial.X : Polynomial ℚ) ^ (m + 1)) =
      (-((m : ℚ) + 1)) • (1 - Polynomial.X) ^ m := by
    rw [Polynomial.derivative_pow, Nat.add_sub_cancel]
    have h1 : Polynomial.derivative (1 - Polynomial.X : Polynomial ℚ) = -1 := by
      simp
    rw [h1]
    simp only [Nat.cast_succ, Polynomial.smul_eq_C_mul, map_neg, map_add, map_natCast, map_one]
    ring
  have hI := Ilin_derivative ((1 - Polynomial.X : Polynomial ℚ) ^ (m + 1))
  rw [hderiv, LinearMap.map_smul, smul_eq_mul] at hI
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    sub_self, zero_pow (Nat.succ_ne_zero m), sub_zero, one_pow] at hI
  have hne : ((m : ℚ) + 1) ≠ 0 := by positivity
  have hval : Ilin ((1 - Polynomial.X : Polynomial ℚ) ^ m) = 1 / (m + 1 : ℚ) := by
    field_simp [hne] at hI ⊢
    linarith
  rw [hval]
  ring

private theorem s_succ (b : ℕ → ℚ)
    (hbrec : ∀ n : ℕ, 1 ≤ n → b n = b (n / 2) +
      ∑ j ∈ Finset.Icc 1 (wt n), (-1 : ℚ) ^ (j - 1) / (j : ℚ) * b (g n j))
    (m : ℕ) :
    s b (m + 1) = 2 * s b m + ∑ i ∈ Finset.range (m + 1), s b i / (m + 1 - i : ℚ) := by
  have hstep : ∀ k ∈ Finset.range (2 ^ (m + 1)),
      b k = b (k / 2) +
        ∑ j ∈ Finset.Icc 1 (wt k), (-1 : ℚ) ^ (j - 1) / (j : ℚ) * b (g k j) := by
    intro k _
    cases k with
    | zero => simp [wt]
    | succ k => exact hbrec (k + 1) (by omega)
  have hsum : s b (m + 1) =
      (∑ k ∈ Finset.range (2 ^ (m + 1)), b (k / 2)) +
      ∑ k ∈ Finset.range (2 ^ (m + 1)),
        ∑ j ∈ Finset.Icc 1 (wt k), (-1 : ℚ) ^ (j - 1) / (j : ℚ) * b (g k j) := by
    unfold s
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
  have hhalf : ∑ k ∈ Finset.range (2 ^ (m + 1)), b (k / 2) = 2 * s b m := by
    unfold s
    rw [show 2 ^ (m + 1) = 2 * 2 ^ m by ring, sum_range_two_mul]
    have hdiv : ∀ k, b (2 * k / 2) + b ((2 * k + 1) / 2) = 2 * b k := by
      intro k
      have h1 : 2 * k / 2 = k := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      rw [h1, h2]; ring
    simp_rw [hdiv, ← Finset.mul_sum]
  have hI_lhs : Ilin (P b (m + 1)) =
      ∑ k ∈ Finset.range (2 ^ (m + 1)),
        ∑ j ∈ Finset.Icc 1 (wt k), (-1 : ℚ) ^ (j - 1) / (j : ℚ) * b (g k j) := by
    unfold P Fterm
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    simp only [Finset.mem_Icc] at hj
    rw [Ilin_C_mul_neg_X_pow]
    have hjcast : ((j - 1 : ℕ) : ℚ) + 1 = (j : ℚ) := by
      have : j - 1 + 1 = j := by omega
      exact_mod_cast this
    rw [hjcast]
    ring
  have hI_rhs : Ilin (P b (m + 1)) =
      ∑ i ∈ Finset.range (m + 1), s b i / (m + 1 - i : ℚ) := by
    rw [P_eq, map_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Ilin_C_mul_one_sub_X_pow]
    have hcast : ((m + 1 - 1 - i : ℕ) : ℚ) + 1 = (m + 1 - i : ℚ) := by
      have h1 : (m + 1 - 1 - i) + 1 = m + 1 - i := by omega
      have h2 : i ≤ m + 1 := by omega
      have h3 : ((m + 1 - i : ℕ) : ℚ) = (m : ℚ) + 1 - (i : ℚ) := by
        rw [Nat.cast_sub h2]
        push_cast
        ring
      have h4 : (((m + 1 - 1 - i) + 1 : ℕ) : ℚ) = ((m + 1 - 1 - i : ℕ) : ℚ) + 1 := by
        push_cast; ring
      linarith [show (((m + 1 - 1 - i) + 1 : ℕ) : ℚ) = ((m + 1 - i : ℕ) : ℚ) by exact_mod_cast h1]
    rw [hcast]
  rw [hsum, hhalf, ← hI_lhs, hI_rhs]

theorem main_proof : ∀ (a : ℕ → ℤ) (b : ℕ → ℚ),
    a 0 = 1 →
    (∀ n : ℕ, 1 ≤ n → a n = 2 * (n : ℤ) * a (n - 1) +
      ∑ j ∈ Finset.range n, (n.choose j : ℤ) * ((n - j - 1).factorial : ℤ) * a j) →
    b 0 = 1 →
    (∀ n : ℕ, 1 ≤ n → b n = b (n / 2) +
      ∑ j ∈ Finset.Icc 1 (wt n), (-1 : ℚ) ^ (j - 1) / (j : ℚ) * b (g n j)) →
    ∀ n : ℕ, (n.factorial : ℚ) * ∑ k ∈ Finset.range (2 ^ n), b k = (a n : ℚ) := by
  intro a b ha0 harec hb0 hbrec n
  change (n.factorial : ℚ) * s b n = (a n : ℚ)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  cases n with
  | zero =>
    simp [s, ha0, hb0]
  | succ m =>
    rw [s_succ b hbrec m, mul_add, Finset.mul_sum]
    have ha := harec (m + 1) (by omega)
    have haQ : (a (m + 1) : ℚ) = 2 * ((m + 1 : ℕ) : ℚ) * (a m : ℚ) +
        ∑ j ∈ Finset.range (m + 1),
          (((m + 1).choose j : ℕ) : ℚ) * (((m + 1 - j - 1).factorial : ℕ) : ℚ) * (a j : ℚ) := by
      have := congrArg (Int.cast (R := ℚ)) ha
      simpa using this
    rw [haQ]
    congr 1
    · have hfac : ((m + 1).factorial : ℚ) = ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) := by
        exact_mod_cast Nat.factorial_succ m
      rw [hfac, ← ih m (by omega)]
      ring
    · refine Finset.sum_congr rfl ?_
      intro j hj
      rw [Finset.mem_range] at hj
      rw [← ih j (by omega)]
      have hne : ((m : ℚ) + 1 - (j : ℚ)) ≠ 0 := by
        have : (j : ℚ) < (m : ℚ) + 1 := by exact_mod_cast hj
        linarith
      have hcomb : ((m + 1).choose j : ℚ) * (j.factorial : ℚ) * ((m + 1 - j).factorial : ℚ) =
          ((m + 1).factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ m + 1)
      have hfacsub : ((m + 1 - j).factorial : ℚ) =
          ((m : ℚ) + 1 - (j : ℚ)) * ((m + 1 - j - 1).factorial : ℚ) := by
        have hpos : m + 1 - j = (m + 1 - j - 1) + 1 := by omega
        have h1 : (m + 1 - j).factorial = (m + 1 - j) * (m + 1 - j - 1).factorial := by
          conv_lhs => rw [hpos, Nat.factorial_succ]
          rw [← hpos]
        have h2 : ((m + 1 - j : ℕ) : ℚ) = (m : ℚ) + 1 - (j : ℚ) := by
          have : j ≤ m + 1 := by omega
          have := Nat.cast_sub (R := ℚ) this
          simpa [Nat.cast_add, Nat.cast_one] using this
        have h1Q : ((m + 1 - j).factorial : ℚ) =
            ((m + 1 - j : ℕ) : ℚ) * ((m + 1 - j - 1).factorial : ℚ) := by
          exact_mod_cast h1
        rw [h1Q, h2]
      rw [← hcomb, hfacsub]
      field_simp [hne]

end OMA.P_mo_452857

theorem OMA.solution : type_of% @OMA.S_mo_452857.main := OMA.P_mo_452857.main_proof
