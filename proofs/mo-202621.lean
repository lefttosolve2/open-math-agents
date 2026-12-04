import OMAStatements.S_mo_202621

namespace OMA.P_mo_202621

open OMA.S_mo_202621 MvPolynomial

private lemma coeff_mul_X_pow (p : R) (i : Fin 2) (k : ℕ) (d : Fin 2 →₀ ℕ) :
    coeff d (p * X i ^ k) =
      if k ≤ d i then coeff (d - Finsupp.single i k) p else 0 := by
  rw [X_pow_eq_monomial, mul_comm, coeff_monomial_mul']
  have hle : Finsupp.single i k ≤ d ↔ k ≤ d i := by
    constructor
    · intro h; simpa using h i
    · intro h j
      by_cases hj : j = i
      · subst hj; simpa using h
      · rw [Finsupp.single_eq_of_ne hj]; exact Nat.zero_le _
  simp only [hle, one_mul]

private lemma exists_mul_y_pow (p : R) (k : ℕ) (h : ∀ d : Fin 2 →₀ ℕ, d 1 < k → coeff d p = 0) :
    ∃ r : R, p = r * y ^ k := by
  let r : R := ∑ d ∈ p.support,
    monomial (d - Finsupp.single 1 k) (coeff d p)
  refine ⟨r, ?_⟩
  ext d
  rw [coeff_mul_X_pow]
  by_cases hkd : k ≤ d 1
  · rw [if_pos hkd]
    simp only [r, coeff_sum]
    by_cases hmem : d ∈ p.support
    · rw [Finset.sum_eq_single d]
      · simp [coeff_monomial]
      · intro b hb hbd
        rw [coeff_monomial, if_neg]
        intro heq
        apply hbd
        have hkb : k ≤ b 1 := by
          by_contra hlt
          exact (mem_support_iff.mp hb) (h b (not_le.mp hlt))
        ext j
        fin_cases j
        · change b 0 = d 0
          have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
          simpa using h0
        · change b 1 = d 1
          have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
          simp at h1; omega
      · intro hd_not
        exact absurd hmem hd_not
    · rw [notMem_support_iff.mp hmem]
      symm
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [coeff_monomial, if_neg]
      intro heq
      have hkb : k ≤ b 1 := by
        by_contra hlt
        exact (mem_support_iff.mp hb) (h b (not_le.mp hlt))
      have hbd : b = d := by
        ext j
        fin_cases j
        · change b 0 = d 0
          have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
          simpa using h0
        · change b 1 = d 1
          have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
          simp at h1; omega
      exact hmem (hbd ▸ hb)
  · rw [if_neg hkd]
    exact h d (not_le.mp hkd)

theorem solution : type_of% @OMA.S_mo_202621.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q
    constructor
    · intro h
      have hpx : p * x = -(q * y) := by
        have h1 : x * (p * x + q * y) = 0 := by
          rw [show x * (p * x + q * y) = p * x ^ 2 + q * (x * y) by ring, h]
        have h2 : p * x + q * y = 0 := (mul_eq_zero.mp h1).resolve_left (X_ne_zero 0)
        exact eq_neg_of_add_eq_zero_left h2
      have hcoeff : ∀ d : Fin 2 →₀ ℕ, d 1 < 1 → coeff d p = 0 := by
        intro d hd1
        have h1 := congrArg (coeff (d + Finsupp.single (0 : Fin 2) 1)) hpx
        rw [show p * x = p * X 0 ^ 1 by simp [x], coeff_mul_X_pow] at h1
        have h0 : 1 ≤ (d + Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 := by simp
        rw [if_pos h0, add_tsub_cancel_right] at h1
        rw [coeff_neg, show q * y = q * X 1 ^ 1 by simp [y], coeff_mul_X_pow] at h1
        have h1_lt : ¬ 1 ≤ (d + Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 1 := by simp; omega
        rw [if_neg h1_lt, neg_zero] at h1
        exact h1
      obtain ⟨r, hr⟩ := exists_mul_y_pow p 1 hcoeff
      rw [pow_one] at hr
      refine ⟨r, hr, ?_⟩
      have h2 : y * (q + r * x) = 0 := by
        have : p * x + q * y = 0 := by rw [hpx, neg_add_cancel]
        rw [hr] at this
        rw [show y * (q + r * x) = r * y * x + q * y by ring, this]
      have h3 : q + r * x = 0 := (mul_eq_zero.mp h2).resolve_left (X_ne_zero 1)
      exact eq_neg_of_add_eq_zero_left h3
    · rintro ⟨r, rfl, rfl⟩
      ring
  · intro p q
    constructor
    · intro h
      have hpx2 : p * x ^ 2 = -(q * y ^ 2) := eq_neg_of_add_eq_zero_left h
      have hcoeff : ∀ d : Fin 2 →₀ ℕ, d 1 < 2 → coeff d p = 0 := by
        intro d hd1
        have h1 := congrArg (coeff (d + Finsupp.single (0 : Fin 2) 2)) hpx2
        rw [show p * x ^ 2 = p * X 0 ^ 2 by rfl, coeff_mul_X_pow] at h1
        have h0 : 2 ≤ (d + Finsupp.single (0 : Fin 2) 2 : Fin 2 →₀ ℕ) 0 := by simp
        rw [if_pos h0, add_tsub_cancel_right] at h1
        rw [coeff_neg, show q * y ^ 2 = q * X 1 ^ 2 by rfl, coeff_mul_X_pow] at h1
        have h1_lt : ¬ 2 ≤ (d + Finsupp.single (0 : Fin 2) 2 : Fin 2 →₀ ℕ) 1 := by simp; omega
        rw [if_neg h1_lt, neg_zero] at h1
        exact h1
      obtain ⟨r, hr⟩ := exists_mul_y_pow p 2 hcoeff
      refine ⟨r, hr, ?_⟩
      have h2 : y ^ 2 * (q + r * x ^ 2) = 0 := by
        rw [show y ^ 2 * (q + r * x ^ 2) = r * y ^ 2 * x ^ 2 + q * y ^ 2 by ring, ← hr, h]
      have h3 : q + r * x ^ 2 = 0 :=
        (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 (X_ne_zero 1))
      exact eq_neg_of_add_eq_zero_left h3
    · rintro ⟨r, rfl, rfl⟩
      ring
  · refine ⟨y, -x, X_ne_zero 1, ?_, ?_, by ring⟩
    · exact totalDegree_X 1
    · rw [totalDegree_neg]
      exact totalDegree_X 0
  · intro p q hp0 h
    have hpx2 : p * x ^ 2 = -(q * y ^ 2) := eq_neg_of_add_eq_zero_left h
    obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hp0
    have hd1 : 2 ≤ d 1 := by
      by_contra hlt
      have h1 := congrArg (coeff (d + Finsupp.single (0 : Fin 2) 2)) hpx2
      rw [show p * x ^ 2 = p * X 0 ^ 2 by rfl, coeff_mul_X_pow] at h1
      have h0 : 2 ≤ (d + Finsupp.single (0 : Fin 2) 2 : Fin 2 →₀ ℕ) 0 := by simp
      rw [if_pos h0, add_tsub_cancel_right] at h1
      rw [coeff_neg, show q * y ^ 2 = q * X 1 ^ 2 by rfl, coeff_mul_X_pow] at h1
      have h1_lt : ¬ 2 ≤ (d + Finsupp.single (0 : Fin 2) 2 : Fin 2 →₀ ℕ) 1 := by simp; omega
      rw [if_neg h1_lt, neg_zero] at h1
      exact (mem_support_iff.mp hd) h1
    have hle : d.sum (fun _ e => e) ≤ p.totalDegree :=
      Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hd
    have hsum : d 1 ≤ d.sum (fun _ e => e) := by
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
      omega
    omega

end OMA.P_mo_202621

theorem OMA.solution : type_of% @OMA.S_mo_202621.main :=
  OMA.P_mo_202621.solution
