import OMAStatements.S_arxiv_2304_11709

namespace OMA.P_arxiv_2304_11709

open OMA.S_arxiv_2304_11709 Polynomial

theorem solution : type_of% @OMA.S_arxiv_2304_11709.main := by
  intro p hp f
  have hprime : p.Prime := hp.out
  -- Prove by Polynomial.induction_on' since both sides are additive!
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ =>
    have hcart_add : cartier p (f₁ + f₂) = cartier p f₁ + cartier p f₂ := by
      ext n
      simp only [cartier, mul_add, coeff_add, coeff_divX, coeff_contract hprime.ne_zero]
    have hder_add : derivative^[p - 1] (f₁ + f₂) =
        derivative^[p - 1] f₁ + derivative^[p - 1] f₂ := by
      clear h₁ h₂
      induction (p - 1) with
      | zero => rfl
      | succ k ih => simp only [Function.iterate_succ_apply', ih, derivative_add]
    rw [hcart_add, add_pow_char, h₁, h₂, hder_add, neg_add]
  | monomial m c =>
    -- Compute LHS: cartier p (monomial m c) ^ p
    have hmulX : X * (monomial m c : (ZMod p)[X]) = monomial (m + 1) c := by
      rw [X_mul_monomial]
    have hderiv_mon : ∀ k : ℕ, (derivative^[k] (monomial m c : (ZMod p)[X])) =
        monomial (m - k) ((Nat.descFactorial m k : ZMod p) * c) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, derivative_monomial]
        have hsub : m - k - 1 = m - (k + 1) := by omega
        rw [hsub]
        congr 1
        rw [Nat.descFactorial_succ, Nat.cast_mul]
        ring
    rw [hderiv_mon (p - 1)]
    by_cases hdiv : p ∣ m + 1
    · obtain ⟨j, hj⟩ := hdiv
      have hj_pos : 1 ≤ j := by
        rcases eq_or_ne j 0 with rfl | hne
        · omega
        · omega
      have hcontract : contract p (X * (monomial m c : (ZMod p)[X])) = monomial j c := by
        rw [hmulX, hj]
        ext n
        rw [coeff_contract hprime.ne_zero, coeff_monomial, coeff_monomial]
        have hiff : p * j = n * p ↔ j = n := by
          rw [mul_comm n p]
          exact mul_right_inj' hprime.ne_zero
        simp only [hiff]
      have hcart : cartier p (monomial m c) = monomial (j - 1) c := by
        rw [cartier, hcontract]
        ext n
        rw [coeff_divX, coeff_monomial, coeff_monomial]
        have hiff : j = n + 1 ↔ j - 1 = n := by omega
        simp only [hiff]
      rw [hcart, monomial_pow, ZMod.pow_card]
      have hp1 : 1 ≤ p := hprime.one_le
      have hjp : (j - 1) * p + p = m + 1 := by
        rw [hj]
        cases j with
        | zero => omega
        | succ j' => simp only [Nat.add_sub_cancel]; ring
      have hdeg : (j - 1) * p = m - (p - 1) := by omega
      rw [hdeg]
      have hneg_mon : -monomial (m - (p - 1)) ((Nat.descFactorial m (p - 1) : ZMod p) * c) =
          monomial (m - (p - 1)) (-((Nat.descFactorial m (p - 1) : ZMod p) * c)) := by
        ext n; simp [coeff_monomial]
      rw [hneg_mon]
      congr 1
      -- Show -((Nat.descFactorial m (p - 1) : ZMod p) * c) = c!
      have hdesc_eq : (Nat.descFactorial m (p - 1) : ZMod p) = ((p - 1).factorial : ZMod p) := by
        have hdesc : ∀ r : ℕ, r ≤ p - 1 →
            (Nat.descFactorial m r : ZMod p) = (Nat.descFactorial (p - 1) r : ZMod p) := by
          intro r hr
          induction r with
          | zero => simp
          | succ r ih =>
            rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
              ih (by omega)]
            congr 1
            have hjp' : p * (j - 1) + p = m + 1 := by rw [mul_comm]; exact hjp
            have hm_eq : m - r = (p - 1 - r) + p * (j - 1) := by omega
            rw [hm_eq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
        rw [hdesc (p - 1) le_rfl, Nat.descFactorial_self]
      rw [hdesc_eq, ZMod.wilsons_lemma p]
      ring
    · -- ¬ (p ∣ m + 1): both sides are 0!
      have hcontract : contract p (X * (monomial m c : (ZMod p)[X])) = 0 := by
        rw [hmulX]
        ext n
        rw [coeff_contract hprime.ne_zero, coeff_monomial, coeff_zero, if_neg]
        intro h
        exact hdiv ⟨n, by linarith⟩
      have hcart : cartier p (monomial m c) = 0 := by
        rw [cartier, hcontract]
        ext n; simp
      rw [hcart, zero_pow hprime.ne_zero]
      -- Show (Nat.descFactorial m (p - 1) : ZMod p) = 0!
      have hdvd : p ∣ Nat.descFactorial m (p - 1) := by
        by_cases hm_lt : m < p - 1
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hm_lt]
          exact dvd_zero p
        · -- Among m, m-1, ..., m-(p-2) (which is p-1 consecutive integers), since p ∤ m + 1,
          -- the residue m % p is in {0, 1, ..., p - 2}, so m - (m % p) is a multiple of p in that range!
          have hrem_lt : m % p < p - 1 := by
            have hlt := Nat.mod_lt m hprime.pos
            have hne : m % p ≠ p - 1 := by
              intro heq
              apply hdiv
              have hdm := Nat.div_add_mod m p
              refine ⟨m / p + 1, ?_⟩
              rw [mul_add, mul_one]
              omega
            omega
          have hmem : ∃ r < p - 1, p ∣ m - r := ⟨m % p, hrem_lt, by
            have := Nat.div_add_mod m p
            exact ⟨m / p, by omega⟩⟩
          obtain ⟨r, hr_lt, hr_dvd⟩ := hmem
          have hprod : Nat.descFactorial m (p - 1) =
              ∏ i ∈ Finset.range (p - 1), (m - i) := Nat.descFactorial_eq_prod_range m (p - 1)
          rw [hprod]
          exact dvd_trans hr_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hr_lt))
      have hzero : (Nat.descFactorial m (p - 1) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      rw [hzero, zero_mul, monomial_zero_right, neg_zero]

end OMA.P_arxiv_2304_11709

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_11709.main :=
  OMA.P_arxiv_2304_11709.solution
