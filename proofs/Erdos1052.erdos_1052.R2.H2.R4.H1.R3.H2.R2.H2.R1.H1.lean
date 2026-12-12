import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R4.H1.R3.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R4.H1.R3.H2.R2.H2.R1
-- Credit: @NathanNT
-- H1 := ∀ A Q x e : ℕ, 0 < A → 0 < Q → ∀ T : Finset ℕ,     (∀ p ∈ T, Nat.Prime p ∧ 3 ≤ p ∧ ¬ p ∣ x) →     A * (∏ p ∈ T, (1+p)) = Q * 2^e * ∏ p ∈ T, p →     ((List.range (A+1)).reverse.foldl (fun (n p : ℕ) =>       if Nat.Prime p ∧ 3 ≤ p ∧ ¬ p ∣ x ∧ Q.factorization p < n.factorization p       then n / p * (1+p) else n) A) = Q * 2^e  /- Near the Fermat scale, the terminal values of the descending sweep escape every bounded collection of odd parts. The sweep only uses Q for its odd valuation thresholds. Its output can have arbitrary residual prime factors, and the dyadic exponent is free. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3_H2_R2_H2_R1.H1 := by
  intro A Q x e hA hQ T hT bal
  let allowed (p : ℕ) := p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ x
  let move (n p : ℕ) :=
    if p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ x ∧ Q.factorization p < n.factorization p
    then n / p * (1+p) else n
  -- Inspect the largest remaining position. None of the shifts has
  -- this odd prime as a divisor, including the shift of the prime itself.
  have test (p n : ℕ) (U : Finset ℕ) (pp : p.Prime) (p3 : 3 ≤ p)
      (hn : 0 < n) (hu : ∀ q ∈ U, allowed q) (top : ∀ q ∈ U, q ≤ p)
      (h : n * (∏ q ∈ U, (1+q)) = Q * 2^e * ∏ q ∈ U, q) :
      Q.factorization p < n.factorization p ↔ p ∈ U := by
    have no : ¬ p ∣ ∏ q ∈ U, (1+q) := by
      intro hd
      obtain ⟨q, hq, hdq⟩ := pp.prime.exists_mem_finset_dvd hd
      have le := top q hq
      by_cases eq : q = p
      · subst q
        exact pp.not_dvd_one (Nat.dvd_add_self_right.mp hdq)
      have lo := Nat.le_of_dvd (by omega : 0 < 1+q) hdq
      obtain ⟨i, hi⟩ := pp.odd_of_ne_two (by omega)
      obtain ⟨pq, q3, _⟩ := hu q hq
      obtain ⟨j, hj⟩ := pq.odd_of_ne_two (by omega)
      omega
    have two : ¬ p ∣ 2^e :=
      fun hd => (show 2 < p by omega).not_ge (Nat.le_of_dvd (by decide) (pp.dvd_of_dvd_pow hd))
    have nz : (∏ q ∈ U, q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => (hu q hq).1.ne_zero
    have eq := congrArg (fun m : ℕ => m.factorization p) h
    simp only [Nat.factorization_mul hn.ne' (show (∏ q ∈ U, (1+q)) ≠ 0 from
        Finset.prod_ne_zero_iff.mpr fun _ _ => by omega),
      Nat.factorization_mul (show Q * 2^e ≠ 0 by positivity) nz,
      Nat.factorization_mul hQ.ne' (show (2:ℕ)^e ≠ 0 by positivity),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd no,
      Nat.factorization_eq_zero_of_not_dvd two, Nat.add_zero] at eq
    rw [eq, lt_add_iff_pos_right]
    constructor
    · intro hpos
      obtain ⟨q, hq, div⟩ := pp.prime.exists_mem_finset_dvd
        (Nat.dvd_of_factorization_pos hpos.ne')
      exact ((Nat.prime_dvd_prime_iff_eq pp (hu q hq).1).mp div).symm ▸ hq
    · exact fun hp => pp.factorization_pos_of_dvd nz (Finset.dvd_prod_of_mem (fun q => q) hp)
  -- The starting integer itself bounds the entire sweep.
  have bound (p : ℕ) (hp : p ∈ T) : p < A+1 := by
    let m := T.max' ⟨p, hp⟩
    have hm : m ∈ T := T.max'_mem _
    have ht (q : ℕ) (hq : q ∈ T) : q ≤ m := T.le_max' q hq
    have gt := (test m A T (hT m hm).1 (hT m hm).2.1 hA hT ht bal).mpr hm
    have dv : m ∣ A := Nat.dvd_of_factorization_pos (by omega : A.factorization m ≠ 0)
    exact Nat.lt_succ_of_le ((ht p hp).trans (Nat.le_of_dvd hA dv))
  have scan (k : ℕ) : ∀ (n : ℕ) (U : Finset ℕ), 0 < n →
      (∀ q ∈ U, allowed q) → (∀ q ∈ U, q < k) →
      n * (∏ q ∈ U, (1+q)) = Q * 2^e * (∏ q ∈ U, q) →
      (List.range k).reverse.foldl move n = Q * 2^e := by
    induction k with
    | zero =>
      intro n U _ _ lt h
      have empty := Finset.eq_empty_iff_forall_notMem.mpr (fun q hq => Nat.not_lt_zero q (lt q hq))
      simpa [empty] using h
    | succ p ih =>
      intro n U hn hu lt h
      have top (q : ℕ) (hq : q ∈ U) : q ≤ p := Nat.le_of_lt_succ (lt q hq)
      rw [List.range_succ, List.reverse_append]
      change (List.range p).reverse.foldl move (move n p) = Q * 2^e
      by_cases mem : p ∈ U
      · obtain ⟨pp, p3, free⟩ := hu p mem
        have gt := (test p n U pp p3 hn hu top h).mpr mem
        have dv : p ∣ n := Nat.dvd_of_factorization_pos (by omega : n.factorization p ≠ 0)
        have eq : move n p = n / p * (1+p) := if_pos ⟨pp, p3, free, gt⟩
        rw [eq]
        apply ih _ (U.erase p) (Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hn dv) pp.pos)
          (by omega)) (fun q hq => hu q (Finset.mem_erase.mp hq).2)
        · intro q hq
          obtain ⟨ne, hq'⟩ := Finset.mem_erase.mp hq
          exact lt_of_le_of_ne (top q hq') ne
        · rw [← Finset.mul_prod_erase U (fun q => 1+q) mem,
            ← Finset.mul_prod_erase U (fun q => q) mem] at h
          apply Nat.eq_of_mul_eq_mul_left pp.pos
          rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_div_cancel' dv,
            Nat.mul_assoc, h, mul_left_comm p]
      · have skip : move n p = n := by
          refine if_neg ?_
          rintro ⟨pp, p3, _, gt⟩
          exact mem ((test p n U pp p3 hn hu top h).mp gt)
        rw [skip]
        apply ih n U hn hu _ h
        intro q hq
        exact lt_of_le_of_ne (top q hq) (fun eq => mem (eq ▸ hq))
  exact scan (A+1) A T hA hT bound bal
