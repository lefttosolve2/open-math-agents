import OMAReductions.R_Erdos393_erdos_393_R1_H1_R1

open scoped Nat

theorem prad_mul_sol (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∏ p ∈ (x * y).primeFactors, p ≤ (∏ p ∈ x.primeFactors, p) * ∏ p ∈ y.primeFactors, p := by
  rw [Nat.primeFactors_mul hx hy, ← Finset.prod_union_inter]
  refine Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp => ?_)
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos

theorem prad_le_sol (A x k : ℕ) (hx : x ≠ 0) (h : A ∣ x ^ k) : ∏ p ∈ A.primeFactors, p ≤ x := by
  refine Nat.le_of_dvd (Nat.pos_of_ne_zero hx) (Finset.prod_primes_dvd _ ?_ ?_)
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).prime
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).dvd_of_dvd_pow ((Nat.dvd_of_mem_primeFactors hp).trans h)

theorem OMA.solution : OMA.R_Erdos393_erdos_393_R1_H1_R1.H2 := by
  intro m a n hm h
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0, zero_mul] at h
      exact absurd h.symm (Nat.factorial_ne_zero n)
    · exact h0
  set x := 2 * a + m with hx
  have hsq : m ^ 2 + 4 * n ! = x ^ 2 := by
    rw [hx, ← h]
    ring
  set g := Nat.gcd (m ^ 2) (4 * n !) with hg
  have hm2 : 0 < m ^ 2 := pow_pos (by omega) 2
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hm2
  have hgl : g ∣ m ^ 2 := Nat.gcd_dvd_left _ _
  have hgr : g ∣ 4 * n ! := Nat.gcd_dvd_right _ _
  have hgx : g ∣ x ^ 2 := hsq ▸ dvd_add hgl hgr
  set A := m ^ 2 / g with hA
  set B := 4 * n ! / g with hB
  set C := x ^ 2 / g with hC
  have hA0 : 0 < A := Nat.div_pos (Nat.le_of_dvd hm2 hgl) hg0
  have h4 : 0 < 4 * n ! := Nat.mul_pos (by omega) (Nat.factorial_pos n)
  have hB0 : 0 < B := Nat.div_pos (Nat.le_of_dvd h4 hgr) hg0
  have hsum : A + B = C := by
    rw [hA, hB, hC, ← hsq, Nat.add_div_of_dvd_right hgl]
  have hC0 : 0 < C := by omega
  have hAB : Nat.Coprime A B := Nat.coprime_div_gcd_div_gcd hg0
  have hAC : Nat.Coprime A C := by
    rw [← hsum, Nat.coprime_self_add_right]
    exact hAB
  have hBC : Nat.Coprime B C := by
    rw [← hsum, Nat.coprime_add_self_right]
    exact hAB.symm
  refine ⟨A, B, C, hA0, hB0, hC0, ?_, hsum, ?_, ?_⟩
  · intro u hu v hv huv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl huv
      | exact hAB
      | exact hAC
      | exact hBC
      | exact hAB.symm
      | exact hAC.symm
      | exact hBC.symm
  · have h1 : g * C = x ^ 2 := Nat.mul_div_cancel' hgx
    rw [← h1]
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd hm2 hgl)
  · have hx0 : x ≠ 0 := by omega
    have rA : ∏ p ∈ A.primeFactors, p ≤ m :=
      prad_le_sol A m 2 (by omega) (Nat.div_dvd_of_dvd hgl)
    have rC : ∏ p ∈ C.primeFactors, p ≤ x :=
      prad_le_sol C x 2 hx0 (Nat.div_dvd_of_dvd hgx)
    have rB : ∏ p ∈ B.primeFactors, p ≤ 2 * 4 ^ n := by
      have hd : ∏ p ∈ B.primeFactors, p ∣ 2 * primorial n := by
        refine Finset.prod_primes_dvd _ ?_ ?_
        · intro p hp
          exact (Nat.prime_of_mem_primeFactors hp).prime
        · intro p hp
          have pp := Nat.prime_of_mem_primeFactors hp
          have h1 : p ∣ 4 * n ! := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.div_dvd_of_dvd hgr)
          rcases (Nat.Prime.dvd_mul pp).1 h1 with h2 | h2
          · have h3 : p ∣ 2 := pp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h2)
            exact h3.mul_right _
          · have h3 : p ≤ n := pp.dvd_factorial.1 h2
            refine Dvd.dvd.mul_left ?_ 2
            unfold primorial
            exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), pp⟩)
      have hp0 : 0 < 2 * primorial n := Nat.mul_pos (by omega) (primorial_pos n)
      exact le_trans (Nat.le_of_dvd hp0 hd) (Nat.mul_le_mul_left 2 (primorial_le_four_pow n))
    have hr : ABC.radical (A * B * C) = ∏ p ∈ (A * B * C).primeFactors, p := rfl
    rw [hr]
    refine le_trans (prad_mul_sol _ _ (Nat.mul_ne_zero (by omega) (by omega)) (by omega)) ?_
    refine le_trans (Nat.mul_le_mul (prad_mul_sol _ _ (by omega) (by omega)) le_rfl) ?_
    refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul rA rB) rC) (le_of_eq ?_)
    ring
