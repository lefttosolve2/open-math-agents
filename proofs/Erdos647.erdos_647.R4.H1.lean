import OMAReductions.R_Erdos647_erdos_647_R4

open ArithmeticFunction.sigma

private def r4_bestQ (p : ℕ) : ℚ :=
  if p = 2 then 531441 / 256
  else if p = 3 then 15625 / 81
  else if p = 5 then 4096 / 125
  else if p = 7 then 729 / 49
  else if p = 11 then 729 / 121
  else if 0 < p ∧ p < 64 then 64 / (p : ℚ)
  else 1

private lemma r4_step_poly (p e₀ : ℕ) (hstep : ∀ e ≥ e₀, (e + 2) ^ 6 ≤ p * (e + 1) ^ 6)
    (num den : ℕ) (hsmall : ∀ e ≤ e₀, (e + 1) ^ 6 * den ≤ num * p ^ e) :
    ∀ e : ℕ, (e + 1) ^ 6 * den ≤ num * p ^ e := by
  intro e
  by_cases hle : e ≤ e₀
  · exact hsmall e hle
  · induction e with
    | zero => exact hsmall 0 (Nat.zero_le e₀)
    | succ k ih =>
      by_cases hk : k < e₀
      · exact hsmall (k + 1) (by omega)
      · have hkge : e₀ ≤ k := by omega
        have hprev : (k + 1) ^ 6 * den ≤ num * p ^ k :=
          if hkle : k ≤ e₀ then hsmall k hkle else ih (by omega)
        calc (k + 1 + 1) ^ 6 * den
            = (k + 2) ^ 6 * den := rfl
          _ ≤ (p * (k + 1) ^ 6) * den := Nat.mul_le_mul_right den (hstep k hkge)
          _ = p * ((k + 1) ^ 6 * den) := by ring
          _ ≤ p * (num * p ^ k) := Nat.mul_le_mul_left p hprev
          _ = num * p ^ (k + 1) := by rw [pow_succ]; ring

set_option maxHeartbeats 800000 in
private lemma r4_factor_le (p e : ℕ) (hp : p.Prime) :
    ((e + 1 : ℚ) ^ 6) / (p : ℚ) ^ e ≤ r4_bestQ p := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
  have hpow_pos : (0 : ℚ) < (p : ℚ) ^ e := pow_pos hp_pos e
  by_cases h64 : 64 ≤ p
  · have hge : (e + 1) ^ 6 ≤ p ^ e := by
      calc (e + 1) ^ 6 ≤ (2 ^ e) ^ 6 := Nat.pow_le_pow_left (Nat.lt_two_pow_self) 6
        _ = 64 ^ e := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ p ^ e := Nat.pow_le_pow_left h64 e
    have hnot : r4_bestQ p = 1 := by
      unfold r4_bestQ
      split_ifs <;> first | omega | rfl
    rw [hnot, div_le_one hpow_pos]
    exact_mod_cast hge
  · have hstep_of : ∀ (q e₀ : ℕ),
        (∀ t : ℕ, (t + e₀ + 2) ^ 6 ≤ q * (t + e₀ + 1) ^ 6) →
        ∀ k ≥ e₀, (k + 2) ^ 6 ≤ q * (k + 1) ^ 6 := by
      intro q e₀ ht k hk
      have heq : k = (k - e₀) + e₀ := by omega
      rw [heq]; exact ht (k - e₀)
    have hprime_lt : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ (13 ≤ p ∧ p < 64) := by
      by_cases h13 : 13 ≤ p
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h13, by omega⟩))))
      · interval_cases p <;> first | (exfalso; exact absurd hp (by decide)) | simp
    rcases hprime_lt with rfl | rfl | rfl | rfl | rfl | ⟨hp13, hp64⟩
    · have hnat := r4_step_poly 2 8 (hstep_of 2 8 fun t => by
          have : (t + 8 + 2) ^ 6 ≤ 2 * (t + 8 + 1) ^ 6 := by
            have hz : 0 ≤ (t : ℤ) := Int.natCast_nonneg t
            have hpoly : (2 * ((t : ℤ) + 9) ^ 6 - ((t : ℤ) + 10) ^ 6) =
                (t : ℤ) ^ 6 + 48 * (t : ℤ) ^ 5 + 930 * (t : ℤ) ^ 4 + 9160 * (t : ℤ) ^ 3 + 46830 * (t : ℤ) ^ 2 + 108588 * (t : ℤ) + 62882 := by ring
            have hnn : 0 ≤ 2 * ((t : ℤ) + 9) ^ 6 - ((t : ℤ) + 10) ^ 6 := by rw [hpoly]; positivity
            have : ((t + 8 + 2 : ℕ) : ℤ) ^ 6 ≤ 2 * ((t + 8 + 1 : ℕ) : ℤ) ^ 6 := by push_cast; linarith
            exact_mod_cast this
          exact this) 531441 256 (fun k hk => by interval_cases k <;> decide) e
      rw [show r4_bestQ 2 = 531441 / 256 by rfl, div_le_div_iff₀ hpow_pos (by norm_num)]
      exact_mod_cast hnat
    · have hnat := r4_step_poly 3 4 (hstep_of 3 4 fun t => by
          have hpoly : (3 * ((t : ℤ) + 5) ^ 6 - ((t : ℤ) + 6) ^ 6) =
              2 * (t : ℤ) ^ 6 + 54 * (t : ℤ) ^ 5 + 585 * (t : ℤ) ^ 4 + 3180 * (t : ℤ) ^ 3 + 8685 * (t : ℤ) ^ 2 + 9594 * (t : ℤ) + 219 := by ring
          have hnn : 0 ≤ 3 * ((t : ℤ) + 5) ^ 6 - ((t : ℤ) + 6) ^ 6 := by rw [hpoly]; positivity
          have : ((t + 4 + 2 : ℕ) : ℤ) ^ 6 ≤ 3 * ((t + 4 + 1 : ℕ) : ℤ) ^ 6 := by push_cast; linarith
          exact_mod_cast this) 15625 81 (fun k hk => by interval_cases k <;> decide) e
      rw [show r4_bestQ 3 = 15625 / 81 by rfl, div_le_div_iff₀ hpow_pos (by norm_num)]
      exact_mod_cast hnat
    · have hnat := r4_step_poly 5 3 (hstep_of 5 3 fun t => by
          have hpoly : (5 * ((t : ℤ) + 4) ^ 6 - ((t : ℤ) + 5) ^ 6) =
              4 * (t : ℤ) ^ 6 + 90 * (t : ℤ) ^ 5 + 825 * (t : ℤ) ^ 4 + 3900 * (t : ℤ) ^ 3 + 9825 * (t : ℤ) ^ 2 + 11970 * (t : ℤ) + 4855 := by ring
          have hnn : 0 ≤ 5 * ((t : ℤ) + 4) ^ 6 - ((t : ℤ) + 5) ^ 6 := by rw [hpoly]; positivity
          have : ((t + 3 + 2 : ℕ) : ℤ) ^ 6 ≤ 5 * ((t + 3 + 1 : ℕ) : ℤ) ^ 6 := by push_cast; linarith
          exact_mod_cast this) 4096 125 (fun k hk => by interval_cases k <;> decide) e
      rw [show r4_bestQ 5 = 4096 / 125 by rfl, div_le_div_iff₀ hpow_pos (by norm_num)]
      exact_mod_cast hnat
    · have hnat := r4_step_poly 7 2 (hstep_of 7 2 fun t => by
          have hpoly : (7 * ((t : ℤ) + 3) ^ 6 - ((t : ℤ) + 4) ^ 6) =
              6 * (t : ℤ) ^ 6 + 102 * (t : ℤ) ^ 5 + 705 * (t : ℤ) ^ 4 + 2500 * (t : ℤ) ^ 3 + 4665 * (t : ℤ) ^ 2 + 4062 * (t : ℤ) + 1007 := by ring
          have hnn : 0 ≤ 7 * ((t : ℤ) + 3) ^ 6 - ((t : ℤ) + 4) ^ 6 := by rw [hpoly]; positivity
          have : ((t + 2 + 2 : ℕ) : ℤ) ^ 6 ≤ 7 * ((t + 2 + 1 : ℕ) : ℤ) ^ 6 := by push_cast; linarith
          exact_mod_cast this) 729 49 (fun k hk => by interval_cases k <;> decide) e
      rw [show r4_bestQ 7 = 729 / 49 by rfl, div_le_div_iff₀ hpow_pos (by norm_num)]
      exact_mod_cast hnat
    · have hnat := r4_step_poly 11 2 (hstep_of 11 2 fun t => by
          have hpoly : (11 * ((t : ℤ) + 3) ^ 6 - ((t : ℤ) + 4) ^ 6) =
              10 * (t : ℤ) ^ 6 + 174 * (t : ℤ) ^ 5 + 1245 * (t : ℤ) ^ 4 + 4660 * (t : ℤ) ^ 3 + 9525 * (t : ℤ) ^ 2 + 9894 * (t : ℤ) + 3923 := by ring
          have hnn : 0 ≤ 11 * ((t : ℤ) + 3) ^ 6 - ((t : ℤ) + 4) ^ 6 := by rw [hpoly]; positivity
          have : ((t + 2 + 2 : ℕ) : ℤ) ^ 6 ≤ 11 * ((t + 2 + 1 : ℕ) : ℤ) ^ 6 := by push_cast; linarith
          exact_mod_cast this) 729 121 (fun k hk => by interval_cases k <;> decide) e
      rw [show r4_bestQ 11 = 729 / 121 by rfl, div_le_div_iff₀ hpow_pos (by norm_num)]
      exact_mod_cast hnat
    · have hval : r4_bestQ p = 64 / (p : ℚ) := by
        unfold r4_bestQ
        split_ifs <;> first | omega | rfl
      rw [hval, div_le_div_iff₀ hpow_pos hp_pos]
      have hnat : (e + 1) ^ 6 * p ≤ 64 * p ^ e := by
        rcases e with _ | _ | e'
        · simp; omega
        · simp
        · have hstep13 := r4_step_poly 13 2 (hstep_of 13 2 fun t => by
              have hpoly : (13 * ((t : ℤ) + 3) ^ 6 - ((t : ℤ) + 4) ^ 6) =
                  12 * (t : ℤ) ^ 6 + 210 * (t : ℤ) ^ 5 + 1515 * (t : ℤ) ^ 4 + 5740 * (t : ℤ) ^ 3 + 11955 * (t : ℤ) ^ 2 + 12810 * (t : ℤ) + 5381 := by ring
              have hnn : 0 ≤ 13 * ((t : ℤ) + 3) ^ 6 - ((t : ℤ) + 4) ^ 6 := by rw [hpoly]; positivity
              have : ((t + 2 + 2 : ℕ) : ℤ) ^ 6 ≤ 13 * ((t + 2 + 1 : ℕ) : ℤ) ^ 6 := by push_cast; linarith
              exact_mod_cast this) 64 13 (fun k hk => by interval_cases k <;> decide) (e' + 2)
          have h13_le : (e' + 2 + 1) ^ 6 * 13 ≤ 64 * 13 ^ (e' + 2) := hstep13
          have hpow_le : 13 ^ (e' + 1) ≤ p ^ (e' + 1) := Nat.pow_le_pow_left hp13 (e' + 1)
          have hmul : (e' + 2 + 1) ^ 6 ≤ 64 * 13 ^ (e' + 1) := by
            have : (e' + 2 + 1) ^ 6 * 13 ≤ (64 * 13 ^ (e' + 1)) * 13 := by
              rw [show 64 * 13 ^ (e' + 1) * 13 = 64 * 13 ^ (e' + 2) by rw [pow_succ]; ring]
              exact h13_le
            exact Nat.le_of_mul_le_mul_right this (by decide)
          calc (e' + 2 + 1) ^ 6 * p
              ≤ (64 * 13 ^ (e' + 1)) * p := Nat.mul_le_mul_right p hmul
            _ ≤ (64 * p ^ (e' + 1)) * p := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 64 hpow_le)
            _ = 64 * p ^ (e' + 2) := by rw [pow_succ]; ring
      exact_mod_cast hnat

private lemma r4_bestQ_ge_one (p : ℕ) : (1 : ℚ) ≤ r4_bestQ p := by
  unfold r4_bestQ
  split_ifs with h2 h3 h5 h7 h11 hlt
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hlt.1
    rw [le_div_iff₀ hp_pos]
    have : (p : ℚ) ≤ 64 := by exact_mod_cast hlt.2.le
    linarith
  · exact le_rfl

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R4.H1 := by
  intro m
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have hsig : σ 0 m = ∏ p ∈ m.primeFactors, (m.factorization p + 1) := by
    rw [ArithmeticFunction.sigma_zero_apply, Nat.card_divisors hm0]
  have hmfac : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
    have := Nat.prod_factorization_pow_eq_self hm0
    rwa [Finsupp.prod, Nat.support_factorization] at this
  have hQ : ((σ 0 m : ℚ) ^ 6) / (m : ℚ) ≤ (139 : ℚ) ^ 6 := by
    have hrat_eq : ((σ 0 m : ℚ) ^ 6) / (m : ℚ) =
        ∏ p ∈ m.primeFactors, (((m.factorization p + 1 : ℚ) ^ 6) / (p : ℚ) ^ m.factorization p) := by
      have hnum : ((σ 0 m : ℚ) ^ 6) = ∏ p ∈ m.primeFactors, ((m.factorization p + 1 : ℚ) ^ 6) := by
        rw [hsig, Nat.cast_prod, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun p _ => by push_cast; rfl
      have hden : (m : ℚ) = ∏ p ∈ m.primeFactors, (p : ℚ) ^ m.factorization p := by
        conv_lhs => rw [← hmfac]
        rw [Nat.cast_prod]
        refine Finset.prod_congr rfl fun p _ => by push_cast; rfl
      rw [hnum, hden, ← Finset.prod_div_distrib]
    rw [hrat_eq]
    let S : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61}
    have hstep1 : ∏ p ∈ m.primeFactors, (((m.factorization p + 1 : ℚ) ^ 6) / (p : ℚ) ^ m.factorization p) ≤
        ∏ p ∈ m.primeFactors, r4_bestQ p :=
      Finset.prod_le_prod (fun p _ => by positivity) (fun p hp =>
        r4_factor_le p (m.factorization p) (Nat.prime_of_mem_primeFactors hp))
    have hstep2 : ∏ p ∈ m.primeFactors, r4_bestQ p ≤ ∏ p ∈ S, r4_bestQ p := by
      have h1 : ∏ p ∈ m.primeFactors, r4_bestQ p = ∏ p ∈ m.primeFactors ∩ S, r4_bestQ p := by
        symm
        refine Finset.prod_subset Finset.inter_subset_left fun p hp hnot => ?_
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hnotS : p ∉ S := fun h => hnot (Finset.mem_inter.mpr ⟨hp, h⟩)
        have hge64 : 64 ≤ p := by
          have hmemS : ∀ q < 64, q.Prime → q ∈ S := by decide
          by_contra hlt
          exact hnotS (hmemS p (by omega) hpp)
        unfold r4_bestQ
        split_ifs <;> first | omega | rfl
      rw [h1]
      rw [← Finset.prod_sdiff (Finset.inter_subset_right (s₁ := m.primeFactors) (s₂ := S))]
      have hge1 : (1 : ℚ) ≤ ∏ p ∈ S \ (m.primeFactors ∩ S), r4_bestQ p :=
        Finset.prod_induction r4_bestQ (fun x : ℚ => 1 ≤ x)
          (fun a b ha hb => by nlinarith) le_rfl (fun p _ => r4_bestQ_ge_one p)
      have hnn : (0 : ℚ) ≤ ∏ p ∈ m.primeFactors ∩ S, r4_bestQ p :=
        Finset.prod_nonneg (fun p _ => le_trans zero_le_one (r4_bestQ_ge_one p))
      nlinarith
    have hS_le : ∏ p ∈ S, r4_bestQ p ≤ (139 : ℚ) ^ 6 := by
      let L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]
      have hSL : S = L.toFinset := by decide
      have hnd : L.Nodup := by decide
      rw [hSL, List.prod_toFinset _ hnd]
      norm_num [L, r4_bestQ]
    exact le_trans hstep1 (le_trans hstep2 hS_le)
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
  have hQ' : (σ 0 m : ℚ) ^ 6 ≤ (139 : ℚ) ^ 6 * (m : ℚ) := (div_le_iff₀ hm_pos).mp hQ
  exact_mod_cast hQ'
