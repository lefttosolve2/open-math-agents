import OMAStatements.S_oeis_a203524

-- Reduce the superfactorial divisibility to odd-prime pair counts.
-- Credit: @para1lel

namespace OMA.R_oeis_a203524_R1

open Finset OMA.S_oeis_a203524

private theorem pair_card (n : ℕ) :
    ((Icc 2 (n + 1) ×ˢ Icc 2 (n + 1)).filter fun ij => ij.1 < ij.2).card =
      ∑ k ∈ range (n + 1), (k - 1) := by
  let pairs (n : ℕ) := (Icc 2 (n + 1) ×ˢ Icc 2 (n + 1)).filter fun ij => ij.1 < ij.2
  change (pairs n).card = _
  induction n with
  | zero => decide
  | succ n ih =>
    let newPairs := Icc 2 (n + 1) ×ˢ ({n + 2} : Finset ℕ)
    have heq : pairs (n + 1) = pairs n ∪ newPairs := by
      ext ⟨i, j⟩
      simp only [pairs, newPairs, mem_filter, mem_product, Finset.mem_Icc, mem_union, mem_singleton]
      omega
    have hd : Disjoint (pairs n) newPairs := by
      rw [Finset.disjoint_left]
      intro ij hi hj
      simp only [pairs, newPairs, mem_filter, mem_product, Finset.mem_Icc, mem_singleton] at hi hj
      omega
    rw [heq, card_union_of_disjoint hd, ih]
    conv_rhs => rw [sum_range_succ]
    simp [newPairs, Nat.card_Icc]

private theorem prime_pr (k : ℕ) : (pr k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

private theorem mono_pr : Monotone pr :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone.comp fun _ _ h =>
    Nat.sub_le_sub_right h 1

private theorem even_sum {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) : Even (pr i + pr j) := by
  have hne (k : ℕ) (hk : 2 ≤ k) : pr k ≠ 2 := by
    rw [← Nat.nth_prime_zero_eq_two]
    exact ne_of_gt ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) (show 0 < k - 1 by omega))
  exact ((prime_pr i).odd_of_ne_two (hne i hi)).add_odd ((prime_pr j).odd_of_ne_two (hne j hj))

private theorem two_factorial_bound (k : ℕ) : k.factorial.factorization 2 ≤ k - 1 := by
  by_cases hk : k = 0
  · simp [hk]
  have hlast := Nat.getLast_digit_ne_zero 2 hk
  have hmem := List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero.mpr hk : Nat.digits 2 k ≠ [])
  have hsum := List.le_sum_of_mem hmem
  have hformula := Nat.sub_one_mul_factorization_factorial (n := k) Nat.prime_two
  norm_num at hformula
  omega

private theorem large_prime_sum {n p : ℕ} (hp : p.Prime) (hn : n < 2 * p) :
    (∑ k ∈ range (n + 1), k.factorial.factorization p) = n + 1 - p := by
  have hfilter : (range (n + 1)).filter (fun k => p ≤ k) = Icc p n := by
    ext k
    simp only [mem_filter, mem_range, Finset.mem_Icc]
    omega
  rw [← Nat.card_Icc, ← hfilter, card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := by simpa using mem_range.mp hk
  have hlt : k < 2 * p := hkn.trans_lt hn
  have hsq : k < p ^ 2 := hlt.trans_le (by nlinarith [hp.two_le])
  by_cases hpk : p ≤ k
  · have hlow : 1 ≤ k / p := (Nat.le_div_iff_mul_le hp.pos).2 (by simpa using hpk)
    have hhigh : k / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).2 hlt
    have hdiv : k / p = 1 := by omega
    have hlog : Nat.log p k < 2 := (Nat.log_lt_iff_lt_pow hp.one_lt (by omega)).2 hsq
    rw [Nat.factorization_factorial hp hlog, show Ico 1 2 = {1} by decide]
    simp [hpk, hdiv]
  · simp [hpk, Nat.factorization_factorial_eq_zero_of_lt (Nat.lt_of_not_ge hpk)]

private theorem count_le_factorizations (s : Finset (ℕ × ℕ)) (p : ℕ) (hp : p.Prime) :
    (s.filter fun ij => p ∣ pr ij.1 + pr ij.2).card ≤
      ∑ ij ∈ s, (pr ij.1 + pr ij.2).factorization p := by
  classical
  rw [card_eq_sum_ones, sum_filter]
  refine sum_le_sum fun ij _ => ?_
  split_ifs with hd
  · exact (hp.dvd_iff_one_le_factorization (by have := (prime_pr ij.1).pos; omega)).mp hd
  · exact Nat.zero_le _

private theorem sum_factorizations_eq_counts {s : Finset (ℕ × ℕ)} {p b : ℕ}
    (hp : p.Prime) (hbound : ∀ ij ∈ s, pr ij.1 + pr ij.2 < p ^ b) :
    (∑ ij ∈ s, (pr ij.1 + pr ij.2).factorization p) =
      ∑ e ∈ Ico 1 b, (s.filter fun ij => p ^ e ∣ pr ij.1 + pr ij.2).card := by
  classical
  calc
    _ = ∑ ij ∈ s, ∑ e ∈ Ico 1 b, if p ^ e ∣ pr ij.1 + pr ij.2 then 1 else 0 := by
      refine sum_congr rfl fun ij hij => ?_
      rw [Nat.factorization_eq_card_pow_dvd_of_lt hp (by have := (prime_pr ij.1).pos; omega)
        (hbound ij hij), card_eq_sum_ones, sum_filter]
    _ = _ := by
      rw [sum_comm]
      simp only [card_eq_sum_ones, sum_filter]

/-- Above `n / 2`, only one power of an odd prime contributes to the factorial side. -/
def H1 : Prop := ∀ n p : ℕ, p.Prime → p ≠ 2 → p ≤ n → n < 2 * p →
  let s := (Icc 2 (n + 1) ×ˢ Icc 2 (n + 1)).filter fun ij => ij.1 < ij.2
  n + 1 - p ≤ (s.filter fun ij => p ∣ pr ij.1 + pr ij.2).card

/-- At smaller odd primes, count the contributions from every relevant prime power. -/
def H2 : Prop := ∀ n p : ℕ, p.Prime → p ≠ 2 → 2 * p ≤ n →
  let s := (Icc 2 (n + 1) ×ˢ Icc 2 (n + 1)).filter fun ij => ij.1 < ij.2
  let b := Nat.log p (max n (2 * pr (n + 1))) + 1
  (∑ k ∈ range (n + 1), ∑ e ∈ Ico 1 b, k / p ^ e) ≤
    ∑ e ∈ Ico 1 b, (s.filter fun ij => p ^ e ∣ pr ij.1 + pr ij.2).card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a203524.main := by
  intro h₁ h₂ n hn
  let s := (Icc 2 (n + 1) ×ˢ Icc 2 (n + 1)).filter fun ij => ij.1 < ij.2
  change (∏ k ∈ range (n + 1), k.factorial) ∣ ∏ ij ∈ s, (pr ij.1 + pr ij.2)
  have hfact (k : ℕ) (_ : k ∈ range (n + 1)) : k.factorial ≠ 0 := Nat.factorial_ne_zero k
  have hpair (ij : ℕ × ℕ) (_ : ij ∈ s) : pr ij.1 + pr ij.2 ≠ 0 := by
    have := (prime_pr ij.1).pos
    omega
  apply (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr hfact)
    (Finset.prod_ne_zero_iff.mpr hpair)).mp
  intro p
  rw [Nat.factorization_prod_apply hfact, Nat.factorization_prod_apply hpair]
  by_cases hp : p.Prime
  · by_cases htwo : p = 2
    · subst p
      calc
        _ ≤ ∑ k ∈ range (n + 1), (k - 1) := sum_le_sum fun k _ => two_factorial_bound k
        _ = s.card := (pair_card n).symm
        _ = (s.filter fun ij => 2 ∣ pr ij.1 + pr ij.2).card := by
          rw [filter_eq_self.mpr]
          intro ij hij
          simp only [s, mem_filter, mem_product, Finset.mem_Icc] at hij
          exact even_iff_two_dvd.mp (even_sum hij.1.1.1 hij.1.2.1)
        _ ≤ _ := count_le_factorizations s 2 Nat.prime_two
    · by_cases hpn : p ≤ n
      · by_cases hlarge : n < 2 * p
        · rw [large_prime_sum hp hlarge]
          exact (h₁ n p hp htwo hpn hlarge).trans (count_le_factorizations s p hp)
        · let bound := max n (2 * pr (n + 1))
          let b := Nat.log p bound + 1
          have hmax : bound < p ^ b :=
            (Nat.log_lt_iff_lt_pow hp.one_lt (by have := le_max_left n (2 * pr (n + 1)); omega)).mp
              (Nat.lt_succ_self _)
          have hbound (ij : ℕ × ℕ) (hij : ij ∈ s) : pr ij.1 + pr ij.2 < p ^ b := by
            simp only [s, mem_filter, mem_product, Finset.mem_Icc] at hij
            have hi := mono_pr hij.1.1.2
            have hj := mono_pr hij.1.2.2
            have := le_max_right n (2 * pr (n + 1))
            omega
          rw [sum_factorizations_eq_counts hp hbound]
          have heq : (∑ k ∈ range (n + 1), k.factorial.factorization p) =
              ∑ k ∈ range (n + 1), ∑ e ∈ Ico 1 b, k / p ^ e := by
            refine sum_congr rfl fun k hk => Nat.factorization_factorial hp ?_
            have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
            exact Nat.lt_succ_of_le (Nat.log_mono_right (hkn.trans (le_max_left _ _)))
          rw [heq]
          exact h₂ n p hp htwo (Nat.le_of_not_gt hlarge)
      · have hz : (∑ k ∈ range (n + 1), k.factorial.factorization p) = 0 := by
          refine sum_eq_zero fun k hk => Nat.factorization_factorial_eq_zero_of_lt ?_
          exact (Nat.lt_succ_iff.mp (mem_range.mp hk)).trans_lt (Nat.lt_of_not_ge hpn)
        rw [hz]
        exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end OMA.R_oeis_a203524_R1
