import OMAReductions.R_oeis_a328959_R1

-- Step oeis-a328959.R1.H2: hypothesis H2 of reduction oeis-a328959.R1
-- Credit: @moopmopper
-- H2 := ∀ n : ℕ, 2 ≤ n → 0 ≤ a n
-- Writing n = ∏ p ^ e p over its k distinct primes, sigma_0 n = ∏ (e p + 1), Omega n = ∑ e p and
-- omega n = k, so the claim is ∏ (e p + 1) ≥ 2 + (∑ e p - 1) * k when every e p ≥ 1.
-- This follows by induction on the set of primes: the case k = 1 is an equality, and adding a
-- prime with exponent e changes the slack by (e - 1) * (1 + (S - 2) * k) + (S - k) * (k - 1)
-- + (k - 2) * (k - 1), all nonnegative (S = ∑ e p ≥ k ≥ 1).

namespace OMA.P_oeis_a328959_R1_H2

/-- For an integer `k ≥ 1`, the product `(k - 2) * (k - 1)` is nonnegative. -/
theorem int_aux (k : ℤ) (hk : 1 ≤ k) : 0 ≤ (k - 2) * (k - 1) := by
  rcases eq_or_lt_of_le hk with h | h
  · rw [← h]; norm_num
  · have h2 : 2 ≤ k := by omega
    exact mul_nonneg (by linarith) (by linarith)

/-- For a nonempty finset whose exponents are all at least one,
`2 + (∑ e - 1) * card ≤ ∏ (e + 1)`. -/
theorem prod_bound (e : ℕ → ℤ) :
    ∀ s : Finset ℕ, s.Nonempty → (∀ p ∈ s, 1 ≤ e p) →
      2 + (∑ p ∈ s, e p - 1) * (s.card : ℤ) ≤ ∏ p ∈ s, (e p + 1) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro h; exact absurd h Finset.not_nonempty_empty
  | insert a s ha ih =>
    intro _ he
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    push_cast
    have hea : 1 ≤ e a := he a (Finset.mem_insert_self a s)
    rcases s.eq_empty_or_nonempty with h0 | hne
    · subst h0
      simp only [Finset.prod_empty, Finset.sum_empty, Finset.card_empty, Nat.cast_zero]
      linarith
    · have he' : ∀ p ∈ s, 1 ≤ e p := fun p hp => he p (Finset.mem_insert_of_mem hp)
      have ih' := ih hne he'
      have hSk : (s.card : ℤ) ≤ ∑ p ∈ s, e p :=
        calc (s.card : ℤ) = ∑ _p ∈ s, (1 : ℤ) := by simp
          _ ≤ ∑ p ∈ s, e p := Finset.sum_le_sum he'
      have hk1 : (1 : ℤ) ≤ (s.card : ℤ) := by exact_mod_cast hne.card_pos
      have h1 := int_aux (s.card : ℤ) hk1
      have h2 : 0 ≤ (∑ p ∈ s, e p - (s.card : ℤ)) * ((s.card : ℤ) - 1) :=
        mul_nonneg (by linarith) (by linarith)
      have h3 : 0 ≤ (e a - 1) * (1 + (∑ p ∈ s, e p - 2) * (s.card : ℤ)) := by
        apply mul_nonneg (by linarith)
        nlinarith [mul_nonneg (sub_nonneg.mpr hSk) (by linarith : (0 : ℤ) ≤ (s.card : ℤ)),
          sq_nonneg ((s.card : ℤ) - 1)]
      have h4 : (e a + 1) * (2 + (∑ p ∈ s, e p - 1) * (s.card : ℤ)) ≤
          (e a + 1) * ∏ p ∈ s, (e p + 1) :=
        mul_le_mul_of_nonneg_left ih' (by linarith)
      nlinarith [h1, h2, h3, h4]

end OMA.P_oeis_a328959_R1_H2

open OMA.P_oeis_a328959_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a328959_R1.H2 := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have he : ∀ p ∈ n.primeFactors, (1 : ℤ) ≤ (n.factorization p : ℤ) := by
    intro p hp
    have hp0 : n.factorization p ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact hp
    have : 1 ≤ n.factorization p := Nat.one_le_iff_ne_zero.mpr hp0
    exact_mod_cast this
  have key : 2 + (∑ p ∈ n.primeFactors, (n.factorization p : ℤ) - 1) * (n.primeFactors.card : ℤ)
      ≤ ∏ p ∈ n.primeFactors, ((n.factorization p : ℤ) + 1) :=
    prod_bound (fun p => (n.factorization p : ℤ)) n.primeFactors hne he
  have hd : (n.divisors.card : ℤ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℤ) + 1) := by
    exact_mod_cast Nat.card_divisors hn0
  have hO' : ArithmeticFunction.cardFactors n = ∑ p ∈ n.primeFactors, n.factorization p := by
    rw [ArithmeticFunction.cardFactors_apply, ← List.sum_toFinset_count_eq_length]
    exact Finset.sum_congr rfl (fun p _ => Nat.primeFactorsList_count_eq)
  have hO : (ArithmeticFunction.cardFactors n : ℤ) =
      ∑ p ∈ n.primeFactors, (n.factorization p : ℤ) := by
    exact_mod_cast hO'
  have hw : (ArithmeticFunction.cardDistinctFactors n : ℤ) = (n.primeFactors.card : ℤ) := by
    rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]
    rfl
  show 0 ≤ (n.divisors.card : ℤ) - 2 -
    ((ArithmeticFunction.cardFactors n : ℤ) - 1) * (ArithmeticFunction.cardDistinctFactors n : ℤ)
  rw [hd, hO, hw]
  linarith
