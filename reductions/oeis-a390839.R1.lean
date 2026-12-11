import OMAStatements.S_oeis_a390839

/-!
Each denominator can threaten integrality only at the primes that divide it.
After the initial gap, both sides of each ratio already contain a factor of two.
Removing those factors leaves two kinds of prefix inequalities: the remaining
powers of two at gaps divisible by four, and the odd primes at gaps they divide.
-/

namespace OMA.R_oeis_a390839_R1

open OMA.S_oeis_a390839
open scoped BigOperators

private theorem primeAt_strict : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem primeAt_odd (j : ℕ) : Odd (Nat.nth Nat.Prime (j + 1)) := by
  apply (Nat.prime_nth_prime _).odd_of_ne_two
  have h := primeAt_strict (Nat.zero_lt_succ j)
  rw [Nat.nth_prime_zero_eq_two] at h
  exact ne_of_gt h

private theorem gap_pos (j : ℕ) : 0 < Nat.nth Nat.Prime (j + 1) - Nat.nth Nat.Prime j :=
  Nat.sub_pos_of_lt (primeAt_strict (Nat.lt_succ_self j))

private theorem two_factorization (m : ℕ) (hm : 0 < m) (he : 2 ∣ m) :
    m.factorization 2 = (m / 2).factorization 2 + 1 := by
  have hhalf : m / 2 ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hm he) (by decide)).ne'
  conv_lhs => rw [← Nat.mul_div_cancel' he]
  rw [Nat.factorization_mul (by decide) hhalf, Finsupp.add_apply,
    Nat.prime_two.factorization_self, Nat.add_comm]

private theorem gap_valuation (j : ℕ) :
    (Nat.nth Nat.Prime (j + 2) - Nat.nth Nat.Prime (j + 1)).factorization 2 =
      ((Nat.nth Nat.Prime (j + 2) - Nat.nth Nat.Prime (j + 1)) / 2).factorization 2 + 1 := by
  apply two_factorization _ (gap_pos (j + 1))
  have h₁ := Nat.odd_iff.mp (primeAt_odd j)
  have h₂ := Nat.odd_iff.mp (primeAt_odd (j + 1))
  have hlt := primeAt_strict (Nat.lt_succ_self (j + 1))
  exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)

private theorem numerator_valuation (j : ℕ) :
    (Nat.nth Nat.Prime (j + 1) + 1).factorization 2 =
      ((Nat.nth Nat.Prime (j + 1) + 1) / 2).factorization 2 + 1 := by
  apply two_factorization _ (Nat.zero_lt_succ _)
  have h := Nat.odd_iff.mp (primeAt_odd j)
  exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)

private theorem prefix_budget (a b : ℕ → ℕ) (ℓ : ℕ)
    (h : ∀ k, ℓ ∣ b k →
      (∑ j ∈ Finset.range (k + 1), (b j).factorization ℓ) ≤
        ∑ j ∈ Finset.range (k + 1), (a j).factorization ℓ) :
    ∀ n, (∑ j ∈ Finset.range n, (b j).factorization ℓ) ≤
      ∑ j ∈ Finset.range n, (a j).factorization ℓ := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
      by_cases hk : ℓ ∣ b k
      · exact h k hk
      · rw [Finset.sum_range_succ, Finset.sum_range_succ,
          Nat.factorization_eq_zero_of_not_dvd hk, Nat.add_zero]
        exact ih.trans (Nat.le_add_right _ _)

/-- The residual two-adic budget need only be checked when the halved gap is even. -/
def H1 : Prop :=
  let primeAt := Nat.nth Nat.Prime
  ∀ k : ℕ, 2 ∣ (primeAt (k + 2) - primeAt (k + 1)) / 2 →
    (∑ j ∈ Finset.range (k + 1), ((primeAt (j + 2) - primeAt (j + 1)) / 2).factorization 2) ≤
      ∑ j ∈ Finset.range (k + 1), ((primeAt (j + 1) + 1) / 2).factorization 2

/-- An odd-prime budget need only be checked at prefixes ending in a gap it divides. -/
def H2 : Prop :=
  let primeAt := Nat.nth Nat.Prime
  ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ∀ k : ℕ, ℓ ∣ primeAt (k + 1) - primeAt k →
    (∑ j ∈ Finset.range (k + 1), (primeAt (j + 1) - primeAt j).factorization ℓ) ≤
      ∑ j ∈ Finset.range (k + 1), (primeAt j + 1).factorization ℓ

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a390839.main := by
  intro h₁ h₂ n
  let primeAt := Nat.nth Nat.Prime
  let a : ℕ → ℕ := fun j => primeAt j + 1
  let b : ℕ → ℕ := fun j => primeAt (j + 1) - primeAt j
  let A := ∏ j ∈ Finset.range n, a j
  let B := ∏ j ∈ Finset.range n, b j
  have ha (j : ℕ) : a j ≠ 0 := Nat.succ_ne_zero _
  have hb (j : ℕ) : b j ≠ 0 := (gap_pos j).ne'
  have hA : A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => ha j
  have hB : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hb j
  have hd : B ∣ A := by
    apply (Nat.factorization_le_iff_dvd hB hA).mp
    rw [Finsupp.le_def]
    intro ℓ
    change (∏ j ∈ Finset.range n, b j).factorization ℓ ≤
      (∏ j ∈ Finset.range n, a j).factorization ℓ
    rw [Nat.factorization_prod (fun j _ => hb j), Nat.factorization_prod (fun j _ => ha j),
      Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
    by_cases hprime : ℓ.Prime
    · by_cases htwo : ℓ = 2
      · subst ℓ
        cases n with
        | zero => simp
        | succ k =>
          have hhalf := prefix_budget (fun j => a (j + 1) / 2) (fun j => b (j + 1) / 2) 2 h₁ k
          have hgap : ∀ j, (b (j + 1)).factorization 2 = (b (j + 1) / 2).factorization 2 + 1 :=
            gap_valuation
          have hnum : ∀ j, (a (j + 1)).factorization 2 = (a (j + 1) / 2).factorization 2 + 1 :=
            numerator_valuation
          have hb0 : (b 0).factorization 2 = 0 := by
            simp [b, primeAt, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
          rw [Finset.sum_range_succ', Finset.sum_range_succ', hb0, Nat.add_zero]
          simp only [hgap, hnum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, Nat.mul_one]
          omega
      · exact prefix_budget a b ℓ (h₂ ℓ hprime htwo) n
    · simp [Nat.factorization_eq_zero_of_not_prime _ hprime]
  obtain ⟨u, hu⟩ := hd
  refine ⟨(u : ℤ), ?_⟩
  change (∏ j ∈ Finset.range n, ((primeAt j : ℚ) + 1) /
    ((primeAt (j + 1) : ℚ) - (primeAt j : ℚ))) = ((u : ℤ) : ℚ)
  have hcast_num (j : ℕ) : (a j : ℚ) = (primeAt j : ℚ) + 1 := by simp [a]
  have hcast_gap (j : ℕ) : (b j : ℚ) = (primeAt (j + 1) : ℚ) - (primeAt j : ℚ) :=
    Nat.cast_sub (primeAt_strict (Nat.lt_succ_self j)).le
  simp only [← hcast_num, ← hcast_gap, Finset.prod_div_distrib, ← Nat.cast_prod]
  change (A : ℚ) / (B : ℚ) = ((u : ℤ) : ℚ)
  apply (div_eq_iff (Nat.cast_ne_zero.mpr hB)).mpr
  exact_mod_cast hu.trans (Nat.mul_comm B u)

end OMA.R_oeis_a390839_R1
