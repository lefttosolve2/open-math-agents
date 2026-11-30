import OMAStatements.S_oeis_a085398
import Mathlib

-- Reduction oeis-a085398.R1 of A085398: Let Cn(x) be the n-th cyclotomic polynomial; a(n) is the least k>1 such that Cn(k) is prime.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! The cases `n ≤ 22` are proved here with explicit bases (values of the cyclotomic
polynomials come from the product formula over divisors). What remains splits by the shape
of `n`: H1 primes (generalized repunit primes), H2 proper prime powers (explicit geometric
sums), H3 indices with at least two distinct prime factors. -/

open Polynomial

namespace OMA.R_oeis_a085398_R1

lemma prod_eval (n : ℕ) (hn : 0 < n) (k : ℤ) :
    ∏ i ∈ n.divisors, (cyclotomic i ℤ).eval k = k ^ n - 1 := by
  rw [← Polynomial.eval_prod, prod_cyclotomic_eq_X_pow_sub_one hn]
  simp

lemma prime_eval (p : ℕ) (hp : p.Prime) (k : ℤ) :
    (cyclotomic p ℤ).eval k = ∑ i ∈ Finset.range p, k ^ i := by
  have := Fact.mk hp
  rw [cyclotomic_prime, eval_finsetSum]
  simp

lemma c1 (k : ℤ) : (cyclotomic 1 ℤ).eval k = k - 1 := by simp

lemma pe (p : ℕ) (hp : p.Prime) (k v : ℤ) (h : ∑ i ∈ Finset.range p, k ^ i = v) :
    (cyclotomic p ℤ).eval k = v := by
  rw [prime_eval p hp, h]

-- k = 2
lemma c2 : (cyclotomic 2 ℤ).eval 2 = 3 := pe 2 Nat.prime_two _ _ (by decide)
lemma c3 : (cyclotomic 3 ℤ).eval 2 = 7 := pe 3 Nat.prime_three _ _ (by decide)
lemma c5 : (cyclotomic 5 ℤ).eval 2 = 31 := pe 5 (by norm_num) _ _ (by decide)
lemma c7 : (cyclotomic 7 ℤ).eval 2 = 127 := pe 7 (by norm_num) _ _ (by decide)
lemma c11 : (cyclotomic 11 ℤ).eval 2 = 2047 := pe 11 (by norm_num) _ _ (by decide)
lemma c13 : (cyclotomic 13 ℤ).eval 2 = 8191 := pe 13 (by norm_num) _ _ (by decide)
lemma c17 : (cyclotomic 17 ℤ).eval 2 = 131071 := pe 17 (by norm_num) _ _ (by decide)
lemma c19 : (cyclotomic 19 ℤ).eval 2 = 524287 := pe 19 (by norm_num) _ _ (by decide)

lemma c4 : (cyclotomic 4 ℤ).eval 2 = 5 := by
  have h := prod_eval 4 (by norm_num) 2
  rw [show Nat.divisors 4 = {1, 2, 4} by decide] at h
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, c1, c2] at h
  norm_num at h ⊢ <;> linarith

lemma c6 : (cyclotomic 6 ℤ).eval 2 = 3 := by
  have h := prod_eval 6 (by norm_num) 2
  rw [show Nat.divisors 6 = {1, 2, 3, 6} by decide] at h
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, c1, c2, c3] at h
  norm_num at h ⊢ <;> linarith

lemma c8 : (cyclotomic 8 ℤ).eval 2 = 17 := by
  have h := prod_eval 8 (by norm_num) 2
  rw [show Nat.divisors 8 = {1, 2, 4, 8} by decide] at h
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, c1, c2, c4] at h
  norm_num at h ⊢ <;> linarith

lemma c9 : (cyclotomic 9 ℤ).eval 2 = 73 := by
  have h := prod_eval 9 (by norm_num) 2
  rw [show Nat.divisors 9 = {1, 3, 9} by decide] at h
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, c1, c3] at h
  norm_num at h ⊢ <;> linarith

lemma c10 : (cyclotomic 10 ℤ).eval 2 = 11 := by
  have h := prod_eval 10 (by norm_num) 2
  rw [show Nat.divisors 10 = {1, 2, 5, 10} by decide] at h
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, c1, c2, c5] at h
  norm_num at h ⊢ <;> linarith

lemma c12 : (cyclotomic 12 ℤ).eval 2 = 13 := by
  have h := prod_eval 12 (by norm_num) 2
  rw [show Nat.divisors 12 = {1, 2, 3, 4, 6, 12} by decide] at h
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, c1, c2, c3, c4, c6] at h
  norm_num at h ⊢ <;> linarith

lemma c14 : (cyclotomic 14 ℤ).eval 2 = 43 := by
  have h := prod_eval 14 (by norm_num) 2
  rw [show Nat.divisors 14 = {1, 2, 7, 14} by decide] at h
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, c1, c2, c7] at h
  norm_num at h ⊢ <;> linarith

lemma c15 : (cyclotomic 15 ℤ).eval 2 = 151 := by
  have h := prod_eval 15 (by norm_num) 2
  rw [show Nat.divisors 15 = {1, 3, 5, 15} by decide] at h
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, c1, c3, c5] at h
  norm_num at h ⊢ <;> linarith

lemma c16 : (cyclotomic 16 ℤ).eval 2 = 257 := by
  have h := prod_eval 16 (by norm_num) 2
  rw [show Nat.divisors 16 = {1, 2, 4, 8, 16} by decide] at h
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, c1, c2, c4, c8] at h
  norm_num at h ⊢ <;> linarith

lemma c22 : (cyclotomic 22 ℤ).eval 2 = 683 := by
  have h := prod_eval 22 (by norm_num) 2
  rw [show Nat.divisors 22 = {1, 2, 11, 22} by decide] at h
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, c1, c2, c11] at h
  norm_num at h ⊢ <;> linarith

-- special bases
lemma d11 : (cyclotomic 11 ℤ).eval 5 = 12207031 := pe 11 (by norm_num) _ _ (by decide)

lemma e2 : (cyclotomic 2 ℤ).eval 6 = 7 := pe 2 Nat.prime_two _ _ (by decide)
lemma e3 : (cyclotomic 3 ℤ).eval 6 = 43 := pe 3 Nat.prime_three _ _ (by decide)
lemma e6 : (cyclotomic 6 ℤ).eval 6 = 31 := by
  have h := prod_eval 6 (by norm_num) 6
  rw [show Nat.divisors 6 = {1, 2, 3, 6} by decide] at h
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, c1, e2, e3] at h
  norm_num at h ⊢ <;> linarith
lemma e9 : (cyclotomic 9 ℤ).eval 6 = 46873 := by
  have h := prod_eval 9 (by norm_num) 6
  rw [show Nat.divisors 9 = {1, 3, 9} by decide] at h
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, c1, e3] at h
  norm_num at h ⊢ <;> linarith
lemma e18 : (cyclotomic 18 ℤ).eval 6 = 46441 := by
  have h := prod_eval 18 (by norm_num) 6
  rw [show Nat.divisors 18 = {1, 2, 3, 6, 9, 18} by decide] at h
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, c1, e2, e3, e6, e9] at h
  norm_num at h ⊢ <;> linarith

lemma f2 : (cyclotomic 2 ℤ).eval 4 = 5 := pe 2 Nat.prime_two _ _ (by decide)
lemma f5 : (cyclotomic 5 ℤ).eval 4 = 341 := pe 5 (by norm_num) _ _ (by decide)
lemma f4 : (cyclotomic 4 ℤ).eval 4 = 17 := by
  have h := prod_eval 4 (by norm_num) 4
  rw [show Nat.divisors 4 = {1, 2, 4} by decide] at h
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, c1, f2] at h
  norm_num at h ⊢ <;> linarith
lemma f10 : (cyclotomic 10 ℤ).eval 4 = 205 := by
  have h := prod_eval 10 (by norm_num) 4
  rw [show Nat.divisors 10 = {1, 2, 5, 10} by decide] at h
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, c1, f2, f5] at h
  norm_num at h ⊢ <;> linarith
lemma f20 : (cyclotomic 20 ℤ).eval 4 = 61681 := by
  have h := prod_eval 20 (by norm_num) 4
  rw [show Nat.divisors 20 = {1, 2, 4, 5, 10, 20} by decide] at h
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, c1, f2, f4, f5, f10] at h
  norm_num at h ⊢ <;> linarith

lemma g3 : (cyclotomic 3 ℤ).eval 3 = 13 := pe 3 Nat.prime_three _ _ (by decide)
lemma g7 : (cyclotomic 7 ℤ).eval 3 = 1093 := pe 7 (by norm_num) _ _ (by decide)
lemma g21 : (cyclotomic 21 ℤ).eval 3 = 368089 := by
  have h := prod_eval 21 (by norm_num) 3
  rw [show Nat.divisors 21 = {1, 3, 7, 21} by decide] at h
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, c1, g3, g7] at h
  norm_num at h ⊢ <;> linarith

lemma pz {v : ℤ} (n : ℕ) (hv : v = n) (hn : n.Prime) : Prime v := by
  subst hv; exact Nat.prime_iff_prime_int.mp hn

lemma small (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 22) :
    ∃ k : ℕ, 1 < k ∧ Prime ((Polynomial.cyclotomic n ℤ).eval (k : ℤ)) := by
  interval_cases n
  · exact ⟨3, by norm_num, pz 2 (by rw [c1]; norm_num) (by norm_num)⟩
  · exact ⟨2, by norm_num, pz 3 (by exact_mod_cast c2) (by norm_num)⟩
  · exact ⟨2, by norm_num, pz 7 (by exact_mod_cast c3) (by norm_num)⟩
  · exact ⟨2, by norm_num, pz 5 (by exact_mod_cast c4) (by norm_num)⟩
  · exact ⟨2, by norm_num, pz 31 (by exact_mod_cast c5) (by norm_num)⟩
  · exact ⟨2, by norm_num, pz 3 (by exact_mod_cast c6) (by norm_num)⟩
  · exact ⟨2, by norm_num, pz 127 (by exact_mod_cast c7) (by norm_num)⟩
  · exact ⟨2, by norm_num, pz 17 (by exact_mod_cast c8) (by norm_num)⟩
  · exact ⟨2, by norm_num, pz 73 (by exact_mod_cast c9) (by norm_num)⟩
  · exact ⟨2, by norm_num, pz 11 (by exact_mod_cast c10) (by norm_num)⟩
  · exact ⟨5, by norm_num, pz 12207031 (by exact_mod_cast d11) (by norm_num)⟩
  · exact ⟨2, by norm_num, pz 13 (by exact_mod_cast c12) (by norm_num)⟩
  · exact ⟨2, by norm_num, pz 8191 (by exact_mod_cast c13) (by norm_num)⟩
  · exact ⟨2, by norm_num, pz 43 (by exact_mod_cast c14) (by norm_num)⟩
  · exact ⟨2, by norm_num, pz 151 (by exact_mod_cast c15) (by norm_num)⟩
  · exact ⟨2, by norm_num, pz 257 (by exact_mod_cast c16) (by norm_num)⟩
  · exact ⟨2, by norm_num, pz 131071 (by exact_mod_cast c17) (by norm_num)⟩
  · exact ⟨6, by norm_num, pz 46441 (by exact_mod_cast e18) (by norm_num)⟩
  · exact ⟨2, by norm_num, pz 524287 (by exact_mod_cast c19) (by norm_num)⟩
  · exact ⟨4, by norm_num, pz 61681 (by exact_mod_cast f20) (by norm_num)⟩
  · exact ⟨3, by norm_num, pz 368089 (by exact_mod_cast g21) (by norm_num)⟩
  · exact ⟨2, by norm_num, pz 683 (by exact_mod_cast c22) (by norm_num)⟩


/-- Generalized repunit primes: for every prime `p > 22` some base `k > 1` makes
`1 + k + ... + k^(p-1)` prime (this is `Φ_p(k)`). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 22 < p → ∃ k : ℕ, 1 < k ∧ (∑ i ∈ Finset.range p, k ^ i).Prime

/-- Proper prime powers `p^(j+1) > 22` (`j ≥ 1`): some base `k > 1` makes
`Φ_{p^(j+1)}(k) = 1 + k^(p^j) + ... + (k^(p^j))^(p-1)` prime. -/
def H2 : Prop :=
  ∀ p j : ℕ, p.Prime → 1 ≤ j → 22 < p ^ (j + 1) →
    ∃ k : ℕ, 1 < k ∧ (∑ i ∈ Finset.range p, (k ^ (p ^ j)) ^ i).Prime

/-- Indices `n > 22` with at least two distinct prime factors. -/
def H3 : Prop :=
  ∀ n : ℕ, 22 < n → ¬ IsPrimePow n →
    ∃ k : ℕ, 1 < k ∧ Prime ((Polynomial.cyclotomic n ℤ).eval (k : ℤ))

lemma prime_pow_eval (p j : ℕ) (hp : p.Prime) (k : ℤ) :
    (cyclotomic (p ^ (j + 1)) ℤ).eval k = ∑ i ∈ Finset.range p, (k ^ (p ^ j)) ^ i := by
  rw [cyclotomic_prime_pow_eq_geom_sum hp, eval_finsetSum]
  simp

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a085398.main := by
  intro h1 h2 h3 n hn
  by_cases hle : n ≤ 22
  · exact small n hn hle
  replace hle : 22 < n := by omega
  by_cases hpp : IsPrimePow n
  · obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [zero_add, pow_one] at hle ⊢
      obtain ⟨k, hk, hpr⟩ := h1 p hp hle
      refine ⟨k, hk, ?_⟩
      rw [prime_eval p hp]
      have := Nat.prime_iff_prime_int.mp hpr
      push_cast at this
      exact this
    · obtain ⟨k, hk, hpr⟩ := h2 p j hp hj hle
      refine ⟨k, hk, ?_⟩
      rw [prime_pow_eval p j hp]
      have := Nat.prime_iff_prime_int.mp hpr
      push_cast at this
      exact this
  · exact h3 n hle hpp

end OMA.R_oeis_a085398_R1
