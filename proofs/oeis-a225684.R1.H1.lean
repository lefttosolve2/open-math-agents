import OMAReductions.R_oeis_a225684_R1
import Mathlib

-- READY step oeis-a225684.R1.H1 | PR 110941 | by LB5 (claude-code, claude-opus-5-5)

namespace LB3so

open ArithmeticFunction

lemma odd_geom (p : ℕ) (hp : Odd p) (e : ℕ) :
    Odd (∑ i ∈ Finset.range (e + 1), p ^ i) ↔ Even e := by
  induction e with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.odd_add, ih]
    have h1 : ¬ Even (p ^ (n + 1)) := by
      rw [Nat.not_even_iff_odd]; exact hp.pow
    simp only [h1, iff_false, Nat.even_add_one]

lemma even_exp (k : ℕ) (hk : 0 < k) (h : Odd (sigma 1 k)) (p : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) : Even (k.factorization p) := by
  by_cases hmem : p ∈ k.factorization.support
  · have hfac : sigma 1 k = k.factorization.prod (fun p e => sigma 1 (p ^ e)) :=
      (isMultiplicative_sigma (k := 1)).multiplicative_factorization _ hk.ne'
    have hd : sigma 1 (p ^ k.factorization p) ∣ sigma 1 k := by
      rw [hfac, Finsupp.prod]
      exact Finset.dvd_prod_of_mem _ hmem
    have ho := Odd.of_dvd_nat h hd
    rw [sigma_one_apply_prime_pow hp] at ho
    exact (odd_geom p (hp.odd_of_ne_two hp2) _).1 ho
  · have : k.factorization p = 0 := Finsupp.notMem_support_iff.1 hmem
    rw [this]; exact ⟨0, rfl⟩

theorem sq_form : ∀ k : ℕ, 0 < k → Odd (ArithmeticFunction.sigma 1 k) →
    IsSquare k ∨ ∃ r : ℕ, k = 2 * r ^ 2 := by
  intro k hk h
  obtain ⟨a, b, ha, hb, hab, hsq⟩ := Nat.sq_mul_squarefree_of_pos hk
  have hsub : a.primeFactors ⊆ {2} := by
    intro p hpa
    rw [Finset.mem_singleton]
    by_contra hp2
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpa
    have hpd : p ∣ a := Nat.dvd_of_mem_primeFactors hpa
    have he := even_exp k hk h p hp hp2
    have hfa : k.factorization p = 2 * b.factorization p + a.factorization p := by
      rw [← hab, Nat.factorization_mul (by positivity) ha.ne', Nat.factorization_pow]
      simp
    have h1 : a.factorization p ≤ 1 :=
      (Nat.squarefree_iff_factorization_le_one ha.ne').1 hsq p
    have h2 : 0 < a.factorization p := hp.factorization_pos_of_dvd ha.ne' hpd
    obtain ⟨t, ht⟩ := he
    omega
  rcases Finset.subset_singleton_iff.1 hsub with h0 | h0
  · have : a = 1 := by
      rw [← Nat.prod_primeFactors_of_squarefree hsq, h0]; simp
    left
    exact ⟨b, by rw [← hab, this]; ring⟩
  · have : a = 2 := by
      rw [← Nat.prod_primeFactors_of_squarefree hsq, h0]; simp
    right
    exact ⟨b, by rw [← hab, this]; ring⟩

end LB3so
namespace LB5a225684

open ArithmeticFunction

lemma three_dvd_geom (c : ℕ) : 3 ∣ ∑ i ∈ Finset.range (2 * c + 2), 2 ^ i := by
  induction c with
  | zero => decide
  | succ n ih =>
    have e : 2 * (n + 1) + 2 = (2 * n + 2) + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ]
    have : 2 ^ (2 * n + 2) + 2 ^ (2 * n + 2 + 1) = 3 * 2 ^ (2 * n + 2) := by ring
    rw [add_assoc, this]
    exact dvd_add ih (dvd_mul_right 3 _)

lemma three_dvd_sigma (r : ℕ) (hr : r ≠ 0) : 3 ∣ sigma 1 (2 * r ^ 2) := by
  obtain ⟨c, d, hd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hr
  have e : 2 * (2 ^ c * d) ^ 2 = 2 ^ (2 * c + 1) * d ^ 2 := by ring
  rw [e]
  have hcop : Nat.Coprime (2 ^ (2 * c + 1)) (d ^ 2) := by
    apply Nat.Coprime.pow
    exact Nat.coprime_two_left.2 hd
  rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop,
    sigma_one_apply_prime_pow Nat.prime_two]
  have e2 : 2 * c + 1 + 1 = 2 * c + 2 := by ring
  rw [e2]
  exact dvd_mul_of_dvd_left (three_dvd_geom c) _

lemma not_three_dvd (r : ℕ) : ¬ 3 ∣ 2 * (2 * r ^ 2) + 1 := by
  intro h
  have h' : (2 * (2 * r ^ 2) + 1) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h
  exact absurd h' (by
    have hm := Nat.mod_lt r (by norm_num : 3 > 0)
    interval_cases hr : r % 3 <;> simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hr])

theorem H1 : ∀ n : ℕ, ¬ IsSquare n → ∑ d ∈ n.divisors, d ≠ 2 * n + 1 := by
  intro n hn hs
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact absurd ⟨0, by simp [h]⟩ hn
    · exact h
  have hsig : sigma 1 n = 2 * n + 1 := by rw [sigma_one_apply]; exact hs
  have hodd : Odd (sigma 1 n) := by rw [hsig]; exact ⟨n, rfl⟩
  rcases LB3so.sq_form n hn0 hodd with h | ⟨r, hr⟩
  · exact hn h
  · have hr0 : r ≠ 0 := by rintro rfl; simp at hr; omega
    have h3 := three_dvd_sigma r hr0
    rw [← hr, hsig, hr] at h3
    exact not_three_dvd r h3

end LB5a225684

theorem OMA.solution : OMA.R_oeis_a225684_R1.H1 := LB5a225684.H1
