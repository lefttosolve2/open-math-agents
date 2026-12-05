import OMAStatements.S_mo_484571
import Mathlib

namespace OMA.Aux484571

set_option maxRecDepth 100000 in
lemma base : ∀ n ∈ Finset.Icc 1 24, n ^ 422 % 4900 = n ^ 2 % 4900 := by decide

set_option maxRecDepth 100000 in
lemma table : ∀ r < 210, (Nat.gcd r 210 = 1 ∨ r = 5 ∨ r = 7) →
    (∑ n ∈ Finset.Icc 1 24, n ^ (2 * r)) % 4900 = 0 := by decide

lemma step (n : ℕ) (hn : n ∈ Finset.Icc 1 24) (k : ℕ) :
    n ^ (2 + k + 420) % 4900 = n ^ (2 + k) % 4900 := by
  have h : n ^ (2 + k + 420) = n ^ 422 * n ^ k := by ring
  have h' : n ^ (2 + k) = n ^ 2 * n ^ k := by ring
  rw [h, h', Nat.mul_mod, base n hn, ← Nat.mul_mod]

lemma period (n : ℕ) (hn : n ∈ Finset.Icc 1 24) (k : ℕ) (j : ℕ) :
    n ^ (2 + k + 420 * j) % 4900 = n ^ (2 + k) % 4900 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : 2 + k + 420 * (j + 1) = 2 + (k + 420 * j) + 420 := by ring
    rw [h, step n hn (k + 420 * j)]
    have h2 : 2 + (k + 420 * j) = 2 + k + 420 * j := by ring
    rw [h2, ih]

end OMA.Aux484571

theorem OMA.solution : type_of% @OMA.S_mo_484571.main := by
  constructor
  · decide
  · intro p hp h3
    have hcond : Nat.gcd (p % 210) 210 = 1 ∨ p % 210 = 5 ∨ p % 210 = 7 := by
      by_cases h5 : p = 5
      · right
        left
        rw [h5]
      · by_cases h7 : p = 7
        · right
          right
          rw [h7]
        · left
          have c2 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
          have c3 : Nat.Coprime p 3 := (Nat.coprime_primes hp Nat.prime_three).mpr (by omega)
          have c5 : Nat.Coprime p 5 := (Nat.coprime_primes hp Nat.prime_five).mpr h5
          have c7 : Nat.Coprime p 7 := (Nat.coprime_primes hp (by norm_num)).mpr h7
          have c210 : Nat.Coprime p (2 * 3 * 5 * 7) :=
            ((c2.mul_right c3).mul_right c5).mul_right c7
          have h210 : Nat.gcd 210 p = 1 := by
            rw [Nat.gcd_comm]
            exact c210
          rw [← Nat.gcd_rec 210 p]
          exact h210
    have hr_lt : p % 210 < 210 := Nat.mod_lt _ (by norm_num)
    have htab := OMA.Aux484571.table (p % 210) hr_lt hcond
    have hr0 : p % 210 ≠ 0 := by
      intro h0
      rw [h0] at hcond
      rcases hcond with h | h | h
      · norm_num at h
      · omega
      · omega
    obtain ⟨k, hk⟩ : ∃ k, 2 * (p % 210) = 2 + k := ⟨2 * (p % 210) - 2, by omega⟩
    have hp2 : 2 * p = 2 + k + 420 * (p / 210) := by
      have hdm := Nat.div_add_mod p 210
      omega
    have e70 : (70 : ℕ) ^ 2 = 4900 := by norm_num
    rw [e70]
    apply Nat.dvd_of_mod_eq_zero
    rw [Finset.sum_nat_mod]
    have hcongr : ∑ n ∈ Finset.Icc 1 24, n ^ (2 * p) % 4900
        = ∑ n ∈ Finset.Icc 1 24, n ^ (2 * (p % 210)) % 4900 := by
      refine Finset.sum_congr rfl ?_
      intro n hn
      rw [hp2, hk, OMA.Aux484571.period n hn k (p / 210)]
    rw [hcongr, ← Finset.sum_nat_mod]
    exact htab
