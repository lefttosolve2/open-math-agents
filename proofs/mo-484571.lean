import OMAStatements.S_mo_484571
import Mathlib

namespace MO484571

theorem base : ∀ n ∈ Finset.Icc 1 24, n ^ 422 % 4900 = n ^ 2 % 4900 := by decide +kernel

theorem term (n : ℕ) (hn : n ∈ Finset.Icc 1 24) (e : ℕ) (he : 2 ≤ e) :
    n ^ (e + 420) % 4900 = n ^ e % 4900 := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
  have h1 : n ^ (k + 2 + 420) = n ^ k * n ^ 422 := by rw [← pow_add]
  have h2 : n ^ (k + 2) = n ^ k * n ^ 2 := by rw [← pow_add]
  rw [h1, h2, Nat.mul_mod, base n hn, ← Nat.mul_mod]

theorem step (e : ℕ) (he : 2 ≤ e) :
    (∑ n ∈ Finset.Icc 1 24, n ^ (e + 420)) % 4900 = (∑ n ∈ Finset.Icc 1 24, n ^ e) % 4900 := by
  rw [Finset.sum_nat_mod, Finset.sum_nat_mod (Finset.Icc 1 24) 4900 (fun n => n ^ e)]
  exact congrArg (fun s => s % 4900) (Finset.sum_congr rfl (fun n hn => term n hn e he))

theorem steps (e j : ℕ) (he : 2 ≤ e) :
    (∑ n ∈ Finset.Icc 1 24, n ^ (e + 420 * j)) % 4900
      = (∑ n ∈ Finset.Icc 1 24, n ^ e) % 4900 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e1 : e + 420 * (j + 1) = (e + 420 * j) + 420 := by ring
    rw [e1, step _ (by omega), ih]

set_option maxRecDepth 20000 in
theorem table : ∀ r < 210, Nat.Coprime r 210 →
    (∑ n ∈ Finset.Icc 1 24, n ^ (2 * r)) % 4900 = 0 := by decide +kernel

end MO484571

theorem OMA.solution : type_of% @OMA.S_mo_484571.main := by
  refine ⟨by decide +kernel, ?_⟩
  intro p hp h3
  have hdvd : ∀ e : ℕ, (∑ n ∈ Finset.Icc 1 24, n ^ e) % 4900 = 0 →
      70 ^ 2 ∣ ∑ n ∈ Finset.Icc 1 24, n ^ e := by
    intro e he
    have h70 : (70 : ℕ) ^ 2 = 4900 := by norm_num
    rw [h70]
    exact Nat.dvd_of_mod_eq_zero he
  rcases (by omega : p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ 7 < p) with rfl | rfl | rfl | rfl | h7
  · exact absurd hp (by decide)
  · exact hdvd _ (by decide +kernel)
  · exact absurd hp (by decide)
  · exact hdvd _ (by decide +kernel)
  · have hc : Nat.Coprime p 210 := by
      have h2 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
      have h3' : Nat.Coprime p 3 := (Nat.coprime_primes hp Nat.prime_three).mpr (by omega)
      have h5 : Nat.Coprime p 5 := (Nat.coprime_primes hp Nat.prime_five).mpr (by omega)
      have h7' : Nat.Coprime p 7 := (Nat.coprime_primes hp (by norm_num)).mpr (by omega)
      have h210 : (210 : ℕ) = 2 * 3 * 5 * 7 := by norm_num
      rw [h210]
      exact ((h2.mul_right h3').mul_right h5).mul_right h7'
    have hr : Nat.Coprime (p % 210) 210 := by
      unfold Nat.Coprime at hc ⊢
      rw [← Nat.gcd_rec, Nat.gcd_comm]
      exact hc
    have hlt : p % 210 < 210 := Nat.mod_lt _ (by norm_num)
    have hr1 : 1 ≤ p % 210 := by
      by_contra h0
      have h00 : p % 210 = 0 := by omega
      rw [h00] at hr
      norm_num at hr
    have e : 2 * p = 2 * (p % 210) + 420 * (p / 210) := by
      have h := Nat.div_add_mod p 210
      omega
    apply hdvd
    rw [e, MO484571.steps _ _ (by omega)]
    exact MO484571.table _ hlt hr
