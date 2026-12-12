import OMAStatements.S_mo_145263
import Mathlib

open OMA.S_mo_145263 in
theorem OMA.solution : type_of% @OMA.S_mo_145263.main := by
  intro p q hp hq hp3 hpq hcons
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hqo : Odd q := hq.odd_of_ne_two hq2
  obtain ⟨m, hm⟩ : 2 ∣ p + q := by
    rcases hpo with ⟨a, ha⟩; rcases hqo with ⟨b, hb⟩
    exact ⟨a + b + 1, by omega⟩
  have hm1 : p < m := by omega
  have hm2 : m < q := by omega
  have hmnp : ¬ m.Prime := hcons m hm1 hm2
  have hm1' : 1 < m := by omega
  have hΩ : 2 ≤ ArithmeticFunction.cardFactors m := by
    have hpos : 0 < ArithmeticFunction.cardFactors m := ArithmeticFunction.cardFactors_pos_iff_one_lt.2 hm1'
    have hne : ArithmeticFunction.cardFactors m ≠ 1 := fun h => hmnp (ArithmeticFunction.cardFactors_eq_one_iff_prime.1 h)
    omega
  have : ArithmeticFunction.cardFactors (2 * m) = 1 + ArithmeticFunction.cardFactors m := by
    rw [ArithmeticFunction.cardFactors_mul (by norm_num) (by omega), ArithmeticFunction.cardFactors_apply_prime Nat.prime_two]
  rw [hm, ← ArithmeticFunction.cardFactors_apply]
  omega
