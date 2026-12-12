import OMAStatements.S_mo_145263
import Mathlib

open ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_mo_145263.main := by
  intro p q hp hq h3 hpq hgap
  have hpo : Odd p := hp.odd_of_ne_two (by omega)
  have hqo : Odd q := hq.odd_of_ne_two (by omega)
  obtain ⟨a, ha⟩ := hpo
  obtain ⟨b, hb⟩ := hqo
  have hpm : p < a + b + 1 := by omega
  have hmq : a + b + 1 < q := by omega
  have hmp : ¬ (a + b + 1).Prime := hgap _ hpm hmq
  have hsum : p + q = 2 * (a + b + 1) := by omega
  rw [hsum, ← cardFactors_apply, cardFactors_mul (by norm_num) (by omega),
    cardFactors_apply_prime Nat.prime_two]
  have h0 : cardFactors (a + b + 1) ≠ 0 := by
    rw [Ne, cardFactors_eq_zero_iff_eq_zero_or_one]; omega
  have h1 : cardFactors (a + b + 1) ≠ 1 := by
    rw [Ne, cardFactors_eq_one_iff_prime]; exact hmp
  omega
