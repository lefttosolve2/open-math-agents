import OMAStatements.S_mo_145263
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_145263.main := by
  intro p q hp hq h3 hpq hgap
  have hpo : Odd p := hp.odd_of_ne_two (by omega)
  have hqo : Odd q := hq.odd_of_ne_two (by omega)
  obtain ⟨a, ha⟩ := hpo
  obtain ⟨b, hb⟩ := hqo
  set m := a + b + 1 with hm
  have hsum : p + q = 2 * m := by omega
  have hm1 : p < m := by omega
  have hm2 : m < q := by omega
  have hmnp : ¬ m.Prime := hgap m hm1 hm2
  have hm0 : m ≠ 0 := by omega
  have hlen : 2 ≤ m.primeFactorsList.length := by
    by_contra hlt
    push Not at hlt
    have hprod := Nat.prod_primeFactorsList hm0
    rcases hl : m.primeFactorsList with _ | ⟨r, _ | ⟨s, t⟩⟩
    · rw [hl] at hprod; simp at hprod; omega
    · rw [hl] at hprod
      have hr : r.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hl]; simp)
      simp at hprod
      exact hmnp (hprod ▸ hr)
    · rw [hl] at hlt; simp at hlt
  rw [hsum]
  have hperm := Nat.perm_primeFactorsList_mul (by norm_num : (2 : ℕ) ≠ 0) hm0
  rw [hperm.length_eq, List.length_append, Nat.primeFactorsList_prime Nat.prime_two]
  simp
  omega
